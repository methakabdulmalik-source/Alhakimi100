"""Alhakimi100 V1.3 — BingX RSI-6 alerts; no order execution.
Continuous mode requires a persistent Linux host and a private state directory.
"""
import argparse
import asyncio
import gzip
import json
import logging
import math
import os
import signal
import sqlite3
import time
import uuid
from collections import Counter
from dataclasses import dataclass, field
from datetime import datetime, timezone, timedelta
from decimal import Decimal, localcontext
from pathlib import Path

import aiohttp

API = 'https://open-api.bingx.com'
WS = 'wss://open-api-swap.bingx.com/swap-market'
VERSION = '1.3'
H = 3_600_000
LONG_MAX, SHORT_MIN = 3.6, 98.0
BTC_PERIOD = 6*H
BTC_FRESH_MS = 15_000
BTC_TOPIC = 'BTC-USDT@kline_6h'
TZ = timezone(timedelta(hours=3))
HISTORY, MIN_HISTORY, MIN_AGE_DAYS, GROUP = 250, 100, 7, 25
FRESH_MS, BOUNDARY_GRACE_MS = 90_000, 3000
STRICT = os.getenv('STRICT_BOUNDARY', '0') == '1'
SAMPLE = os.getenv('SCAN_SAMPLE', '0') == '1'
EXCLUDED = {s+'-USDT' for s in 'ICEBERG NAIWA BTR CLANKER ALM AWE SWARMS STRN'.split()}
logging.basicConfig(level=logging.INFO, format='%(asctime)s %(message)s')
log = logging.getLogger('Alhakimi100')


def now_ms():
    return time.time_ns() // 1_000_000


def hour():
    return now_ms() // H * H


def clock(ms):
    return datetime.fromtimestamp(ms/1000, TZ).strftime('%Y-%m-%d %H:%M:%S.%f')[:-3]


def short_clock(ms):
    return datetime.fromtimestamp(ms/1000, TZ).strftime('%H:%M:%S.%f')[:-3]


def candle_clock(ms):
    return datetime.fromtimestamp(ms/1000, TZ).strftime('%I:%M %p')


def minutes(ms):
    return f'{max(0,ms)/60_000:.5f} minutes'


def format_alert(s,t,d,p,stamp,volume,btc_arrow):
    # Snapshot of BTC direction at detection, not at eventual dispatch.
    title = 'BingX (VIP trading coins)' + (' '+btc_arrow if btc_arrow else '')
    vol = 'N/A' if volume is None or not math.isfinite(volume) or volume < 0 else f'{volume:,.2f} USDT'
    emoji = '🟢' if d == 'LONG' else '🔴'
    return (f'{title}\n\nCoin: {s}\nTimeframe: 1H\nSignal: {d} {emoji}\n\n'
            f'Price: {p:.15g} USDT\nSignal detected: {short_clock(stamp)}\n'
            'Telegram sent: Pending\nDelay: Pending\n\n'
            f'Volume: 24h Volume {vol}\nAlert Delay: Pending\n'
            f'Candle time: {candle_clock(t)}\n\nDeveloper: AlHakimi🥇')


def timing_fields(text,dispatch_ms,accepted_ms=None,stamp=None):
    # Keep V1.2 queued text compatible with restored state. New text has
    # named placeholders, never guessed acceptance time. No change to schema.
    if 'Telegram sent: Pending\nDelay: Pending' not in text:
        result = text+f'\nDispatch delay: {dispatch_ms} ms'
        if dispatch_ms > 5000:
            result += '\nDelayed delivery — check current market before use.'
        if accepted_ms is not None:
            result += f'\nTelegram accepted: {clock(accepted_ms)}\nDelay: {max(0,accepted_ms-stamp)} ms'
        return result
    result = text.replace('Alert Delay: Pending',f'Alert Delay: {minutes(dispatch_ms)}',1)
    if accepted_ms is not None:
        result = result.replace('Telegram sent: Pending\nDelay: Pending',
            f'Telegram sent: {short_clock(accepted_ms)}\nDelay: {minutes(accepted_ms-stamp)}',1)
    if dispatch_ms > 5000 or (accepted_ms is not None and accepted_ms-stamp > 5000):
        result += '\nDelayed delivery — check current market before use.'
    return result


def positive(v):
    v = float(v)
    if not math.isfinite(v) or v <= 0:
        raise ValueError('invalid price')
    return v


def parse_klines(data):
    # Same linear-swap list / nested K formats exercised in V1.1.
    if isinstance(data, list):
        items = [(k, 'T' if 'T' in k else 't') for k in data]
    elif isinstance(data, dict) and isinstance(data.get('K'), dict):
        items = [(data['K'], 't')]
    elif isinstance(data, dict):
        items = [(data, 't' if 't' in data else 'T')]
    else:
        raise ValueError('unknown kline envelope')
    rows = [(int(k[key]), positive(k['c'])) for k,key in items]
    if not rows or any(t <= 0 or t % H for t,_ in rows):
        raise ValueError('unaligned kline')
    return sorted(rows)


@dataclass
class BTCTrend:
    # Independent, optional live 6H candle. Never blocks or gates RSI signals.
    candle: int = 0
    opening: float = 0.0
    closing: float = 0.0
    received: int = 0
    event: int = 0

    def update(self,frame,received):
        if frame.get('dataType') != BTC_TOPIC:
            return False
        event = int(frame.get('ts') or 0)
        if event and (event < self.event or event > received+5000 or received-event > BTC_FRESH_MS):
            return False
        data = frame['data']
        if isinstance(data,list):
            items = [(k,('T','t')) for k in data]
        elif isinstance(data,dict) and isinstance(data.get('K'),dict):
            items = [(data['K'],('t',))]
        elif isinstance(data,dict):
            items = [(data,('t','T'))]
        else:
            raise ValueError('unknown BTC 6H kline envelope')
        candidates = []
        for k,keys in items:
            for key in keys:
                if key not in k:
                    continue
                t = int(k[key])
                # BingX supplies the opening timestamp. Ignore closed candles,
                # future candles and close-time fields, even during rollover.
                if t > 0 and t % H == 0 and t <= received < t+BTC_PERIOD:
                    candidates.append((t,positive(k['o']),positive(k['c'])))
                    break
        if not candidates:
            return False
        t,o,c = max(candidates,key=lambda row:row[0])
        if t < self.candle:
            return False
        self.candle,self.opening,self.closing,self.received = t,o,c,received
        self.event = max(self.event,event)
        return True

    def arrow(self,stamp):
        if not (self.candle > 0 and self.candle <= stamp < self.candle+BTC_PERIOD and
                0 <= stamp-self.received <= BTC_FRESH_MS):
            return ''
        return '⏫' if self.closing > self.opening else '⏬' if self.closing < self.opening else ''


def advance(g, l, old, new):
    d = new-old
    return (5*g+max(d,0))/6, (5*l+max(-d,0))/6


def seed(rows):
    p = [v for _,v in rows]
    if len(p) < 7:
        raise ValueError('RSI needs seven prices')
    d = [b-a for a,b in zip(p,p[1:])]
    g = sum(max(x,0) for x in d[:6])/6
    l = sum(max(-x,0) for x in d[:6])/6
    for a,b in zip(p[6:],p[7:]):
        g,l = advance(g,l,a,b)
    return g,l


def rsi(g,l):
    if l == 0:
        return 100.0 if g else 50.0
    return 100-100/(1+g/l)


def reference_rsi(prices):
    # Independent Decimal calculation; NOT a BingX chart reference.
    with localcontext() as ctx:
        ctx.prec = 40
        p = [Decimal(str(x)) for x in prices]
        d = [b-a for a,b in zip(p,p[1:])]
        u = [max(x,Decimal(0)) for x in d]
        v = [max(-x,Decimal(0)) for x in d]
        a,b = sum(u[:6])/6,sum(v[:6])/6
        for x,y in zip(u[6:],v[6:]):
            a = a*Decimal(5)/6+x/6
            b = b*Decimal(5)/6+y/6
        return float(100*a/(a+b)) if a+b else 50.0


def direction(v):
    return 'LONG' if v <= LONG_MAX else 'SHORT' if v >= SHORT_MIN else None


def valid_rows(rows, last=None):
    return (MIN_HISTORY <= len(rows) <= HISTORY and
            all(t > 0 and t % H == 0 and math.isfinite(p) and p > 0 for t,p in rows) and
            all(b[0]-a[0] == H for a,b in zip(rows,rows[1:])) and
            (last is None or rows[-1][0] == last))


@dataclass
class State:
    rows: list = field(default_factory=list)
    g: float = 0.0
    l: float = 0.0
    source: str = 'REST'
    live: tuple = (0,0.0)
    seen: dict = field(default_factory=dict)
    trades: dict = field(default_factory=dict)
    connected: bool = False
    continuity: bool = False
    ready: bool = False
    pending: bool = False
    quarantine: bool = False
    failures: int = 0
    last_kline: int = 0
    last_event: int = 0
    rsi_value: float | None = None
    boundary: int = 0
    first_live: int = 0
    audited_at: int = 0
    sent: set = field(default_factory=set)

    def load(self, rows, source='REST'):
        self.rows = rows[-HISTORY:]
        self.g,self.l = seed(self.rows)
        self.source = source
        self.ready = True

    def roll(self,t,p):
        # Reseed on the same bounded window to keep REST and WS paths aligned.
        self.load(self.rows+[(t,p)], 'WS-INFERRED')

    def value(self,p):
        return rsi(*advance(self.g,self.l,self.rows[-1][1],p))


class Store:
    def __init__(self, filename):
        self.lock = None
        if filename != ':memory:':
            import fcntl
            p = Path(filename).expanduser().resolve()
            p.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
            os.umask(0o077)
            self.lock = open(str(p)+'.lock','a')
            try:
                fcntl.flock(self.lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except OSError:
                self.lock.close()
                raise RuntimeError('STATE_ALREADY_IN_USE') from None
            filename = str(p)
        self.db = sqlite3.connect(filename,timeout=5)
        self.db.execute('PRAGMA journal_mode=WAL')
        self.db.execute('PRAGMA synchronous=FULL')
        self.db.execute('PRAGMA foreign_keys=ON')
        self.db.executescript('''
        CREATE TABLE IF NOT EXISTS candles (
          symbol TEXT PRIMARY KEY, rows_json TEXT NOT NULL, source TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS quarantine (
          symbol TEXT PRIMARY KEY, at INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS signals (
          id TEXT PRIMARY KEY, stamp INTEGER NOT NULL, candle INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS outbox (
          id TEXT NOT NULL REFERENCES signals(id), chat TEXT NOT NULL,
          label TEXT NOT NULL, text TEXT NOT NULL, stamp INTEGER NOT NULL,
          state TEXT NOT NULL DEFAULT 'pending', attempts INTEGER NOT NULL DEFAULT 0,
          due INTEGER NOT NULL DEFAULT 0, PRIMARY KEY(id,chat));
        CREATE INDEX IF NOT EXISTS outbox_due ON outbox(chat,state,due,stamp);
        ''')

    def close(self):
        self.db.close()
        if self.lock:
            self.lock.close()

    def load(self,s):
        x = self.db.execute('SELECT rows_json,source FROM candles WHERE symbol=?',(s,)).fetchone()
        if x:
            try:
                rows = [(int(t),positive(p)) for t,p in json.loads(x[0])]
                if valid_rows(rows) and rows[-1][0] < hour():
                    return rows,x[1]
            except (ValueError,TypeError):
                pass
        return None

    def save(self,s,st):
        with self.db:
            self.db.execute('INSERT OR REPLACE INTO candles VALUES(?,?,?)',
                            (s,json.dumps(st.rows,separators=(',',':')),st.source))

    def invalidate(self,s):
        with self.db:
            self.db.execute('DELETE FROM candles WHERE symbol=?',(s,))

    def quarantined(self):
        return {r[0] for r in self.db.execute('SELECT symbol FROM quarantine')}

    def quarantine(self,s):
        with self.db:
            self.db.execute('INSERT OR IGNORE INTO quarantine VALUES(?,?)',(s,now_ms()))

    def add(self,s,t,d,stamp,text,chats):
        key = f'{s}:{t}:{d}'
        with self.db:
            cur = self.db.execute('INSERT OR IGNORE INTO signals VALUES(?,?,?)',(key,stamp,t))
            if cur.rowcount != 1:
                return False
            self.db.executemany('INSERT INTO outbox(id,chat,label,text,stamp,due) VALUES(?,?,?,?,?,?)',
                                [(key,c,label,text,stamp,stamp) for label,c in chats.items()])
        return True

    def next(self,chat):
        return self.db.execute('''SELECT id,text,stamp,attempts FROM outbox
            WHERE chat=? AND state='pending' AND due<=? ORDER BY stamp,id LIMIT 1''',
            (chat,now_ms())).fetchone()

    def finish(self,key,chat,state):
        with self.db:
            self.db.execute('UPDATE outbox SET state=? WHERE id=? AND chat=?',(state,key,chat))

    def retry(self,key,chat,delay):
        with self.db:
            self.db.execute('UPDATE outbox SET attempts=attempts+1,due=? WHERE id=? AND chat=?',
                            (now_ms()+int(delay*1000),key,chat))

    def prune(self,ttl):
        with self.db:
            cur = self.db.execute("UPDATE outbox SET state='expired' WHERE state='pending' AND stamp<?",(now_ms()-ttl,))
            expired = cur.rowcount
            cutoff = now_ms()-7*24*H
            self.db.execute("DELETE FROM outbox WHERE state!='pending' AND stamp<?",(cutoff,))
            self.db.execute('DELETE FROM signals WHERE stamp<? AND NOT EXISTS (SELECT 1 FROM outbox WHERE outbox.id=signals.id)',(cutoff,))
        return expired

    def pending(self):
        return self.db.execute("SELECT count(*) FROM outbox WHERE state='pending'").fetchone()[0]


class TelegramError(Exception):
    def __init__(self,code,retry=0):
        self.code,self.retry = code,retry
        super().__init__(f'Telegram code {code}')


class Scanner:
    def __init__(self,session,store,continuous=False):
        self.http,self.store,self.continuous = session,store,continuous
        self.states,self.vol = {},{}
        self.btc = BTCTrend()
        self.jobs = asyncio.PriorityQueue()
        self.serial = 0
        self.rest_lock = asyncio.Lock()
        self.last_rest = 0.0
        self.token = os.getenv('TELEGRAM_BOT_TOKEN','').strip()
        self.chats = {k:v for k,v in {'BOT':os.getenv('TELEGRAM_CHAT_ID','').strip(),
                     'VIP':os.getenv('TELEGRAM_VIP_CHAT_ID','').strip()}.items() if v}
        if not self.token:
            self.chats = {}
        self.wake = {k:asyncio.Event() for k in self.chats}
        self.stats = Counter()
        self.examples = set()
        self.started = time.monotonic()
        self.empty_since = self.good_since = None
        self.rsi_min,self.rsi_max = 100.,0.
        self.ttl = int(os.getenv('ALERT_TTL_SECONDS','300'))*1000
        if self.ttl < 10_000:
            raise ValueError('ALERT_TTL_SECONDS too small')
        self.retry_handles = set()

    async def rest(self,path,**params):
        async with self.rest_lock:
            await asyncio.sleep(max(0,1.1-(time.monotonic()-self.last_rest)))
            self.last_rest = time.monotonic()
            async with self.http.get(API+path,params=params) as resp:
                if resp.status == 429:
                    await asyncio.sleep(5)
                resp.raise_for_status()
                body = await resp.json()
            if str(body.get('code')) != '0':
                raise RuntimeError('BingX code '+str(body.get('code')))
            return body['data']

    async def universe(self):
        trad = await self.rest('/openApi/swap/v1/quote/tradingSchedule')
        noncrypto = {x['symbol'] for x in trad}
        rows = await self.rest('/openApi/swap/v2/quote/contracts')
        result = []
        for x in rows:
            s = x['symbol']
            launch = int(x.get('launchTime') or 0)
            if (s.endswith('-USDT') and s not in EXCLUDED and s not in noncrypto and
                str(x.get('status')) == '1' and 0 < launch <= now_ms()-MIN_AGE_DAYS*24*H):
                result.append(s)
        if SAMPLE:
            result = [s for s in result if s in ('BTC-USDT','ETH-USDT','SOL-USDT','XRP-USDT','ADA-USDT')]
        if len(result) < (3 if SAMPLE else 1):
            raise RuntimeError('No eligible markets')
        return list(dict.fromkeys(result))

    def schedule(self,s,priority=0):
        st = self.states[s]
        if st.pending or st.quarantine:
            return
        st.pending = True
        self.serial += 1
        self.jobs.put_nowait((priority,self.serial,s))

    def retry_history(self,s,delay):
        # Keep failed symbols out of the way of other history requests.
        loop = asyncio.get_running_loop()
        handle = None
        def later():
            self.retry_handles.discard(handle)
            self.states[s].pending = False
            self.schedule(s,20)
        handle = loop.call_later(delay,later)
        self.retry_handles.add(handle)

    async def markets(self):
        syms = await self.universe()
        excluded = self.store.quarantined()
        for s in syms:
            st = self.states[s] = State()
            if s in excluded:
                st.quarantine = True
                continue
            cached = self.store.load(s)
            if cached:
                rows,source = cached
                st.load(rows,source)
                # Only confirmed REST cache can become ready without repair.
                st.ready = rows[-1][0] == hour()-H and source in ('REST','REST-TAIL')
                if st.ready:
                    self.stats['cache_hit'] += 1
                    continue
                if source not in ('REST','REST-TAIL'):
                    st.source = 'CACHE-UNVERIFIED'
            self.schedule(s,10)
        if all(st.quarantine for st in self.states.values()):
            raise RuntimeError('All markets quarantined')
        log.info('MARKET eligible=%d strict=%s sample=%s cache_ready=%d persisted_quarantine=%d',
                 len(self.states),STRICT,SAMPLE,self.stats['cache_hit'],len(excluded))

    async def history_worker(self):
        while True:
            _,_,s = await self.jobs.get()
            st = self.states[s]
            try:
                if st.quarantine or (st.ready and st.rows and st.rows[-1][0] == hour()-H):
                    st.pending = False
                    continue
                h = hour()
                if now_ms()-h < 2500:
                    await asyncio.sleep(max(0,(2500-(now_ms()-h))/1000))
                h = hour()
                old = dict(st.rows)
                gap = (h-st.rows[-1][0])//H if st.rows else HISTORY
                # On restart, recheck the entire cached window if inferred.
                # During a live boundary repair verify only a small tail.
                limit = HISTORY+1 if not st.rows or gap > 20 else max(4,gap+3)
                if st.source == 'CACHE-UNVERIFIED':
                    limit = HISTORY+1
                data = await self.rest('/openApi/swap/v3/quote/klines',symbol=s,interval='1h',limit=limit)
                self.stats['rest_history'] += 1
                fresh = {int(x['time']):positive(x['close']) for x in data if int(x['time']) < h}
                if hour() != h:
                    st.pending = False
                    self.schedule(s)
                    continue
                # If a WS roll completed while REST was in flight, reconcile current state.
                old = dict(st.rows)
                corrections = sum(t in old and old[t] != p for t,p in fresh.items())
                old.update(fresh)
                rows = sorted(old.items())[-HISTORY:]
                if h-H not in fresh or not valid_rows(rows,h-H):
                    raise ValueError('missing or non-contiguous candles')
                if st.quarantine:
                    st.pending = False
                    continue
                prior_source = st.source
                source = 'REST' if limit >= HISTORY+1 else ('REST-TAIL' if prior_source in ('REST','REST-TAIL') else 'REST-TAIL-UNVERIFIED')
                st.load(rows,source)
                self.store.save(s,st)
                st.failures = 0
                st.pending = False
                if corrections:
                    self.stats['corrections'] += corrections
                    log.warning('REST_CORRECTION %s count=%d',s,corrections)
                log.info('READY %s candles=%d source=%s',s,len(rows),st.source)
                self.evaluate(s)
            except (aiohttp.ClientError, asyncio.TimeoutError, ValueError, KeyError, TypeError, RuntimeError) as e:
                # A live WS rollover may have made the history request obsolete.
                if st.ready and st.rows and st.rows[-1][0] == hour()-H:
                    st.pending = False
                    continue
                st.ready = False
                st.failures += 1
                log.warning('HISTORY %s attempt=%d error=%s detail=%s',s,st.failures,type(e).__name__,str(e)[:120])
                if st.failures >= 3:
                    st.quarantine = True
                    st.pending = False
                    self.store.quarantine(s)
                    log.warning('QUARANTINED %s',s)
                else:
                    self.retry_history(s, min(30,2**st.failures))
            finally:
                self.jobs.task_done()

    def evaluate(self,s):
        st = self.states[s]
        h = hour()
        t,p = st.live
        if st.quarantine or not st.connected or t != h or not st.rows or now_ms()-st.last_kline > FRESH_MS:
            return
        last = st.rows[-1][0]
        if last != h-H:
            previous = st.seen.get(h-H)
            tr_time,tr_price = st.trades.get(h-H,(0,0.))
            clean = (not STRICT and st.ready and st.continuity and last == h-2*H and
                     previous is not None and h-H <= tr_time < h and
                     math.isclose(previous,tr_price,rel_tol=1e-12,abs_tol=0))
            if clean:
                st.roll(h-H,previous)
                self.store.save(s,st)
                self.stats['roll_ws'] += 1
                log.info('ROLLOVER %s source=WS-INFERRED delay_ms=%d',s,now_ms()-h)
            else:
                if now_ms()-h >= BOUNDARY_GRACE_MS:
                    self.schedule(s)
                return
        if not st.ready:
            return
        if st.boundary != h:
            previous_boundary = st.boundary
            st.boundary = h
            log.info('%s %s source=%s delay_ms=%d', 'BOUNDARY_READY' if previous_boundary else 'INITIAL_READY',s,st.source,max(0,now_ms()-h))
        start = time.monotonic_ns()
        v = st.value(p)
        st.rsi_value = v
        self.stats['rsi_evaluations'] += 1
        self.rsi_min = min(self.rsi_min,v)
        self.rsi_max = max(self.rsi_max,v)
        # Periodic independent numeric checks, plus every threshold candidate.
        d = direction(v)
        candidate = d is not None and (t,d) not in st.sent
        if candidate or min(abs(v-LONG_MAX),abs(v-SHORT_MIN)) < 1e-10 or now_ms()-st.audited_at >= 60_000:
            ref = reference_rsi([x[1] for x in st.rows]+[p])
            err = abs(ref-v)
            self.stats['rsi_audits'] += 1
            st.audited_at = now_ms()
            if err > 1e-7 or (direction(ref) != d and min(abs(v-LONG_MAX),abs(v-SHORT_MIN)) > 1e-10):
                self.stats['rsi_mismatch'] += 1
                st.ready = False
                self.store.invalidate(s)
                self.schedule(s)
                log.error('RSI_MISMATCH %s error=%.10g',s,err)
                return
            if min(abs(v-LONG_MAX),abs(v-SHORT_MIN)) < 1e-10:
                v = ref
                d = direction(v)
        if not d:
            return
        self.stats['threshold_hits'] += 1
        st.sent = {k for k in st.sent if k[0] >= t-H}
        if (t,d) in st.sent:
            return
        stamp = now_ms()
        text = format_alert(s,t,d,p,stamp,self.vol.get(s),self.btc.arrow(stamp))
        inserted = self.store.add(s,t,d,stamp,text,self.chats)
        st.sent.add((t,d))
        if inserted:
            self.stats['detected'] += 1
            self.stats[d] += 1
            log.info('SIGNAL %s %s RSI=%.8f calc_and_store_ms=%.3f base=%s',
                     s,d,v,(time.monotonic_ns()-start)/1e6,st.source)
            for event in self.wake.values():
                event.set()
            if not self.chats:
                log.info('DRY_RUN %s %s',s,d)

    def kline(self,s,t,p):
        st = self.states[s]
        h = hour()
        if st.quarantine or t % H or not h-H <= t <= h:
            return
        if t == h-H:
            st.seen[t] = p
            if st.rows and st.rows[-1][0] == t and st.source == 'WS-INFERRED' and st.rows[-1][1] != p:
                st.ready = False
                st.continuity = False
                self.store.invalidate(s)
                self.schedule(s)
                self.stats['late_corrections'] += 1
                log.warning('LATE_CORRECTION %s',s)
            self.evaluate(s)
            return
        if st.last_kline and now_ms()-st.last_kline > FRESH_MS:
            st.continuity = False
        if st.live[0] != t:
            st.first_live = now_ms()
        st.live = (t,p)
        st.seen[t] = p
        st.seen = {k:v for k,v in st.seen.items() if k >= h-H}
        st.last_kline = now_ms()
        self.evaluate(s)
        if st.ready and st.rows and st.rows[-1][0] == h-H:
            st.continuity = True

    def observe(self,kind,detail):
        self.stats[kind] += 1
        if kind not in self.examples:
            self.examples.add(kind)
            log.info('WS_SAMPLE %s %s',kind,str(detail)[:350])

    def frame(self,x,active):
        topic = x.get('dataType','')
        s = topic.split('@')[0]
        if s not in self.states or s not in active:
            self.observe('unknown',{'keys':list(x),'topic':topic})
            return
        st = self.states[s]
        if st.quarantine:
            return
        data = x.get('data')
        if topic.endswith('@kline_1h'):
            rows = parse_klines(data)
            self.observe('kline_list' if isinstance(data,list) else 'kline_dict',{'topic':topic,'data':data})
            event = int(x.get('ts') or 0)
            if event and event < st.last_event:
                self.stats['out_of_order'] += 1
                return
            if event:
                st.last_event = event
            for t,p in rows:
                self.kline(s,t,p)
        elif topic.endswith('@trade'):
            trades = data if isinstance(data,list) else [data]
            if not trades:
                return
            for tr in trades:
                tt = int(tr['T'])
                th = tt//H*H
                if hour()-H <= th <= hour() and tt >= st.trades.get(th,(0,0))[0] and tt <= now_ms()+5000:
                    price = positive(tr['p'])
                    old_trade = st.trades.get(th,(0,0.))
                    st.trades[th] = (tt,price)
                    if (th == hour()-H and st.source == 'WS-INFERRED' and st.rows and
                        st.rows[-1][0] == th and tt > old_trade[0] and
                        not math.isclose(st.rows[-1][1],price,rel_tol=1e-12,abs_tol=0)):
                        st.ready = False
                        st.continuity = False
                        self.store.invalidate(s)
                        self.schedule(s)
                        self.stats['late_corrections'] += 1
                        log.warning('LATE_TRADE_CORRECTION %s',s)
                    st.trades = {k:v for k,v in st.trades.items() if k >= hour()-H}
            self.observe('trade',{'topic':topic,'data':data})
            if st.rows and st.rows[-1][0] != hour()-H:
                self.evaluate(s)
        else:
            self.observe('unknown_topic',topic)

    async def socket(self,symbols):
        delay = 1
        while True:
            active = [s for s in symbols if not self.states[s].quarantine]
            if not active:
                return
            try:
                async with self.http.ws_connect(WS,heartbeat=25,max_msg_size=8*1024*1024) as ws:
                    ids = {}
                    active_set = set(active)
                    self.stats['connections'] += 1
                    log.info('WS_CONNECTED group=%s symbols=%d',active[0],len(active))
                    last_market = time.monotonic()
                    for s in active:
                        st = self.states[s]
                        st.connected = True
                        st.continuity = False
                        st.live = (0,0.)
                        st.last_kline = st.last_event = 0
                        st.seen.clear()
                        st.trades.clear()
                        if st.rows and st.rows[-1][0] != hour()-H:
                            st.ready = False
                            self.schedule(s)
                    async def subscribe():
                        for s in active:
                            for topic in ('kline_1h','trade'):
                                i = uuid.uuid4().hex
                                ids[i] = (s,topic)
                                await ws.send_json({'id':i,'reqType':'sub','dataType':s+'@'+topic})
                                await asyncio.sleep(.08)
                    sub = asyncio.create_task(subscribe())
                    try:
                        while True:
                            m = await asyncio.wait_for(ws.receive(),timeout=45)
                            if sub.done():
                                sub.result()
                            if m.type == aiohttp.WSMsgType.BINARY:
                                raw = gzip.decompress(m.data).decode() if m.data[:2] == b'\x1f\x8b' else m.data.decode()
                            elif m.type == aiohttp.WSMsgType.TEXT:
                                raw = m.data
                            else:
                                break
                            self.stats['frames'] += 1
                            if time.monotonic()-last_market > 90:
                                raise RuntimeError('No market frames for 90s')
                            if raw.strip() == 'Ping':
                                self.stats['ping'] += 1
                                await ws.send_str('Pong')
                                continue
                            try:
                                x = json.loads(raw)
                                if not isinstance(x,dict):
                                    raise ValueError('non-object')
                                if str(x.get('code',0)) != '0':
                                    self.stats['rejected'] += 1
                                    log.warning('WS_REJECT group=%s code=%s',active[0],x.get('code'))
                                    raise RuntimeError('subscription rejected')
                                if x.get('id') in ids and not x.get('data'):
                                    self.stats['ack'] += 1
                                    continue
                                before = sum(self.stats[k] for k in ('kline_list','kline_dict','trade'))
                                self.frame(x,active_set)
                                if sum(self.stats[k] for k in ('kline_list','kline_dict','trade')) > before:
                                    last_market = time.monotonic()
                                    delay = 1
                            except (ValueError,KeyError,TypeError,AttributeError) as e:
                                self.stats['bad'] += 1
                                if self.stats['bad'] <= 10 or self.stats['bad']%100 == 0:
                                    log.warning('BAD_WS_FRAME %s',type(e).__name__)
                    finally:
                        sub.cancel()
                        await asyncio.gather(sub,return_exceptions=True)
            except (aiohttp.ClientError,asyncio.TimeoutError,RuntimeError,ValueError,OSError) as e:
                self.stats['reconnect'] += 1
                log.warning('WS_RECONNECT group=%s error=%s',active[0],type(e).__name__)
            finally:
                for s in active:
                    self.states[s].connected = False
                    self.states[s].continuity = False
            await asyncio.sleep(delay)
            delay = min(30,delay*2)

    async def btc_socket(self):
        # Own socket; a rejected subscription or disconnect cannot reset the
        # hourly scanner's sockets, and no extra REST quota is consumed.
        backoff = 1
        while True:
            self.btc = BTCTrend()
            try:
                async with self.http.ws_connect(WS,heartbeat=25,max_msg_size=1024*1024) as ws:
                    await ws.send_json({'id':uuid.uuid4().hex,'reqType':'sub','dataType':BTC_TOPIC})
                    last_market = time.monotonic()
                    while True:
                        m = await asyncio.wait_for(ws.receive(),timeout=45)
                        if m.type == aiohttp.WSMsgType.BINARY:
                            raw = gzip.decompress(m.data).decode() if m.data[:2] == b'\x1f\x8b' else m.data.decode()
                        elif m.type == aiohttp.WSMsgType.TEXT:
                            raw = m.data
                        else:
                            break
                        if raw.strip() == 'Ping':
                            await ws.send_str('Pong')
                        else:
                            try:
                                x = json.loads(raw)
                                if not isinstance(x,dict):
                                    raise ValueError('non-object')
                                if str(x.get('code',0)) != '0':
                                    raise RuntimeError('BTC 6H subscription rejected')
                                if not x.get('data'):
                                    if time.monotonic()-last_market > 45:
                                        raise RuntimeError('No current BTC 6H data for 45s')
                                    continue
                                previous = self.btc.candle
                                if self.btc.update(x,now_ms()):
                                    last_market = time.monotonic()
                                    backoff = 1
                                    if self.btc.candle != previous:
                                        log.info('BTC_6H_READY candle=%s open=%s close=%s',clock(self.btc.candle),self.btc.opening,self.btc.closing)
                            except (ValueError,KeyError,TypeError,AttributeError,OverflowError) as e:
                                self.stats['btc_bad'] += 1
                                if self.stats['btc_bad'] <= 5:
                                    log.warning('BTC_6H_BAD_FRAME type=%s',type(e).__name__)
                        if time.monotonic()-last_market > 45:
                            raise RuntimeError('No current BTC 6H data for 45s')
            except (aiohttp.ClientError,asyncio.TimeoutError,RuntimeError,ValueError,OSError,EOFError) as e:
                self.stats['btc_reconnect'] += 1
                log.warning('BTC_6H_RECONNECT type=%s',type(e).__name__)
            finally:
                self.btc = BTCTrend()
            await asyncio.sleep(backoff)
            backoff = min(30,backoff*2)

    async def ticker(self):
        while True:
            try:
                data = await self.rest('/openApi/swap/v2/quote/ticker')
                self.vol = {x['symbol']:float(x['quoteVolume']) for x in data if x.get('quoteVolume') is not None}
            except (aiohttp.ClientError,asyncio.TimeoutError,RuntimeError,ValueError,KeyError,TypeError) as e:
                log.warning('TICKER %s',type(e).__name__)
            await asyncio.sleep(60)

    async def tg(self,method,payload):
        async with self.http.post('https://api.telegram.org/bot'+self.token+'/'+method,json=payload) as resp:
            try:
                body = await resp.json()
            except (aiohttp.ContentTypeError,ValueError):
                raise TelegramError(resp.status) from None
            if not body.get('ok'):
                raise TelegramError(int(body.get('error_code') or resp.status),
                                    float(body.get('parameters',{}).get('retry_after',0)))
            return body['result']

    async def check_telegram(self,send=False):
        if not self.token or set(self.chats) != {'BOT','VIP'} or len(set(self.chats.values())) != 2:
            raise RuntimeError('Missing or duplicate Telegram destinations')
        bot = await self.tg('getMe',{})
        if bot.get('username','').lower() != 'alhakimi7_bot':
            raise RuntimeError('Unexpected bot username')
        async def check(label,chat):
            info = await self.tg('getChat',{'chat_id':chat})
            if info.get('type') != ('private' if label == 'BOT' else 'channel'):
                raise RuntimeError('Wrong Telegram chat type')
            if label == 'VIP':
                member = await self.tg('getChatMember',{'chat_id':chat,'user_id':bot['id']})
                if member.get('status') != 'administrator' or not member.get('can_post_messages'):
                    raise RuntimeError('VIP posting permission missing')
            if send:
                await self.tg('sendMessage',{'chat_id':chat,'text':
                    f'Alhakimi100 V{VERSION}\nTELEGRAM CONNECTION TEST\nRSI-6 | Timeframe: 1H\n'
                    f'LONG <= {LONG_MAX:g}\nSHORT >= {SHORT_MIN:g}\nTEST ONLY - NOT A TRADE SIGNAL\nDeveloper: AlHakimi🥇'})
            log.info('TELEGRAM_%s PASS',label)
        await asyncio.gather(*(check(k,v) for k,v in self.chats.items()))
        log.info('TELEGRAM_CONNECTION_PASS')

    async def sender(self,label,chat):
        wake = self.wake[label]
        while True:
            wake.clear()
            row = self.store.next(chat)
            if row is None:
                try:
                    await asyncio.wait_for(wake.wait(),timeout=1)
                except asyncio.TimeoutError:
                    pass
                continue
            key,text,stamp,attempts = row
            if now_ms()-stamp > self.ttl:
                self.store.finish(key,chat,'expired')
                self.stats['expired'] += 1
                log.warning('ALERT_EXPIRED %s destination=%s',key,label)
                continue
            start = time.monotonic_ns()
            try:
                delay = max(0,now_ms()-stamp)
                message = timing_fields(text,delay)
                result = await self.tg('sendMessage',{'chat_id':chat,'text':message})
            except (TelegramError,aiohttp.ClientError,asyncio.TimeoutError) as e:
                code = e.code if isinstance(e,TelegramError) else 0
                if code in (400,401,403,404):
                    self.store.finish(key,chat,'failed')
                    self.stats['telegram_failed'] += 1
                    log.error('TELEGRAM_ERROR %s destination=%s code=%s permanent=1',key,label,code)
                else:
                    retry = max(1,getattr(e,'retry',0),min(60,2**min(attempts,6)))
                    self.store.retry(key,chat,retry)
                    self.stats['telegram_retry'] += 1
                    log.warning('TELEGRAM_RETRY %s destination=%s code=%s delay=%s',key,label,code,retry)
                    if code == 429:
                        await asyncio.sleep(retry)
                continue
            accepted = now_ms()
            self.store.finish(key,chat,'sent')
            self.stats['delivered'] += 1
            log.info('SENT %s destination=%s delay=%dms request_ms=%.3f',key,label,max(0,accepted-stamp),(time.monotonic_ns()-start)/1e6)
            # Never re-send the original if editing the timing fields fails.
            try:
                await self.tg('editMessageText',{'chat_id':chat,'message_id':result['message_id'],
                    'text':timing_fields(text,delay,accepted,stamp)})
            except (TelegramError,aiohttp.ClientError,asyncio.TimeoutError,KeyError) as e:
                log.warning('TELEGRAM_EDIT_ERROR destination=%s type=%s',label,type(e).__name__)
                if getattr(e,'code',0) == 429:
                    await asyncio.sleep(max(1,e.retry))
            await asyncio.sleep(3 if label == 'VIP' else 1)

    async def monitor(self):
        last_report = last_prune = 0.
        while True:
            h = hour()
            for s,st in self.states.items():
                if st.quarantine:
                    continue
                if st.last_kline and now_ms()-st.last_kline > FRESH_MS:
                    st.continuity = False
                if st.rows and st.rows[-1][0] != h-H and now_ms()-h >= BOUNDARY_GRACE_MS:
                    self.evaluate(s)
                    if st.rows[-1][0] != h-H:
                        self.schedule(s)
            m = time.monotonic()
            if m-last_report >= 10:
                last_report = m
                eligible = sum(not st.quarantine for st in self.states.values())
                ready = sum(not st.quarantine and st.ready and st.connected and st.rows and st.rows[-1][0] == h-H
                            and st.live[0] == h and now_ms()-st.last_kline <= FRESH_MS for st in self.states.values())
                q = len(self.states)-eligible
                log.info('PROGRESS ready=%d/%d quarantined=%d detected=%d delivered=%d queue=%d outbox=%d',
                         ready,len(self.states),q,self.stats['detected'],self.stats['delivered'],self.jobs.qsize(),self.store.pending())
                log.info('WS_STATS frames=%d ack=%d kline_list=%d kline_dict=%d trade=%d bad=%d unknown=%d reconnect=%d rejected=%d eligible=%d',
                         *(self.stats[k] for k in ('frames','ack','kline_list','kline_dict','trade','bad','unknown','reconnect','rejected')),eligible)
                log.info('BTC_6H_STATUS arrow=%s candle=%s age_ms=%s reconnect=%d bad=%d',
                         self.btc.arrow(now_ms()) or 'NONE',clock(self.btc.candle) if self.btc.candle else 'N/A',
                         now_ms()-self.btc.received if self.btc.received else 'N/A',self.stats['btc_reconnect'],self.stats['btc_bad'])
                log.info('RSI_AUDIT evaluations=%d audits=%d mismatch=%d min=%.8f max=%.8f threshold_hits=%d long=%d short=%d ws_roll=%d rest_history=%d corrections=%d',
                         self.stats['rsi_evaluations'],self.stats['rsi_audits'],self.stats['rsi_mismatch'],
                         self.rsi_min if self.stats['rsi_evaluations'] else float('nan'),
                         self.rsi_max if self.stats['rsi_evaluations'] else float('nan'),
                         *(self.stats[k] for k in ('threshold_hits','LONG','SHORT','roll_ws','rest_history','corrections')))
                if not eligible:
                    raise RuntimeError('FAIL_FAST all markets quarantined')
                if m-self.started > 90 and not (self.stats['kline_list'] or self.stats['kline_dict']):
                    raise RuntimeError('FAIL_FAST no parsed kline within 90s')
                if not any(st.pending for st in self.states.values()):
                    if ready == 0:
                        if self.empty_since is None:
                            self.empty_since = m
                        elif m-self.empty_since >= 60:
                            raise RuntimeError('FAIL_FAST zero readiness after history')
                    else:
                        self.empty_since = None
                    if ready/eligible >= .95 and self.stats['trade'] and (not SAMPLE or ready == len(self.states)):
                        if self.good_since is None:
                            self.good_since = m
                        elif m-self.good_since >= 30:
                            log.info('LIVE_GATE PASS ready=%d eligible=%d',ready,eligible)
                            if SAMPLE:
                                return
                    else:
                        self.good_since = None
            if m-last_prune >= 60:
                last_prune = m
                expired = self.store.prune(self.ttl)
                if expired:
                    self.stats['expired'] += expired
                    log.warning('ALERT_EXPIRED count=%d',expired)
            await asyncio.sleep(.25)

    async def refresh(self):
        while True:
            await asyncio.sleep(3600)
            try:
                latest = set(await self.universe())
            except (aiohttp.ClientError,asyncio.TimeoutError,RuntimeError,ValueError,KeyError,TypeError) as e:
                log.warning('MARKET_REFRESH_ERROR %s',type(e).__name__)
                continue
            if latest != set(self.states):
                log.info('MARKET_UNIVERSE_CHANGED restart_required=1')
                raise RuntimeError('MARKET_UNIVERSE_CHANGED')

    async def run(self,stop):
        await self.markets()
        syms = list(self.states)
        monitor = asyncio.create_task(self.monitor())
        stop_task = asyncio.create_task(stop.wait())
        critical = [monitor,asyncio.create_task(self.history_worker()),asyncio.create_task(self.ticker())]
        critical += [asyncio.create_task(self.sender(k,v)) for k,v in self.chats.items()]
        if self.continuous:
            critical.append(asyncio.create_task(self.refresh()))
        sockets = [asyncio.create_task(self.socket(syms[i:i+GROUP])) for i in range(0,len(syms),GROUP)]
        # An all-quarantined socket can finish normally; critical worker exit cannot.
        btc_task = asyncio.create_task(self.btc_socket())
        watched = set(critical+sockets+[stop_task,btc_task])
        try:
            while watched:
                done,_ = await asyncio.wait(watched,return_when=asyncio.FIRST_COMPLETED)
                for task in done:
                    watched.discard(task)
                    if task == stop_task:
                        return
                    if task == btc_task:
                        # An unexpected optional-worker failure is visible but
                        # cannot abort the scanner or invent a BTC direction.
                        self.btc = BTCTrend()
                        try:
                            task.result()
                        except Exception as e:
                            log.error('BTC_6H_WORKER_EXIT type=%s',type(e).__name__)
                        else:
                            log.warning('BTC_6H_WORKER_EXIT normal=1')
                        continue
                    task.result()
                    if task == monitor and SAMPLE:
                        return
                    if task in critical:
                        raise RuntimeError('critical worker ended')
        finally:
            for handle in self.retry_handles:
                handle.cancel()
            for task in critical+sockets+[stop_task,btc_task]:
                task.cancel()
            await asyncio.gather(*critical,*sockets,stop_task,btc_task,return_exceptions=True)


def self_test():
    import tempfile
    import random
    t = 300*H
    up = [(t-(250-i)*H,float(1000+i)) for i in range(250)]
    down = [(a,2000-b) for a,b in up]
    flat = [(a,5.) for a,b in up]
    assert rsi(*seed(up)) == 100 and rsi(*seed(down)) == 0 and rsi(*seed(flat)) == 50
    assert [direction(v) for v in (3.599,3.6,3.601,97.999,98,98.001)] == ['LONG','LONG',None,None,'SHORT','SHORT']
    assert parse_klines([{'T':t,'c':'123'}]) == [(t,123.)]
    assert parse_klines({'K':{'t':t,'T':t+H-1,'c':'123'}}) == [(t,123.)]
    assert direction(0) == 'LONG' and direction(100) == 'SHORT' and direction(5) is None
    btc = BTCTrend()
    b = (t//BTC_PERIOD)*BTC_PERIOD
    def btc_frame(o,c,when=b,nested=False,event=b+1000):
        k = {'o':str(o),'c':str(c)}
        if nested:
            k.update(t=when,T=when+BTC_PERIOD-1)
            data = {'K':k}
        else:
            k['T'] = when
            data = [k]
        return {'dataType':BTC_TOPIC,'ts':event,'data':data}
    assert btc.update(btc_frame(100,101),b+1000) and btc.arrow(b+1000) == '⏫'
    assert btc.arrow(b+1000+BTC_FRESH_MS+1) == ''
    assert not btc.update(btc_frame(100,99,event=b+999),b+2000)
    assert btc.update(btc_frame(100,99,nested=True,event=b+2000),b+2000) and btc.arrow(b+2000) == '⏬'
    assert btc.update(btc_frame(100,100,event=b+3000),b+3000) and btc.arrow(b+3000) == ''
    assert not btc.update(btc_frame(100,101,when=b-BTC_PERIOD,event=b+4000),b+4000)
    assert btc.arrow(b+BTC_PERIOD) == ''
    assert btc.update(btc_frame(100,101,when=b+BTC_PERIOD,event=b+BTC_PERIOD+1),b+BTC_PERIOD+1)
    assert btc.arrow(b+BTC_PERIOD+1) == '⏫'
    for d in ('LONG','SHORT'):
        for arrow in ('⏫','⏬',''):
            msg = format_alert('CORE-USDT',t,d,.006696,t+1000,181110.18,arrow)
            assert msg.splitlines()[0] == 'BingX (VIP trading coins)'+(' '+arrow if arrow else '')
            assert f'Signal: {d}' in msg and 'Timeframe: 1H' in msg
            assert 'Volume: 24h Volume 181,110.18 USDT' in msg and msg.endswith('Developer: AlHakimi🥇')
            pending = timing_fields(msg,764)
            assert 'Telegram sent: Pending' in pending and 'Alert Delay: 0.01273 minutes' in pending
            final = timing_fields(msg,764,t+2050,t+1000)
            assert 'Pending' not in final and 'Delay: 0.01750 minutes' in final
    assert 'Telegram accepted:' in timing_fields('legacy text',1,t+2,t)
    rng = random.Random(17)
    for _ in range(100):
        prices = [rng.uniform(1,100) for _ in range(251)]
        rows = [(t-(250-i)*H,p) for i,p in enumerate(prices[:-1])]
        st = State(); st.load(rows)
        assert abs(st.value(prices[-1])-reference_rsi(prices)) < 1e-7
    global hour,now_ms
    old_hour,old_now = hour,now_ms
    try:
        current = t
        hour = lambda: current
        now_ms = lambda: current+1000
        with tempfile.TemporaryDirectory() as tmp:
            path = str(Path(tmp)/'state.sqlite3')
            store = Store(path)
            sc = Scanner(None,store)
            sc.chats = {'BOT':'1','VIP':'-1001'}
            sc.states['UP-USDT'] = st = State(); st.load(up); st.connected = True
            sc.kline('UP-USDT',t,1250.)
            sc.kline('UP-USDT',t,1250.)
            assert sc.stats['SHORT'] == 1 and store.pending() == 2
            st.trades[t] = (t+H-1000,1250.)
            now_ms = lambda: current+H-500
            sc.kline('UP-USDT',t,1250.)
            current += H
            now_ms = lambda: current+1000
            sc.kline('UP-USDT',current,1251.)
            if STRICT:
                assert st.rows[-1][0] != current-H
            else:
                assert st.rows[-1][0] == current-H and sc.stats['roll_ws'] == 1
                sc.kline('UP-USDT',t,1249.)
                assert not st.ready and store.load('UP-USDT') is None
            sc.states['DOWN-USDT'] = st2 = State()
            st2.load([(a+H,b) for a,b in down]); st2.connected = True
            sc.kline('DOWN-USDT',current,749.)
            assert sc.stats['LONG'] == 1
            store.save('DOWN-USDT',st2)
            store.quarantine('EXCLUDED-USDT')
            row = store.next('1'); assert row
            store.finish(row[0],'1','sent')
            before = store.pending()
            try:
                Store(path)
            except RuntimeError as e:
                assert str(e) == 'STATE_ALREADY_IN_USE'
            else:
                raise AssertionError('duplicate instance lock failed')
            store.close()
            store = Store(path)
            assert store.load('DOWN-USDT') and 'EXCLUDED-USDT' in store.quarantined()
            assert store.pending() == before
            assert not store.add('DOWN-USDT',current,'LONG',now_ms(),'duplicate',sc.chats)
            assert store.next('-1001')
            store.close()
    finally:
        hour,now_ms = old_hour,old_now
    async def test_senders():
        store = Store(':memory:')
        sc = Scanner(None,store)
        sc.chats = {'BOT':'1','VIP':'-1001'}
        sc.wake = {k:asyncio.Event() for k in sc.chats}
        now = now_ms()
        test_msg = format_alert('TEST-USDT',hour(),'LONG',1.,now,10.,'⏫')
        assert store.add('TEST-USDT',hour(),'LONG',now,test_msg,sc.chats)
        seen = asyncio.Event()
        release = asyncio.Event()
        edits = []
        async def fake(method,payload):
            if method == 'sendMessage':
                if payload['chat_id'] == '1':
                    await release.wait()
                    raise TelegramError(403)
                assert 'Telegram sent: Pending' in payload['text']
                seen.set()
            elif method == 'editMessageText':
                assert 'Pending' not in payload['text']
                edits.append(payload['chat_id'])
                raise TelegramError(400) # Editing failure must not re-send.
            return {'message_id':1}
        sc.tg = fake
        tasks = [asyncio.create_task(sc.sender(k,v)) for k,v in sc.chats.items()]
        try:
            await asyncio.wait_for(seen.wait(),2)
            # VIP progresses even though personal is still blocked.
            await asyncio.sleep(0)
            assert sc.stats['delivered'] == 1
            release.set()
            await asyncio.sleep(.01)
            assert sc.stats['telegram_failed'] == 1 and store.pending() == 0
            assert edits == ['-1001'] and sc.stats['delivered'] == 1
            assert store.add('OLD-USDT',hour(),'SHORT',now-600_000,'old',sc.chats)
            assert store.prune(300_000) == 2
        finally:
            for task in tasks:
                task.cancel()
            await asyncio.gather(*tasks,return_exceptions=True)
            store.close()
    asyncio.run(test_senders())
    print('SELF_TEST PASS: RSI reference, thresholds, rollover, late correction, SQLite restore, outbox, lock, independent destinations, expiry, BTC 6H, alert layout and timing, edit failure')


async def main(args):
    filename = os.getenv('SCANNER_DB',':memory:')
    if args.continuous and filename == ':memory:':
        raise RuntimeError('Set SCANNER_DB to a persistent private path')
    if args.continuous and SAMPLE:
        raise RuntimeError('Continuous mode cannot use SCAN_SAMPLE')
    store = Store(filename)
    stop = asyncio.Event()
    loop = asyncio.get_running_loop()
    for sig in (signal.SIGTERM,signal.SIGINT):
        loop.add_signal_handler(sig,stop.set)
    try:
        async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=15)) as session:
            scanner = Scanner(session,store,args.continuous)
            if args.telegram_test or args.telegram_check or args.continuous:
                await scanner.check_telegram(send=args.telegram_test)
            if not (args.telegram_test or args.telegram_check):
                log.info('START version=%s continuous=%s persistent=%s telegram=%s',VERSION,args.continuous,filename!=':memory:',bool(scanner.chats))
                await scanner.run(stop)
    finally:
        store.close()


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--self-test',action='store_true')
    modes.add_argument('--telegram-test',action='store_true')
    modes.add_argument('--telegram-check',action='store_true')
    modes.add_argument('--continuous',action='store_true')
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        try:
            asyncio.run(main(args))
        except Exception as e:
            # Never print an exception traceback containing a Bot API URL/token.
            log.error('FATAL type=%s code=%s',type(e).__name__,getattr(e,'code','-'))
            raise SystemExit(1) from None
