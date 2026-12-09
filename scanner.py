import asyncio
import gzip
import json
import logging
import math
import os
import sys
import time
import uuid
from collections import Counter
from dataclasses import dataclass, field
from datetime import datetime, timezone, timedelta

import aiohttp

API = 'https://open-api.bingx.com'
WS = 'wss://open-api-swap.bingx.com/swap-market'
H = 3_600_000
TZ = timezone(timedelta(hours=3))
MIN_HISTORY = 100
HISTORY = 250
MIN_AGE_DAYS = 7
GROUP = 25
SAMPLE = os.getenv('SCAN_SAMPLE', '0') == '1'
FRESH_MS = 90_000
MIN_COVERAGE = 0.95
STRICT = os.getenv('STRICT_BOUNDARY', '0') == '1'
EXCLUDED = set('ICEBERG NAIWA BTR CLANKER ALM AWE SWARMS STRN'.split())
EXCLUDED = {s + '-USDT' for s in EXCLUDED}
logging.basicConfig(level=logging.INFO, format='%(asctime)s %(message)s')
log = logging.getLogger('Alhakimi100')


def now_ms():
    return time.time_ns() // 1_000_000


def hour():
    return now_ms() // H * H


def clock(ms):
    return datetime.fromtimestamp(ms / 1000, TZ).strftime('%H:%M:%S.%f')[:-3]


def positive(v):
    v = float(v)
    if not math.isfinite(v) or v <= 0:
        raise ValueError('invalid price')
    return v


def parse_klines(data):
    # Linear swap list uses T=start. Nested K uses t=start, T=end.
    if isinstance(data, list):
        items = [(k, 'T' if 'T' in k else 't') for k in data]
    elif isinstance(data, dict) and isinstance(data.get('K'), dict):
        items = [(data['K'], 't')]
    elif isinstance(data, dict):
        items = [(data, 't' if 't' in data else 'T')]
    else:
        raise ValueError('unknown kline envelope')
    rows = [(int(k[key]), positive(k['c'])) for k, key in items]
    if not rows or any(t % H or t <= 0 for t, _ in rows):
        raise ValueError('empty or unaligned kline timestamp')
    return sorted(rows)


def advance(g, l, old, new):
    d = new - old
    return (5*g + max(d, 0))/6, (5*l + max(-d, 0))/6


def seed(rows):
    p = [v for _, v in rows]
    d = [b-a for a, b in zip(p, p[1:])]
    g = sum(max(x, 0) for x in d[:6])/6
    l = sum(max(-x, 0) for x in d[:6])/6
    for a, b in zip(p[6:], p[7:]):
        g, l = advance(g, l, a, b)
    return g, l


def rsi(g, l):
    if l == 0:
        return 100.0 if g else 50.0
    return 100 - 100/(1 + g/l)


@dataclass
class State:
    rows: list = field(default_factory=list)
    g: float = 0.0
    l: float = 0.0
    live: tuple = (0, 0.0)
    trades: dict = field(default_factory=dict)
    ready: bool = False
    connected: bool = False
    quarantine: bool = False
    pending: bool = False
    sent: set = field(default_factory=set)
    source: str = 'REST'
    continuity: bool = False
    failures: int = 0
    last_kline: int = 0
    last_event: int = 0

    def load(self, rows):
        self.rows = rows[-HISTORY:]
        self.g, self.l = seed(self.rows)
        self.source = 'REST'
        self.ready = True

    def roll(self, t, p):
        self.g, self.l = advance(self.g, self.l, self.rows[-1][1], p)
        self.rows = (self.rows + [(t, p)])[-HISTORY:]
        self.source = 'WS-INFERRED'

    def value(self, p):
        return rsi(*advance(self.g, self.l, self.rows[-1][1], p))


class Scanner:
    def __init__(self, session):
        self.http = session
        self.states = {}
        self.vol = {}
        self.jobs = asyncio.PriorityQueue()
        self.alerts = asyncio.Queue()
        self.serial = 0
        self.rest_lock = asyncio.Lock()
        self.last_rest = 0.0
        self.token = os.getenv('TELEGRAM_BOT_TOKEN', '').strip()
        self.chats = list(dict.fromkeys(x.strip() for x in
            [os.getenv('TELEGRAM_CHAT_ID', ''), os.getenv('TELEGRAM_VIP_CHAT_ID', '')] if x.strip()))
        self.detected = 0
        self.delivered = 0
        self.stats = Counter()
        self.examples = set()
        self.started = time.monotonic()
        self.empty_since = None
        self.good_since = None

    async def rest(self, path, **params):
        async with self.rest_lock:
            await asyncio.sleep(max(0, 1.1 - (time.monotonic()-self.last_rest)))
            self.last_rest = time.monotonic()
            async with self.http.get(API+path, params=params) as response:
                if response.status == 429:
                    await asyncio.sleep(5)
                response.raise_for_status()
                body = await response.json()
            if str(body.get('code')) != '0':
                raise RuntimeError('BingX code '+str(body.get('code'))+' msg='+str(body.get('msg', ''))[:180])
            return body['data']

    def schedule(self, s, priority=0):
        st = self.states[s]
        if st.pending or st.quarantine:
            return
        st.pending = True
        self.serial += 1
        self.jobs.put_nowait((priority, self.serial, s))

    async def markets(self):
        trad = await self.rest('/openApi/swap/v1/quote/tradingSchedule')
        noncrypto = {x['symbol'] for x in trad}
        rows = await self.rest('/openApi/swap/v2/quote/contracts')
        for x in rows:
            s = x['symbol']
            launch = int(x.get('launchTime') or 0)
            if (s.endswith('-USDT') and s not in EXCLUDED and
                s not in noncrypto and str(x.get('status')) == '1' and
                0 < launch <= now_ms()-MIN_AGE_DAYS*24*H):
                self.states[s] = State()
        if not self.states:
            raise RuntimeError('No eligible markets')
        if SAMPLE:
            self.states = {s:self.states[s] for s in ('BTC-USDT','ETH-USDT','SOL-USDT','XRP-USDT','ADA-USDT') if s in self.states}
            if len(self.states) < 3:
                raise RuntimeError('Insufficient sample markets')
        log.info('MARKET eligible=%d strict=%s sample=%s', len(self.states), STRICT, SAMPLE)
        for s in self.states:
            self.schedule(s, 10)

    async def history_worker(self):
        while True:
            priority, _, s = await self.jobs.get()
            st = self.states[s]
            try:
                if st.quarantine:
                    st.pending = False
                    continue
                # Do not use a just-opened hour as a closed candle.
                h = hour()
                if now_ms()-h < 2500:
                    await asyncio.sleep((2500-(now_ms()-h))/1000)
                h = hour()
                old = dict(st.rows)
                gap = (h-st.rows[-1][0])//H if st.rows else HISTORY
                limit = HISTORY+1 if not st.rows or gap > 20 else max(4, gap+3)
                data = await self.rest('/openApi/swap/v3/quote/klines',
                                       symbol=s, interval='1h', limit=limit)
                fresh = {int(x['time']): positive(x['close']) for x in data
                         if int(x['time']) < h}
                if hour() != h:
                    st.pending = False
                    self.schedule(s, priority)
                    continue
                old.update(fresh)
                rows = sorted(old.items())[-HISTORY:]
                if (len(rows) < MIN_HISTORY or h-H not in fresh or
                    rows[-1][0] != h-H or any(t % H for t, _ in rows) or
                    any(b[0]-a[0] != H for a,b in zip(rows, rows[1:]))):
                    raise ValueError('missing or non-contiguous candles')
                if st.quarantine:
                    st.pending = False
                    continue
                old_source = st.source
                st.load(rows)
                if old and old_source != 'REST' and limit < HISTORY+1:
                    st.source = 'REST-TAIL'
                st.failures = 0
                log.info('READY %s candles=%d', s, len(rows))
                if st.connected and st.live[0] == h and now_ms()-st.last_kline <= FRESH_MS:
                    self.kline(s, *st.live)
            except Exception as e:
                st.ready = False
                st.failures += 1
                log.warning('HISTORY %s attempt=%d error=%s detail=%s', s, st.failures, type(e).__name__, str(e)[:220])
                if st.failures >= 3:
                    st.quarantine = True
                    log.warning('QUARANTINED %s', s)
                else:
                    st.pending = False
                    self.schedule(s, 20)
                    continue
            finally:
                self.jobs.task_done()
            st.pending = False

    def kline(self, s, t, p):
        st = self.states[s]
        if st.quarantine or t % H or t > hour():
            return
        if st.rows and t < hour():
            if t == st.rows[-1][0] and st.source == 'WS-INFERRED' and st.rows[-1][1] != p:
                st.ready = False
                st.continuity = False
                self.schedule(s)
                log.warning('LATE_CORRECTION %s', s)
            elif t == st.live[0] and t > st.rows[-1][0]:
                st.live = (t, p)
            return
        if t != hour():
            return
        previous = st.live
        if t < previous[0]:
            return
        st.live = (t, p)
        if not st.ready or not st.rows:
            return
        last = st.rows[-1][0]
        if last != t-H:
            tr_time, tr_price = st.trades.get(t-H, (0, 0.0))
            clean = (not STRICT and st.continuity and last == t-2*H and
                     previous[0] == t-H and t-H <= tr_time < t and
                     math.isclose(previous[1], tr_price, rel_tol=1e-12, abs_tol=0))
            if not clean:
                st.ready = False
                st.continuity = False
                self.schedule(s)
                return
            st.roll(t-H, previous[1])
            log.info('ROLLOVER %s source=%s', s, st.source)
        st.continuity = True
        if not st.connected:
            return
        v = st.value(p)
        direction = 'LONG' if v <= 5 else 'SHORT' if v >= 98 else None
        if not direction:
            return
        st.sent = {key for key in st.sent if key[0] >= t-H}
        key = (t, direction)
        if key in st.sent:
            return
        st.sent.add(key)
        self.detected += 1
        stamp = now_ms()
        self.alerts.put_nowait((s, direction, p, v, t, stamp, st.source, self.vol.get(s), time.monotonic_ns()))
        log.info('SIGNAL %s %s RSI=%.8f base=%s', s, direction, v, st.source)

    def observe(self, kind, detail):
        self.stats[kind] += 1
        if kind not in self.examples:
            self.examples.add(kind)
            log.info('WS_SAMPLE %s %s', kind, str(detail)[:350])

    def frame(self, x, active):
        topic = x.get('dataType', '')
        s = topic.split('@')[0]
        if s not in self.states or s not in active:
            self.observe('unknown', {'keys':list(x), 'topic':topic})
            return
        st = self.states[s]
        if st.quarantine:
            return
        data = x.get('data')
        if topic.endswith('@kline_1h'):
            rows = parse_klines(data)
            self.observe('kline_list' if isinstance(data,list) else 'kline_dict', {'topic':topic,'data':data})
            event = int(x.get('ts') or 0)
            if event and event < st.last_event:
                self.stats['out_of_order'] += 1
                return
            if event:
                st.last_event = event
            for t,p in rows:
                if t == hour():
                    if st.last_kline and now_ms()-st.last_kline > FRESH_MS:
                        st.continuity = False
                    st.last_kline = now_ms()
                self.kline(s,t,p)
        elif topic.endswith('@trade'):
            trades = data if isinstance(data,list) else [data]
            if not trades:
                return
            for tr in trades:
                tt = int(tr['T'])
                th = tt//H*H
                if (hour()-H <= th <= hour() and
                    tt >= st.trades.get(th, (0, 0))[0] and tt <= now_ms()+5000):
                    st.trades[th] = (tt, positive(tr['p']))
                    st.trades = {k:v for k,v in st.trades.items() if k >= hour()-H}
            self.observe('trade', {'topic':topic,'data':data})
        else:
            self.observe('unknown_topic', topic)

    async def socket(self, symbols):
        delay = 1
        while True:
            active = [s for s in symbols if not self.states[s].quarantine]
            if not active:
                return
            try:
                async with self.http.ws_connect(WS, heartbeat=25, max_msg_size=8*1024*1024) as ws:
                    ids = {}
                    active_set = set(active)
                    self.stats['connections'] += 1
                    log.info('WS_CONNECTED group=%s symbols=%d', active[0], len(active))
                    last_market = time.monotonic()
                    for s in active:
                        st = self.states[s]
                        st.connected = True
                        st.continuity = False
                        st.live = (0, 0.0)
                        st.last_kline = st.last_event = 0
                        st.trades.clear()
                        if st.rows and st.rows[-1][0] != hour()-H:
                            st.ready = False
                            self.schedule(s)
                    async def subscribe():
                        for s in active:
                            for topic in ('kline_1h', 'trade'):
                                i = uuid.uuid4().hex
                                ids[i] = (s, topic)
                                await ws.send_json({'id':i,'reqType':'sub','dataType':s+'@'+topic})
                                await asyncio.sleep(0.08)
                    sub = asyncio.create_task(subscribe())
                    try:
                        while True:
                            m = await asyncio.wait_for(ws.receive(), timeout=45)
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
                                raise RuntimeError('No valid market frames for 90s')
                            if raw.strip() == 'Ping':
                                self.stats['ping'] += 1
                                await ws.send_str('Pong')
                                continue
                            try:
                                x = json.loads(raw)
                                if not isinstance(x, dict):
                                    raise ValueError('non-object message')
                                if str(x.get('code', 0)) != '0':
                                    rejected = ids.get(x.get('id'))
                                    self.stats['rejected'] += 1
                                    log.warning('WS_REJECT group=%s subscription=%s code=%s msg=%s', active[0], rejected, x.get('code'), str(x.get('msg',''))[:160])
                                    # Do not silently quarantine a whole market on transient WS errors.
                                    raise RuntimeError('subscription rejected')
                                if x.get('id') in ids and not x.get('data'):
                                    self.stats['ack'] += 1
                                    continue
                                before = sum(self.stats[k] for k in ('kline_list','kline_dict','trade'))
                                self.frame(x, active_set)
                                if sum(self.stats[k] for k in ('kline_list','kline_dict','trade')) > before:
                                    last_market = time.monotonic()
                                    delay = 1
                            except (ValueError, KeyError, TypeError, AttributeError) as e:
                                self.stats['bad'] += 1
                                if self.stats['bad'] <= 10 or self.stats['bad'] % 100 == 0:
                                    log.warning('BAD_WS_FRAME %s detail=%s raw=%s', type(e).__name__, str(e)[:120], raw[:250])
                    finally:
                        sub.cancel()
                        await asyncio.gather(sub, return_exceptions=True)
            except Exception as e:
                self.stats['reconnect'] += 1
                log.warning('WS_RECONNECT group=%s error=%s detail=%s', active[0], type(e).__name__, str(e)[:180])
            finally:
                for s in active:
                    self.states[s].connected = False
                    self.states[s].continuity = False
            await asyncio.sleep(delay)
            delay = min(30, delay*2)

    async def ticker(self):
        while True:
            try:
                data = await self.rest('/openApi/swap/v2/quote/ticker')
                self.vol = {x['symbol']: float(x['quoteVolume']) for x in data
                            if x.get('quoteVolume') is not None}
            except Exception as e:
                log.warning('TICKER %s', type(e).__name__)
            await asyncio.sleep(60)

    async def tg(self, method, payload):
        url = 'https://api.telegram.org/bot'+self.token+'/'+method
        async with self.http.post(url, json=payload) as response:
            body = await response.json()
            if response.status == 429:
                await asyncio.sleep(float(body.get('parameters',{}).get('retry_after', 1)))
                return None
            if not body.get('ok'):
                raise RuntimeError('Telegram status '+str(response.status))
            return body['result']

    async def sender(self):
        while True:
            s, d, p, v, t, stamp, source, volume, detected_ns = await self.alerts.get()
            try:
                if not self.token or not self.chats:
                    log.info('DRY_RUN %s %s RSI=%.8f', s, d, v)
                    continue
                vol = 'N/A' if volume is None else f'{volume:,.2f} USDT'
                emoji = '🟢' if d == 'LONG' else '🔴'
                base = (f'BingX (VIP trading coins)\nCoin: {s}\nTimeframe: 1H\n'
                        f'Signal: {d} {emoji}\nPrice: {p:.15g} USDT\nRSI-6: {v:.8f}\n'
                        f'Signal detected: {clock(stamp)}\n24h Volume: {vol}\n'
                        f'Candle time: {clock(t)}\nCandle status: Live\nBase: {source}\nDeveloper: AlHakimi')
                for chat in self.chats:
                    try:
                        start = time.monotonic_ns()
                        result = await self.tg('sendMessage', {'chat_id':chat,'text':base})
                        if result is None:
                            result = await self.tg('sendMessage', {'chat_id':chat,'text':base})
                        if result is None:
                            raise RuntimeError('Telegram rate limit')
                        end = now_ms()
                        end_ns = time.monotonic_ns()
                        total_ms = (end_ns-detected_ns)//1_000_000
                        request_ms = (end_ns-start)//1_000_000
                        self.delivered += 1
                        text = base + (f'\nTelegram accepted: {clock(end)}\n'
                                       f'Delay: {total_ms} ms\nAlert Delay: {request_ms} ms')
                        log.info('SENT %s %s delay=%dms', s, d, total_ms)
                        edited = await self.tg('editMessageText', {'chat_id':chat,
                            'message_id':result['message_id'],'text':text})
                        if edited is None:
                            log.warning('TELEGRAM_EDIT_RATE_LIMIT %s', s)
                    except Exception as e:
                        log.warning('TELEGRAM_ERROR %s %s', s, type(e).__name__)
            finally:
                self.alerts.task_done()

    async def monitor(self):
        while True:
            h = hour()
            for s, st in self.states.items():
                if st.last_kline and now_ms()-st.last_kline > FRESH_MS:
                    st.continuity = False
                if st.ready and st.rows[-1][0] < h-2*H:
                    st.ready = False
                    self.schedule(s)
                elif st.ready and st.rows[-1][0] != h-H and now_ms()-h > 15000:
                    st.ready = False
                    self.schedule(s)
            eligible = sum(not st.quarantine for st in self.states.values())
            ready = sum(not st.quarantine and st.ready and st.connected and st.rows[-1][0] == h-H and st.live[0] == h
                        and now_ms()-st.last_kline <= FRESH_MS for st in self.states.values())
            log.info('PROGRESS ready=%d/%d quarantined=%d detected=%d delivered=%d queue=%d',
                ready, len(self.states), sum(st.quarantine for st in self.states.values()),
                self.detected, self.delivered, self.jobs.qsize())
            log.info('WS_STATS frames=%d ack=%d kline_list=%d kline_dict=%d trade=%d bad=%d unknown=%d reconnect=%d rejected=%d eligible=%d',
                *(self.stats[k] for k in ('frames','ack','kline_list','kline_dict','trade','bad','unknown','reconnect','rejected')), eligible)
            elapsed = time.monotonic()-self.started
            if elapsed > 90 and not (self.stats['kline_list'] or self.stats['kline_dict']):
                raise RuntimeError('FAIL_FAST no parsed kline within 90s')
            if not any(st.pending for st in self.states.values()):
                if ready == 0:
                    if self.empty_since is None: self.empty_since = time.monotonic()
                    elif time.monotonic()-self.empty_since >= 60:
                        raise RuntimeError('FAIL_FAST zero readiness after history')
                else:
                    self.empty_since = None
                coverage = ready/eligible if eligible else 0
                if coverage >= MIN_COVERAGE and self.stats['trade'] and (not SAMPLE or ready == len(self.states)):
                    if self.good_since is None: self.good_since = time.monotonic()
                    elif time.monotonic()-self.good_since >= 30:
                        log.info('LIVE_GATE PASS ready=%d eligible=%d', ready, eligible)
                        if SAMPLE:
                            return
                else:
                    self.good_since = None
            await asyncio.sleep(10)

    async def run(self):
        await self.markets()
        syms = list(self.states)
        tasks = [asyncio.create_task(c) for c in (self.history_worker(), self.sender(), self.ticker(), self.monitor())]
        tasks += [asyncio.create_task(self.socket(syms[i:i+GROUP])) for i in range(0, len(syms), GROUP)]
        try:
            await tasks[3]  # monitor is the gate; propagate its failure
        finally:
            for task in tasks: task.cancel()
            await asyncio.gather(*tasks, return_exceptions=True)


def self_test():
    up = [(i*H, float(i+1)) for i in range(250)]
    down = [(i*H, float(300-i)) for i in range(250)]
    flat = [(i*H, 5.0) for i in range(250)]
    assert rsi(*seed(up)) == 100
    assert rsi(*seed(down)) == 0
    assert rsi(*seed(flat)) == 50
    st = State()
    st.load(up)
    g, l = st.g, st.l
    st.value(249)
    assert (st.g, st.l) == (g, l)
    st.roll(250*H, 249)
    assert st.rows[-1] == (250*H, 249)
    assert 0 <= st.value(248) <= 100
    t0 = 300*H
    assert parse_klines([{'T':t0,'c':'123'}]) == [(t0,123.)]
    assert parse_klines({'K':{'t':t0,'T':t0+H-1,'c':'123'}}) == [(t0,123.)]
    assert parse_klines({'t':t0,'c':'123'}) == [(t0,123.)]
    for bad in ([], [{'T':t0+1,'c':'123'}], [{'T':t0,'c':'nan'}]):
        try: parse_klines(bad)
        except ValueError: pass
        else: raise AssertionError('invalid kline accepted')
    # Exercise the real scanner state machine without network access.
    global hour, now_ms
    original_hour, original_now = hour, now_ms
    try:
        t = 300*H
        hour = lambda: t
        now_ms = lambda: t+1000
        scan = Scanner(None)
        scan.states['TEST-USDT'] = st = State()
        st.load([(t-(250-i)*H, float(1000+i)) for i in range(250)])
        st.connected = True
        scan.frame({'dataType':'TEST-USDT@kline_1h','data':[{'T':t,'c':'1250'}]}, {'TEST-USDT'})
        assert st.last_kline == now_ms() and scan.stats['kline_list'] >= 1
        assert scan.alerts.qsize() == 1
        scan.kline('TEST-USDT', t, 1250)
        assert scan.alerts.qsize() == 1
        now_ms = lambda: t+H-500
        scan.frame({'dataType':'TEST-USDT@trade','data':[{'T':t+H-1000,'p':'1250'}]}, {'TEST-USDT'})
        assert st.trades[t] == (t+H-1000,1250)
        now_ms = lambda: t+1000
        t += H
        scan.kline('TEST-USDT', t, 1251)
        if STRICT:
            assert not st.ready and st.pending
        else:
            assert st.rows[-1][0] == t-H and st.ready
            assert scan.alerts.qsize() == 2
            scan.kline('TEST-USDT', t-H, 1249)
            assert not st.ready and st.pending
        scan.states['DOWN-USDT'] = st2 = State()
        st2.load([(t-(250-i)*H, float(1000-i)) for i in range(250)])
        st2.connected = True
        scan.kline('DOWN-USDT', t, 749)
        assert (t, 'LONG') in st2.sent
    finally:
        hour, now_ms = original_hour, original_now
    print('SELF_TEST PASS')


async def main():
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=15)) as session:
        await Scanner(session).run()


if __name__ == '__main__':
    if '--self-test' in sys.argv:
        self_test()
    else:
        asyncio.run(main())
