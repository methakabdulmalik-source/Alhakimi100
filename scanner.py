import asyncio
import gzip
import json
import logging
import math
import os
import sys
import time
import uuid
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
                raise RuntimeError('BingX code '+str(body.get('code')))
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
        log.info('MARKET eligible=%d strict=%s', len(self.states), STRICT)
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
            except Exception as e:
                st.ready = False
                st.failures += 1
                log.warning('HISTORY %s attempt=%d error=%s', s, st.failures, type(e).__name__)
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
            if t == st.rows[-1][0] and st.rows[-1][1] != p:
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

    async def socket(self, symbols):
        delay = 1
        while True:
            active = [s for s in symbols if not self.states[s].quarantine]
            if not active:
                return
            try:
                async with self.http.ws_connect(WS, heartbeat=25, max_msg_size=8*1024*1024) as ws:
                    ids = {}
                    for s in active:
                        st = self.states[s]
                        st.connected = True
                        st.continuity = False
                        st.live = (0, 0.0)
                        st.trades.clear()
                        if st.rows and st.rows[-1][0] != hour()-H:
                            st.ready = False
                            self.schedule(s)
                    async def subscribe():
                        for s in active:
                            for topic in ('kline_1h', 'trade'):
                                i = uuid.uuid4().hex
                                ids[i] = s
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
                            if raw.strip() == 'Ping':
                                await ws.send_str('Pong')
                                continue
                            try:
                                x = json.loads(raw)
                                if str(x.get('code', 0)) != '0':
                                    rejected = ids.get(x.get('id'))
                                    if rejected:
                                        self.states[rejected].quarantine = True
                                        self.states[rejected].ready = False
                                        log.warning('QUARANTINED %s subscription rejected', rejected)
                                        continue
                                    raise RuntimeError('subscription or stream rejected')
                                topic = x.get('dataType', '')
                                s = topic.split('@')[0]
                                if s not in self.states or s not in active:
                                    continue
                                st = self.states[s]
                                if st.quarantine:
                                    continue
                                data = x.get('data')
                                if topic.endswith('@kline_1h') and isinstance(data, dict):
                                    k = data.get('K')
                                    if k:
                                        self.kline(s, int(k['t']), positive(k['c']))
                                elif topic.endswith('@trade') and isinstance(data, list):
                                    for tr in data:
                                        tt = int(tr['T'])
                                        th = tt//H*H
                                        if (hour()-H <= th <= hour() and
                                            tt >= st.trades.get(th, (0, 0))[0] and
                                            tt <= now_ms()+5000):
                                            st.trades[th] = (tt, positive(tr['p']))
                                            st.trades = {k:v for k,v in st.trades.items() if k >= hour()-H}
                                delay = 1
                            except (ValueError, KeyError, TypeError) as e:
                                log.warning('BAD_WS_FRAME %s', type(e).__name__)
                                raise
                    finally:
                        sub.cancel()
                        await asyncio.gather(sub, return_exceptions=True)
            except Exception as e:
                log.warning('WS_RECONNECT group=%s error=%s', active[0], type(e).__name__)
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
                if st.ready and st.rows[-1][0] < h-2*H:
                    st.ready = False
                    self.schedule(s)
                elif st.ready and st.rows[-1][0] != h-H and now_ms()-h > 15000:
                    st.ready = False
                    self.schedule(s)
            ready = sum(st.ready and st.connected and st.rows[-1][0] == h-H and st.live[0] == h
                        for st in self.states.values())
            log.info('PROGRESS ready=%d/%d quarantined=%d detected=%d delivered=%d queue=%d',
                ready, len(self.states), sum(st.quarantine for st in self.states.values()),
                self.detected, self.delivered, self.jobs.qsize())
            await asyncio.sleep(10)

    async def run(self):
        await self.markets()
        syms = list(self.states)
        tasks = [self.history_worker(), self.sender(), self.ticker(), self.monitor()]
        tasks += [self.socket(syms[i:i+GROUP]) for i in range(0, len(syms), GROUP)]
        await asyncio.gather(*tasks)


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
        scan.kline('TEST-USDT', t, 1250)
        assert scan.alerts.qsize() == 1
        scan.kline('TEST-USDT', t, 1250)
        assert scan.alerts.qsize() == 1
        st.trades[t] = (t+H-1000, 1250)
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
