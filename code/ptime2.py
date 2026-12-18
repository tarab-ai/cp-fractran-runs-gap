"""Turing machine -> game, two back ends, from one intermediate form.

Intermediate form: control states; each state has at most one loop
(src^p -> dst^q, repeated while possible) and an ordered list of exits
(consume some registers, go to a target state, produce some registers).

  kept    : fractions that keep a prime (not in lowest terms).  loop = S*src^p -> S*dst^q.
            Efficient under FRACTRAN's own order (count runs) and under the
            exhaustive clock; the two traces are identical.
  lowest  : fractions in lowest terms.  A loop is driven by two markers M, M':
               M  * src^p -> M'^2 * dst^q
               M' * src^p -> M ^2 * dst^q
            so under the exhaustive clock the number of markers doubles each step
            and the loop ends after about log2(count) steps.  Order of the list:
            all loops, all exits, all marker deletions, all pending-entry rules.
"""
import random
import sys

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from ptime import (Program, run_exhaust, run_faithful, tm_function, INCREMENT,  # noqa: E402
                   times3, random_tm)


class IR:
    def __init__(self):
        self.states = []
        self.regs = {}

    def reg(self, name):
        if name not in self.regs:
            self.regs[name] = len(self.regs)
        return name

    def new(self):
        self.states.append({'loop': None, 'exits': []})
        return len(self.states) - 1

    def loop(self, s, src, p, dst, q):
        self.states[s]['loop'] = (src, p, dst, q)

    def exit(self, s, req, target, prod=None):
        self.states[s]['exits'].append((dict(req), target, dict(prod or {})))


def tm_ir(delta, nsym, q0):
    ir = IR()
    A, L, R, Z = (ir.reg(x) for x in 'ALRZ')
    g = nsym

    def muladd(entry, X, base, c, cont):
        s2 = ir.new()
        ir.loop(entry, X, 1, Z, base)
        ir.exit(entry, {}, s2, {Z: c} if c else {})
        ir.loop(s2, Z, 1, X, 1)
        ir.exit(s2, {}, cont)

    def divmod_(entry, X, base, conts):
        ir.loop(entry, X, base, Z, 1)
        ts = [ir.new() for _ in range(base)]
        for r in range(base - 1, 0, -1):
            ir.exit(entry, {X: r}, ts[r])
        ir.exit(entry, {}, ts[0])
        for r in range(base):
            ir.loop(ts[r], Z, 1, X, 1)
            ir.exit(ts[r], {}, conts[r])

    states = sorted({q for q, _ in delta} | {t[2] for t in delta.values()} | {q0}, key=str)
    ctl = {(q, s): ir.new() for q in states for s in range(g)}
    start = ir.new()
    for (q, s), me in ctl.items():
        if (q, s) in delta:
            w, mv, q2 = delta[(q, s)]
            mid = ir.new()
            push, pop = (L, R) if mv == 'R' else (R, L)
            muladd(me, push, g, w, mid)
            divmod_(mid, pop, g, [ctl[(q2, s2)] for s2 in range(g)])
        else:
            out = ir.new()
            muladd(me, R, g, s, out)
            outs = [ir.new() for _ in range(g)]
            divmod_(out, R, g, outs)
            c1, c2 = ir.new(), ir.new()
            ir.exit(outs[0], {}, c1)
            ir.loop(c1, L, 1, None, 0)
            ir.exit(c1, {}, c2)
            ir.loop(c2, R, 1, None, 0)
            ir.exit(c2, {}, None)                  # stop
            for s2 in range(1, g):
                muladd(outs[s2], A, 2, (s2 - 1) % 2, out)
    i1, fin = ir.new(), ir.new()
    ir.exit(start, {A: 1}, i1, {A: 1})             # A > 0 ?
    ir.exit(start, {}, fin)
    b = [ir.new(), ir.new()]
    divmod_(i1, A, 2, b)
    for r in range(2):
        muladd(b[r], R, g, r + 1, start)
    divmod_(fin, R, g, [ctl[(q0, s)] for s in range(g)])
    ir.start = start
    return ir


def backend_kept(ir):
    P = Program()
    reg = {name: P.prime(name) for name in ir.regs}
    S = [P.prime('s%d' % i) for i in range(len(ir.states))]
    for i, st in enumerate(ir.states):
        if st['loop']:
            src, p, dst, q = st['loop']
            num = {S[i]: 1}
            if dst is not None and q:
                num[reg[dst]] = q
            P.rule({S[i]: 1, reg[src]: p}, num)
        for req, target, prod in st['exits']:
            den = {S[i]: 1}
            num = {}
            for r, e in req.items():
                den[reg[r]] = e
            for r, e in prod.items():
                num[reg[r]] = num.get(reg[r], 0) + e
            if target is not None:
                num[S[target]] = 1
            P.rule(den, num)
    P.reg = reg
    P.start_vec = lambda x: [x if j == reg['A'] else (1 if j == S[ir.start] else 0)
                             for j in range(P.nprimes)]
    return P


def backend_lowest(ir):
    P = Program()
    reg = {name: P.prime(name) for name in ir.regs}
    n = len(ir.states)
    Q = [P.prime('Q%d' % i) for i in range(n)]
    M = [None] * n
    M2 = [None] * n
    loops, exits, dels, pends = [], [], [], []

    def entry_products(t):
        num = {Q[t]: 1}
        if ir.states[t]['loop']:
            num[M[t]] = 1
        return num

    for i, st in enumerate(ir.states):
        if st['loop']:
            M[i] = P.prime('M%d' % i)
            M2[i] = P.prime("M'%d" % i)
    for i, st in enumerate(ir.states):
        if st['loop']:
            src, p, dst, q = st['loop']
            for a, b in ((M[i], M2[i]), (M2[i], M[i])):
                num = {b: 2}
                if dst is not None and q:
                    num[reg[dst]] = q
                loops.append(({a: 1, reg[src]: p}, num))
            dels.append(({M[i]: 1}, {}))
            dels.append(({M2[i]: 1}, {}))
        for req, target, prod in st['exits']:
            den = {Q[i]: 1}
            for r, e in req.items():
                den[reg[r]] = e
            if target is None:
                exits.append((den, {reg[r]: e for r, e in prod.items()}))
                continue
            pend = P.prime('P')
            exits.append((den, {pend: 1}))
            num = entry_products(target)
            for r, e in prod.items():
                num[reg[r]] = e
            pends.append(({pend: 1}, num))
    start = P.prime('START')
    pends.append(({start: 1}, entry_products(ir.start)))
    for den, num in loops + exits + dels + pends:
        assert not (set(den) & set(num)), "not in lowest terms"
        P.rule(den, num)
    P.reg = reg
    P.start_vec = lambda x: [x if j == reg['A'] else (1 if j == start else 0)
                             for j in range(P.nprimes)]
    P.counts = (len(loops), len(exits), len(dels), len(pends))
    return P


def check(name, delta, q0, nsym, xs, expect=None, slow_check=()):
    ir = tm_ir(delta, nsym, q0)
    PK = backend_kept(ir)
    PL = backend_lowest(ir)
    worstK = worstL = 0.0
    for x in xs:
        want, T = tm_function(delta, q0, x, 10 ** 7)
        if expect is not None:
            assert want == expect(x)
        n = max(x.bit_length(), 1)
        m = max(tm_function.outlen, 1)
        v0 = PK.start_vec(x)
        v1, tr1, d1 = run_faithful(PK, v0, 10 ** 8)
        v2, tr2, d2 = run_exhaust(PK, v0, 10 ** 8)
        assert d1 and d2 and tr1 == tr2 and v1 == v2
        assert v1[PK.reg['A']] == want and sum(v1) == want
        assert len(tr1) <= 8 * T + 9 * n + 8 * m + 20
        worstK = max(worstK, len(tr1) / (T + n + m))
        v3, tr3, d3 = run_exhaust(PL, PL.start_vec(x), 10 ** 8)
        assert d3
        assert v3[PL.reg['A']] == want and sum(v3) == want, (x, want, v3[PL.reg['A']], sum(v3))
        bits = (n + T) * max(nsym - 1, 1).bit_length() + 4
        worstL = max(worstL, len(tr3) / ((T + n + m) * bits))
    for x in slow_check:
        # the lowest-terms list is also an ordinary FRACTRAN program for the same function
        want, T = tm_function(delta, q0, x, 10 ** 7)
        v4, tr4, d4 = run_faithful(PL, PL.start_vec(x), 10 ** 7)
        assert d4 and v4[PL.reg['A']] == want and sum(v4) == want
    print("%-8s kept primes: %d fractions, %d primes, runs/(T+n+m) <= %.2f (FRACTRAN order = exhaustive)"
          % (name, len(PK.rules), PK.nprimes, worstK))
    print("%-8s lowest terms: %d fractions, %d primes, exhaustive steps/((T+n+m)*tape bits) <= %.2f; "
          "%d inputs up to %d bits, all results 2^f(x) exactly%s"
          % ('', len(PL.rules), PL.nprimes, worstL, len(xs), max(x.bit_length() for x in xs),
             "; same list in FRACTRAN's own order also correct on %d small inputs" % len(slow_check)
             if slow_check else ""))


def check_random(seed, count):
    rng = random.Random(seed)
    done = tried = 0
    worstL = 0.0
    while done < count:
        tried += 1
        ns, g = rng.randrange(2, 6), rng.randrange(2, 5)
        delta = random_tm(rng, ns, g)
        x = rng.randrange(0, 1 << rng.randrange(1, 40))
        want, T = tm_function(delta, 0, x, 2000)
        if want is None or T < 3:
            continue
        m = max(tm_function.outlen, 1)
        n = max(x.bit_length(), 1)
        ir = tm_ir(delta, g, 0)
        PK, PL = backend_kept(ir), backend_lowest(ir)
        v1, tr1, d1 = run_faithful(PK, PK.start_vec(x), 10 ** 7)
        v2, tr2, d2 = run_exhaust(PK, PK.start_vec(x), 10 ** 7)
        assert d1 and d2 and tr1 == tr2 and v1 == v2 and sum(v1) == want == v1[PK.reg['A']]
        assert len(tr1) <= 8 * T + 9 * n + 8 * m + 20
        v3, tr3, d3 = run_exhaust(PL, PL.start_vec(x), 10 ** 7)
        assert d3 and sum(v3) == want == v3[PL.reg['A']]
        bits = (n + T) * max(g - 1, 1).bit_length() + 4
        worstL = max(worstL, len(tr3) / ((T + n + m) * bits))
        done += 1
    print("random machines: %d halting cases (of %d tried): both back ends agree with direct "
          "simulation; lowest-terms exhaustive steps/((T+n+m)*tape bits) <= %.2f"
          % (done, tried, worstL))


if __name__ == '__main__':
    rng = random.Random(1)
    xs = list(range(0, 40)) + [rng.randrange(1 << b) for b in (64, 200, 600)] + [(1 << 300) - 1]
    check('x+1', INCREMENT, 'a', 3, xs, lambda x: x + 1, slow_check=range(0, 12))
    check('3x', times3(), 'a', 3, xs, lambda x: 3 * x, slow_check=range(0, 12))
    check_random(7, int(sys.argv[1]) if len(sys.argv) > 1 else 600)
