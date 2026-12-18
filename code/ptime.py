"""Catalytic FRACTRAN with run counting: check that a Turing machine compiles to
a game using O(1) runs per machine step.

A rule is (den, num), two dicts prime-index -> exponent, NOT reduced: a prime may
be in both (a kept prime, "catalyst").  A rule applies when den divides n.
State v = list of exponents (Python ints, i.e. binary).

Two clocks:
  faithful : ordinary FRACTRAN order (first applicable rule, re-check after every
             multiplication); cost = number of runs (maximal blocks of the same
             fraction).  Computed with fast-forward: after THETA steps of a rule
             no earlier rule can cut in any more (Lemma 1), so jump to exhaustion.
  exhaust  : pick first applicable rule, apply it until it stops applying,
             without looking at earlier rules.  cost = number of such steps.
"""
import random
import sys


class Program:
    def __init__(self):
        self.rules = []          # (den, num)
        self.nprimes = 0
        self.names = []

    def prime(self, name):
        self.names.append(name)
        self.nprimes += 1
        return self.nprimes - 1

    def rule(self, den, num):
        self.rules.append((dict(den), dict(num)))

    def theta(self):
        return max([e for d, _ in self.rules for e in d.values()] + [1])


def first(rules, v):
    for i, (den, _) in enumerate(rules):
        ok = True
        for p, e in den.items():
            if v[p] < e:
                ok = False
                break
        if ok:
            return i
    return -1


def net_of(rule):
    den, num = rule
    net = {}
    for p, e in num.items():
        net[p] = net.get(p, 0) + e
    for p, e in den.items():
        net[p] = net.get(p, 0) - e
    return net


def exhaust_count(rule, v):
    """how many times the rule can be applied in a row from v (it applies now)"""
    den, _ = rule
    net = net_of(rule)
    k = None
    for p, c in net.items():
        if c < 0:
            t = (v[p] - den.get(p, 0)) // (-c) + 1
            k = t if k is None else min(k, t)
    return k            # None = forever


def apply(rule, v, k):
    for p, c in net_of(rule).items():
        v[p] += c * k


def run_exhaust(prog, v, maxsteps):
    """returns list of (rule, k); stops at halt"""
    v = list(v)
    trace = []
    while len(trace) < maxsteps:
        i = first(prog.rules, v)
        if i < 0:
            return v, trace, True
        k = exhaust_count(prog.rules[i], v)
        if k is None:
            raise RuntimeError("rule %d applies forever" % i)
        apply(prog.rules[i], v, k)
        trace.append((i, k))
    return v, trace, False


def run_faithful(prog, v, maxruns):
    """ordinary FRACTRAN, fast-forwarded; returns list of runs (rule, length)"""
    v = list(v)
    th = prog.theta()
    trace = []
    i = first(prog.rules, v)
    while len(trace) < maxruns:
        if i < 0:
            return v, trace, True
        length = 0
        nxt = i
        while length < th and nxt == i:
            apply(prog.rules[i], v, 1)
            length += 1
            nxt = first(prog.rules, v)
        if nxt == i:
            k = exhaust_count(prog.rules[i], v)
            if k is None:
                raise RuntimeError("rule %d applies forever" % i)
            apply(prog.rules[i], v, k)
            length += k
            nxt = first(prog.rules, v)
            assert nxt == -1 or nxt > i, "long run followed by an earlier rule"
        trace.append((i, length))
        i = nxt
    return v, trace, False


# ---------------------------------------------------------------- compiler

def compile_tm(delta, nsym, q0, convert=True):
    """delta: (state, symbol) -> (write, move, newstate), move in 'L','R'.
    symbols 0..nsym-1, 0 blank.  Missing transition = halt.
    convert=True : start at START * 2^x, x read in binary, written on the tape as
                   symbols bit+1, most significant under the head; at halt the
                   symbols from the head rightwards up to the first blank are
                   read as bits (s-1) mod 2 and the game stops at exactly 2^f(x).
    convert=False: start with tape given in registers; stops in a halt state
                   leaving the tape in L (left stack), R (right stack)."""
    P = Program()
    A = P.prime('A')
    L = P.prime('L')
    R = P.prime('R')
    Z = P.prime('Z')
    g = nsym

    def muladd(entry, X, base, c, cont):
        s2 = P.prime('m')
        P.rule({entry: 1, X: 1}, {entry: 1, Z: base})
        num = {s2: 1}
        if c:
            num[Z] = c
        P.rule({entry: 1}, num)
        P.rule({s2: 1, Z: 1}, {s2: 1, X: 1})
        P.rule({s2: 1}, {cont: 1})

    def divmod_(entry, X, base, conts):
        P.rule({entry: 1, X: base}, {entry: 1, Z: 1})
        ts = [P.prime('d') for _ in range(base)]
        for r in range(base - 1, 0, -1):
            P.rule({entry: 1, X: r}, {ts[r]: 1})
        P.rule({entry: 1}, {ts[0]: 1})
        for r in range(base):
            P.rule({ts[r]: 1, Z: 1}, {ts[r]: 1, X: 1})
            P.rule({ts[r]: 1}, {conts[r]: 1})

    states = sorted({q for q, _ in delta} | {t[2] for t in delta.values()} | {q0})
    ctl = {(q, s): P.prime('q%s_%d' % (q, s)) for q in states for s in range(g)}
    halt = P.prime('HALT')
    start = P.prime('START')

    for (q, s), me in ctl.items():
        if (q, s) in delta:
            w, mv, q2 = delta[(q, s)]
            mid = P.prime('t')
            push, pop = (L, R) if mv == 'R' else (R, L)
            muladd(me, push, g, w, mid)
            divmod_(mid, pop, g, [ctl[(q2, s2)] for s2 in range(g)])
        else:
            if convert:
                out = P.prime('o')
                muladd(me, R, g, s, out)          # put the scanned symbol back
                outs = [P.prime('o') for _ in range(g)]
                divmod_(out, R, g, outs)
                # blank: clean up and stop
                c1 = P.prime('c')
                P.rule({outs[0]: 1}, {c1: 1})
                P.rule({c1: 1, L: 1}, {c1: 1})
                c2 = P.prime('c')
                P.rule({c1: 1}, {c2: 1})
                P.rule({c2: 1, R: 1}, {c2: 1})
                P.rule({c2: 1}, {})
                for s2 in range(1, g):
                    muladd(outs[s2], A, 2, (s2 - 1) % 2, out)
            else:
                P.rule({me: 1}, {halt: 1})

    if convert:
        # input: pop bits of A (least significant first), push bit+1 on R
        i1 = P.prime('i')
        P.rule({start: 1, A: 1}, {i1: 1, A: 1})    # A > 0 ?
        fin = P.prime('i')
        P.rule({start: 1}, {fin: 1})
        b = [P.prime('i') for _ in range(2)]
        divmod_(i1, A, 2, b)
        for r in range(2):
            muladd(b[r], R, g, r + 1, start)
        divmod_(fin, R, g, [ctl[(q0, s)] for s in range(g)])
    P.A, P.L, P.R, P.Z, P.start, P.halt, P.ctl = A, L, R, Z, start, halt, ctl
    return P


def tm_direct(delta, tape, pos, q, maxsteps):
    tape = dict(tape)
    steps = 0
    while steps < maxsteps:
        s = tape.get(pos, 0)
        if (q, s) not in delta:
            return tape, pos, q, steps, True
        w, mv, q = delta[(q, s)]
        tape[pos] = w
        pos += 1 if mv == 'R' else -1
        steps += 1
    return tape, pos, q, steps, False


def tm_function(delta, q0, x, maxsteps):
    bits = bin(x)[2:] if x else ''
    tape = {i: int(c) + 1 for i, c in enumerate(bits)}
    tape, pos, q, steps, done = tm_direct(delta, tape, 0, q0, maxsteps)
    if not done:
        return None, steps
    out = 0
    outlen = 0
    while tape.get(pos, 0):
        out = 2 * out + (tape[pos] - 1) % 2
        pos += 1
        outlen += 1
    tm_function.outlen = outlen      # length of the output string (may have leading zeros)
    return out, steps


INCREMENT = {
    ('a', 1): (1, 'R', 'a'), ('a', 2): (2, 'R', 'a'), ('a', 0): (0, 'L', 'b'),
    ('b', 2): (1, 'L', 'b'), ('b', 1): (2, 'L', 'c'), ('b', 0): (2, 'L', 'd'),
    ('c', 1): (1, 'L', 'c'), ('c', 2): (2, 'L', 'c'), ('c', 0): (0, 'R', 'h'),
    ('d', 0): (0, 'R', 'h'),
}


def times3():
    d = {('a', 1): (1, 'R', 'a'), ('a', 2): (2, 'R', 'a'), ('a', 0): (0, 'L', 'c0')}
    for c in range(3):
        for bit in range(2):
            t = 3 * bit + c
            d[('c%d' % c, bit + 1)] = (t % 2 + 1, 'L', 'c%d' % (t // 2))
    d[('c0', 0)] = (0, 'R', 'h')
    d[('c1', 0)] = (2, 'L', 'c0')
    d[('c2', 0)] = (1, 'L', 'c1')
    return d


def random_tm(rng, nstates, nsym):
    d = {}
    for q in range(nstates):
        for s in range(nsym):
            if rng.random() < 0.12:
                continue
            d[(q, s)] = (rng.randrange(nsym), rng.choice('LR'), rng.randrange(nstates))
    return d


def check_function(name, delta, q0, nsym, xs, expect=None):
    P = compile_tm(delta, nsym, q0)
    worst = 0.0
    for x in xs:
        want, T = tm_function(delta, q0, x, 10 ** 7)
        v0 = [0] * P.nprimes
        v0[P.A] = x
        v0[P.start] = 1
        v1, tr1, d1 = run_faithful(P, v0, 10 ** 7)
        v2, tr2, d2 = run_exhaust(P, v0, 10 ** 7)
        assert d1 and d2
        assert tr1 == tr2, "the two clocks differ"
        assert v1 == v2
        assert v1[P.A] == want and sum(v1) == want, (x, want, v1[P.A])
        if expect is not None:
            assert want == expect(x)
        n = max(x.bit_length(), 1)
        m = max(tm_function.outlen, 1)
        bound = 8 * T + 9 * n + 8 * m + 20
        assert len(tr1) <= bound, (len(tr1), bound)
        worst = max(worst, len(tr1) / (T + n + m))
    print("%-10s %3d fractions on %3d primes; %d inputs up to %d bits; "
          "runs/(T+n+m) at most %.2f; both clocks identical; result = 2^f(x) exactly"
          % (name, len(P.rules), P.nprimes, len(xs), max(x.bit_length() for x in xs), worst))


def check_random(seed, count):
    rng = random.Random(seed)
    done = 0
    tried = 0
    maxratio = 0.0
    while done < count:
        tried += 1
        ns, g = rng.randrange(2, 6), rng.randrange(2, 5)
        delta = random_tm(rng, ns, g)
        x = rng.randrange(0, 1 << rng.randrange(1, 40))
        want, T = tm_function(delta, 0, x, 3000)
        if want is None or T < 3:
            continue
        m = max(tm_function.outlen, 1)
        P = compile_tm(delta, g, 0)
        v0 = [0] * P.nprimes
        v0[P.A] = x
        v0[P.start] = 1
        v1, tr1, d1 = run_faithful(P, v0, 10 ** 6)
        v2, tr2, d2 = run_exhaust(P, v0, 10 ** 6)
        assert d1 and d2 and tr1 == tr2 and v1 == v2
        assert v1[P.A] == want and sum(v1) == want
        n = max(x.bit_length(), 1)
        assert len(tr1) <= 8 * T + 9 * n + 8 * m + 20
        maxratio = max(maxratio, len(tr1) / (T + n + m))
        done += 1
    print("random machines: %d halting cases (of %d tried), 2-5 states, 2-4 symbols: "
          "all agree with direct simulation; runs/(T+n+m) at most %.2f" % (done, tried, maxratio))


if __name__ == '__main__':
    rng = random.Random(1)
    xs = list(range(0, 70)) + [rng.randrange(1 << b) for b in (64, 200, 1000, 3000)] \
        + [(1 << 500) - 1]
    check_function('x+1', INCREMENT, 'a', 3, xs, lambda x: x + 1)
    check_function('3x', times3(), 'a', 3, xs, lambda x: 3 * x)
    check_random(7, int(sys.argv[1]) if len(sys.argv) > 1 else 2000)
