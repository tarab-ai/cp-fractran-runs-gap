"""Lowest-terms FRACTRAN (Conway's own): tests of the statements in note 342.

A  stepwise, on random programs:
   L1  a run that is followed by an EARLIER fraction has length <= THETA
   EP  episode inequality: while fraction i stays applicable (an episode),
       (#uses of i) <= v_p(start) + C * (#uses of earlier fractions), p any prime
       of its denominator; for an episode not starting at time 0 some p has
       v_p(start) <= THETA + C - 1
   GL  steps N <= (1+C)^(m-1) * (K*R + m*x),  K = THETA + C - 1
       (not counting a final endless run of an integer fraction)
B  fast-forwarded from huge exponents: at most 2^(i-1) runs of fraction i are
   longer than lambda_i (lambda_1 = K+1, lambda_i = K + C*R*lambda_(i-1)).
C  gap and rigidity: on input 2^x * (fixed cofactor), for x, x+P, x+2P, x+3P
   (P = 6^30, x ~ 10^60) either none halts within the cap or all halt with the
   same sequence of fractions and exponents affine in x; all residue classes of
   one program that halt give the same slopes.
D  steps per run in the growing games of note 341.
"""
import random
import sys

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from ptime import Program, first, apply, run_faithful  # noqa: E402


def random_program(rng, d, m, emax=3, pint=0.08):
    P = Program()
    for j in range(d):
        P.prime('p%d' % j)
    while len(P.rules) < m:
        primes = list(range(d))
        rng.shuffle(primes)
        nden = 0 if rng.random() < pint else rng.randrange(1, min(d, 3) + 0)
        nnum = rng.randrange(0, min(d - nden, 3) + 1)
        den = {p: rng.randrange(1, emax + 1) for p in primes[:nden]}
        num = {p: rng.randrange(1, emax + 1) for p in primes[nden:nden + nnum]}
        if not den and not num:
            continue
        P.rule(den, num)
    return P


def consts(P):
    theta = max([e for d, _ in P.rules for e in d.values()] + [1])
    C = max([e for _, n in P.rules for e in n.values()] + [1])
    return theta, C


def test_A(P, v0, maxsteps):
    rules = P.rules
    m = len(rules)
    theta, C = consts(P)
    K = theta + C - 1
    v = list(v0)
    x = max(v0)
    # episode bookkeeping per rule
    inep = [False] * m
    start = [None] * m        # exponents of denominator primes at episode start
    initial = [False] * m
    ni = [0] * m
    nlt = [0] * m
    runs = 0
    steps = 0
    cur, curlen = -1, 0
    while steps < maxsteps:
        for i, (den, _) in enumerate(rules):
            if not den:
                continue
            app = all(v[p] >= e for p, e in den.items())
            if app and not inep[i]:
                inep[i] = True
                start[i] = {p: v[p] for p in den}
                initial[i] = (steps == 0)
                ni[i] = nlt[i] = 0
                if steps > 0:
                    assert min(start[i].values()) <= K, "EP start"
            elif not app:
                inep[i] = False
        j = first(rules, v)
        if j < 0:
            break
        if j != cur:
            if cur >= 0:
                if j < cur:
                    assert curlen <= theta, "L1"
                if not rules[cur][0]:
                    assert curlen <= theta, "integer run"
            runs += 1
            cur, curlen = j, 0
        curlen += 1
        apply(rules[j], v, 1)
        steps += 1
        for i in range(m):
            if inep[i]:
                assert j <= i, "later rule used inside an episode"
                if j == i:
                    ni[i] += 1
                else:
                    nlt[i] += 1
                for p, e0 in start[i].items():
                    assert ni[i] <= e0 + C * nlt[i], "EP"
    if cur >= 0 and not rules[cur][0] and curlen > theta:
        steps -= curlen          # an integer fraction that is never cut in on: runs forever
    assert steps <= (1 + C) ** (m - 1) * (K * runs + m * x), "GL"
    return steps, runs, x


def lambdas(P, R):
    theta, C = consts(P)
    K = theta + C - 1
    lam = [K + 1]
    for _ in range(1, len(P.rules)):
        lam.append(K + C * R * lam[-1])
    return lam


def test_B(P, v0, maxruns):
    v, trace, done = run_faithful(P, v0, maxruns)
    R = len(trace)
    lam = lambdas(P, R)
    g = [0] * len(P.rules)
    for i, k in trace:
        if k >= lam[i]:
            g[i] += 1
    for i, c in enumerate(g):
        assert c <= 2 ** i, ("giants", i, c)
    return sum(g), R


def test_C(P, cof, rng, cap=1500, classes=12):
    """returns (#fast classes, #slow classes, set of slope vectors)"""
    PER = 6 ** 30
    X0 = 10 ** 60 + rng.randrange(10 ** 50)
    slopes = set()
    fast = slow = 0
    shapes = set()
    for j in range(classes):
        res = []
        for k in range(4):
            v0 = list(cof)
            v0[0] = X0 + j + k * PER
            try:
                v, trace, done = run_faithful(P, v0, cap)
            except RuntimeError:        # an integer fraction runs forever
                v, trace, done = None, None, False
            res.append((v, trace, done))
        dones = [r[2] for r in res]
        if not any(dones):
            slow += 1
            continue
        assert all(dones), "some of x, x+P, x+2P, x+3P halt quickly and some do not"
        seqs = [tuple(i for i, _ in r[1]) for r in res]
        assert len(set(seqs)) == 1, "different fraction sequences within a class"
        fin = [r[0] for r in res]
        sl = []
        for p in range(P.nprimes):
            d1 = fin[1][p] - fin[0][p]
            assert fin[2][p] - fin[1][p] == d1 and fin[3][p] - fin[2][p] == d1, "not affine"
            from fractions import Fraction
            sl.append(Fraction(d1, PER))
        slopes.add(tuple(sl))
        shapes.add((seqs[0], tuple(f - s * (X0 + j) for f, s in zip(fin[0], sl))))
        fast += 1
    assert len(slopes) <= 1, "two residue classes with different slopes"
    return fast, slow, slopes, len(shapes)


def main():
    nprog = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
    rng = random.Random(11)
    # ---- A
    tot = 0
    worst = 0.0
    for t in range(nprog):
        d = rng.randrange(2, 6)
        m = rng.randrange(2, 9)
        P = random_program(rng, d, m)
        for _ in range(3):
            mode = rng.randrange(3)
            if mode == 0:
                v0 = [rng.randrange(0, 40) for _ in range(d)]
            elif mode == 1:
                v0 = [rng.randrange(0, 4) for _ in range(d)]
                v0[rng.randrange(d)] = rng.randrange(500, 3000)
            else:
                v0 = [rng.randrange(0, 3) * rng.randrange(0, 400) for _ in range(d)]
            N, R, x = test_A(P, v0, 6000)
            tot += 1
            if R:
                worst = max(worst, (N - len(P.rules) * x) / R)
    print("A: %d runs of random lowest-terms programs (2-5 primes, 2-8 fractions, exponents <= 3), "
          "up to 6000 steps each: L1, EP, GL hold everywhere; largest (N - m*x)/R seen = %.2f"
          % (tot, worst))
    # ---- B
    hist = {}
    maxg = {}
    for t in range(nprog * 4):
        d = rng.randrange(2, 6)
        m = rng.randrange(2, 9)
        P = random_program(rng, d, m)
        v0 = [rng.choice([0, 0, 1, 2, 10 ** 40 + rng.randrange(10 ** 40),
                          rng.randrange(1, 9) * 10 ** 40, 7 * 10 ** 39]) for _ in range(d)]
        try:
            g, R = test_B(P, v0, 300)
        except RuntimeError:
            continue
        hist[g] = hist.get(g, 0) + 1
        maxg[m] = max(maxg.get(m, 0), g)
    print("B: fast-forward from exponents ~10^40, 300 runs: number of giant runs -> programs:",
          dict(sorted(hist.items())))
    print("   most giant runs seen, by number of fractions m:", dict(sorted(maxg.items())),
          "(bound 2^m - 1)")
    # ---- C
    nfast = nslow = 0
    nonzero = 0
    multi = 0
    progs = 0
    mixed = 0
    for t in range(nprog):
        d = rng.randrange(2, 6)
        m = rng.randrange(2, 9)
        P = random_program(rng, d, m)
        cof = [0] + [rng.choice([0, 0, 1, 1, 2]) for _ in range(d - 1)]
        fast, slow, slopes, nshapes = test_C(P, cof, rng)
        progs += 1
        nfast += fast
        nslow += slow
        if fast and slow:
            mixed += 1
        if slopes and any(s != 0 for s in next(iter(slopes))):
            nonzero += 1
        if nshapes > 1:
            multi += 1
    print("C: %d programs x 12 residue classes x 4 inputs near 10^60: %d classes halt within 1500 runs "
          "(always all four inputs, same fraction sequence, exponents affine in x), %d classes do not; "
          "%d programs have a nonzero slope, %d programs have classes that differ (in constants or "
          "sequence) but never in slope, %d programs have both kinds of class"
          % (progs, nfast, nslow, nonzero, multi, mixed))


def games():
    from fractions import Fraction
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

    def make(fracs):
        P = Program()
        for p in primes:
            P.prime(str(p))
        for f in fracs:
            f = Fraction(f)
            den, num = {}, {}
            for j, p in enumerate(primes):
                a, b = f.numerator, f.denominator
                while a % p == 0:
                    a //= p
                    num[j] = num.get(j, 0) + 1
                while b % p == 0:
                    b //= p
                    den[j] = den.get(j, 0) + 1
            P.rule(den, num)
        return P

    def vec(n):
        v = []
        for p in primes:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            v.append(e)
        return v

    for name, fracs, n0 in [
        ("49/20 9/98 10/21 28 from 49", ["49/20", "9/98", "10/21", "28"], 49),
        ("45/14 6/35 7/5 147/100 7/3 2205 from 2",
         ["45/14", "6/35", "7/5", "147/100", "7/3", "2205"], 2),
        ("196/225 9/245 25/28 14 from 2", ["196/225", "9/245", "25/28", "14"], 2),
        ("PRIMEGAME from 2", ["17/91", "78/85", "19/51", "23/38", "29/33", "77/29", "95/23",
                              "77/19", "1/17", "11/13", "13/11", "15/14", "15/2", "55"], 2),
    ]:
        P = make(fracs)
        v = vec(n0)
        out = []
        steps = runs = 0
        cur = -1
        longest = 0
        curlen = 0
        for target in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6):
            while steps < target:
                j = first(P.rules, v)
                if j != cur:
                    runs += 1
                    cur = j
                    curlen = 0
                curlen += 1
                longest = max(longest, curlen)
                apply(P.rules[j], v, 1)
                steps += 1
            out.append("%d/%d=%.3f" % (steps, runs, steps / runs))
        print("D: %-42s steps/runs: %s; longest run %d; largest exponent now %d"
              % (name, "  ".join(out), longest, max(v)))


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'games':
        games()
    elif len(sys.argv) > 1 and sys.argv[1] == 'growth':
        pass
    else:
        main()


def growth():
    """E: number of runs to halting at x = 1296+j, 2592+j, 5184+j (cap 40000 runs)."""
    rng = random.Random(5)
    nprog = int(sys.argv[2]) if len(sys.argv) > 2 else 600
    kinds = {}
    examples = []
    for t in range(nprog):
        d = rng.randrange(2, 6)
        m = rng.randrange(2, 9)
        P = random_program(rng, d, m)
        cof = [0] + [rng.choice([0, 0, 1, 1, 2]) for _ in range(d - 1)]
        for j in range(6):
            rs = []
            for mult in (1, 2, 4):
                v0 = list(cof)
                v0[0] = 1296 * mult + j
                try:
                    v, trace, done = run_faithful(P, v0, 40000)
                except RuntimeError:
                    done, trace = False, []
                rs.append(len(trace) if done else None)
            if None in rs:
                kind = 'does not halt (or cap)' if rs.count(None) == 3 else 'mixed'
            elif rs[0] == rs[1] == rs[2]:
                kind = 'same number of runs'
            else:
                r1, r2 = rs[1] / rs[0], rs[2] / rs[1]
                kind = 'runs double with x' if abs(r1 - 2) < 0.05 and abs(r2 - 2) < 0.05 else 'other'
                if kind == 'other':
                    examples.append((P.rules, cof, j, rs))
            kinds[kind] = kinds.get(kind, 0) + 1
    print("E: %d programs x 6 residues, x = 1296+j, 2592+j, 5184+j:" % nprog, kinds)
    for e in examples[:8]:
        print("   other:", e)


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'growth':
    growth()
