"""Independent checks for Section 7 (how many primes), written for version 1.1; pure Python, seeded.
usage: python3 check_primes.py        (about ten minutes)"""
import random

def run(G, v, steps):
    """G: list of (requirement, effect) on exponent vectors; FRACTRAN's order.  Returns the fraction sequence."""
    seq = []
    for _ in range(steps):
        for i, (r, e) in enumerate(G):
            if all(x >= y for x, y in zip(v, r)):
                v = [x + y for x, y in zip(v, e)]; seq.append(i); break
        else:
            break
    return seq, v

def tail_period(seq):
    L = len(seq) // 2; s = seq[-L:]
    for p in range(1, L // 3):
        if s[p:] == s[:-p]:
            return p
    return None

# 1. Theorem 14: 450/100, 12/90, 10 (and the four-fraction version with 162/225) from 2.
K3 = [((2,0,2), (-1,2,0)), ((1,2,1), (1,-1,-1)), ((0,0,0), (1,0,1))]
K4 = [K3[0], K3[1], ((0,2,2), (1,2,-2)), K3[2]]
seq3, _ = run(K3, [1,0,0], 2_700_000)
seq4, _ = run(K4, [1,0,0], 2_700_000)
runs0 = []; i = 0
while i < len(seq3):
    j = i
    while j < len(seq3) and seq3[j] == seq3[i]: j += 1
    if seq3[i] == 0 and j - i > 2: runs0.append(j - i)
    i = j
print("1. kept example: long runs of 450/100:", runs0)
print("   equal to 6*4^k for all complete runs:", all(r == 6 * 4**k for k, r in enumerate(runs0[:-1])))
print("   four-fraction version: same sequence with indices shifted:", [x if x < 2 else x + 1 for x in seq3] == seq4,
      "; 162/225 used", seq4.count(2), "times")
# step identity (n+1,1,2) -> (4n+1,1,2) in 5n steps
ok = True
for n in range(1, 300):
    s, v = run(K3, [n+1,1,2], 5*n)
    ok &= (v == [4*n+1,1,2]) and s[:n] == [0]*n
print("   (n+1,1,2) -> (4n+1,1,2) in 5n steps, n = 1..299:", ok)

# 2. Lemma 15 (one mode): lowest-terms one-prime games, all cycles have the same word.
rng = random.Random(14); bad = 0
for t in range(20000):
    rules = []
    for i in range(rng.randint(1, 6)):
        rules.append(("t", rng.randint(1, 9)) if rng.random() < 0.7 else ("b", rng.randint(0, 5)))
    def F(c):
        for kind, a in rules:
            if kind == "b": return c + a, (kind, a)
            if a <= c: return c - a, (kind, a)
        return None, None
    words = set()
    for s0 in range(40):
        c = s0; seen = {}; hist = []
        while c is not None and c < 200 and c not in seen:
            seen[c] = len(hist); c2, w = F(c); hist.append(w); c = c2
        if c is None or c >= 200: continue
        cyc = hist[seen[c]:]
        words.add(min(tuple(cyc[i:] + cyc[:i]) for i in range(len(cyc))))
    bad += len(words) > 1
print("2. one-mode lemma: 20000 random one-prime games, games with two cycle words:", bad)

# 3. Theorem 13 (two primes, kept primes allowed): random games, six starts each.
rng = random.Random(12); bad = 0; inf = 0
for t in range(20000):
    G = []
    for i in range(rng.randint(2, 5)):
        r = [rng.randint(0, 3) for _ in range(2)]
        G.append((r, [rng.randint(-x, 3) for x in r]))
    for start in ([0,0], [1,0], [0,1], [5,5], [9,0], [0,9]):
        s, _ = run(G, start[:], 3000)
        if len(s) < 3000: continue
        inf += 1; bad += tail_period(s) is None
print("3. two primes, kept allowed: 20000 games, infinite computations", inf, ", without a short tail period:", bad)

# 4. Conjecture 17: hill-climbing towards a cycle of modes in consumer-generator games.
def mode(B, g, c):
    v = 0; seen = {}; seq = []
    while v not in seen:
        seen[v] = len(seq)
        for i, b in enumerate(B):
            if b[c] <= v: seq.append(i); v -= b[c]; break
        else: seq.append(-1); v += g[c]
    cyc = seq[seen[v]:]; ng = cyc.count(-1)
    return [g[j]*ng - sum(B[i][j] for i in cyc if i >= 0) for j in range(3)], max(ng, 1)
def score(B, g):
    D = [mode(B, g, c) for c in range(3)]; best = -1e9
    for (X, Y, Z) in ((0,1,2), (0,2,1)):
        req = [(-D[Z][0][X], D[Z][1]), (D[Z][0][Y], D[Z][1]), (-D[X][0][Y], D[X][1]),
               (D[X][0][Z], D[X][1]), (-D[Y][0][Z], D[Y][1]), (D[Y][0][X], D[Y][1])]
        m = [a / n / max(g) for a, n in req]; sat = sum(x > 0 for x in m)
        if sat == 6: return 99
        best = max(best, sat + sum(min(x, 0) for x in m))
    return best
rng = random.Random(17); cyc = 0; top = 0
for trial in range(800):
    k = rng.randint(3, 7); M = 12
    B = [[rng.randint(1, M) for _ in range(3)] for _ in range(k)]; g = [rng.randint(1, M) for _ in range(3)]
    s = score(B, g)
    for it in range(300):
        B2 = [r[:] for r in B]; g2 = g[:]
        if rng.random() < 0.2: g2[rng.randrange(3)] = rng.randint(1, M)
        else: B2[rng.randrange(k)][rng.randrange(3)] = rng.randint(1, M)
        s2 = score(B2, g2)
        if s2 >= s: B, g, s = B2, g2, s2
        if s == 99: break
    top = max(top, s); cyc += s == 99
print("4. no-cycle: 800 hill climbs (3-7 consumers, entries <= 12): cycles found", cyc, ", best score %.3f (6 = cycle)" % top)

# 5. Corollary 19: lowest-terms games with at most two fractions before rho, or rho = (1,1,1).
rng = random.Random(19); n = 0; bad = 0
for t in range(4500):
    M = rng.randint(2, 4); pre = rng.randint(0, 2)
    G = [[rng.randint(-M, -1) for _ in range(3)] for _ in range(pre)]
    if rng.random() < 0.3 and pre > 0: G.append([1,1,1])
    else:
        e = [rng.randint(-M, M) for _ in range(3)]
        if all(x < 0 for x in e): e[rng.randrange(3)] = rng.randint(0, M)
        G.append(e)
    G += [[rng.randint(-M, M) for _ in range(3)] for _ in range(rng.randint(0, 5))]
    G = [([max(-x, 0) for x in e], e) for e in G if any(e)]
    for start in ([0,0,0], [5,0,0], [0,5,0], [0,0,5], [3,7,11], [20,1,1]):
        s, _ = run(G, start[:], 20000)
        if len(s) < 20000: continue
        n += 1; bad += tail_period(s) is None
print("5. corollary: 4500 games, infinite computations", n, ", without a short tail period:", bad)
