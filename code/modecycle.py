"""General lowest-terms games on three primes: compute the drift of each mode M_c (control c, other two unlimited) and
test whether the three modes ever form a transfer cycle x->y->z->x or its mirror.  Also Lemma 3: the cycle of M_c does not
depend on the starting value of c.     usage: modecycle.py K M N SEED"""
import sys, random

def mode(rules, c, start):
    """c alone is limited.  Returns (drift vector over one cycle, cyclic word) or None if the run halts / runs away."""
    v = start; seen = {}; hist = []
    for t in range(100000):
        hit = None
        for i, r in enumerate(rules):
            if v + r[c] >= 0 or r[c] >= 0:
                if r[c] < 0 and v + r[c] < 0: continue
                hit = i; break
        if hit is None: return None
        if v in seen:
            w = hist[seen[v]:]
            d = [sum(rules[i][j] for i in w) for j in range(3)]
            m = min(range(len(w)), key=lambda s: w[s:] + w[:s])
            return d, tuple(w[m:] + w[:m])
        seen[v] = len(hist); hist.append(hit)
        v += rules[hit][c]
        if v > 60: return "runaway", (hit,)
    return None

k, m, N, seed = (int(a) for a in sys.argv[1:5])
rng = random.Random(seed)
vecs = [(a, b, c) for a in range(-m, m+1) for b in range(-m, m+1) for c in range(-m, m+1) if (a, b, c) != (0, 0, 0)]
cyc = 0; tested = 0; lemma3_fail = 0; allmodes = 0
for n in range(N):
    rules = [rng.choice(vecs) for _ in range(k)]
    dr = []
    for c in range(3):
        res = [mode(rules, c, s) for s in range(0, 3*m + 2)]
        res = [r for r in res if r is not None and r[0] != "runaway"]
        if len(set(r[1] for r in res)) > 1: lemma3_fail += 1
        dr.append(res[0][0] if res else None)
    tested += 1
    if any(d is None for d in dr): continue
    allmodes += 1
    x, y, z = 0, 1, 2
    c1 = dr[z][x] < 0 < dr[z][y] and dr[x][y] < 0 < dr[x][z] and dr[y][z] < 0 < dr[y][x]
    c2 = dr[z][y] < 0 < dr[z][x] and dr[y][x] < 0 < dr[y][z] and dr[x][z] < 0 < dr[x][y]
    if c1 or c2:
        cyc += 1
        if cyc <= 3: print("CYCLE", rules, dr)
print("k=%d m=%d: games %d, with all three modes cyclic-bounded %d, transfer cycles %d, Lemma 3 failures %d" % (k, m, tested, allmodes, cyc, lemma3_fail))
