"""Sign patterns of the three modes in the family (consumers + generator (1,1,1), real thresholds).
s[p][q] = sign of the drift of coordinate p in mode M_q (q is the limiting coordinate).  Tabulate the 6-sign patterns."""
import sys, numpy as np, numba as nb, collections


@nb.njit(cache=True)
def mode(P, c, steps, out):
    k = P.shape[0]
    v = 0.0; ng = 0
    cons = np.zeros(3)
    burn = steps // 4
    for t in range(steps):
        if t == burn:
            ng = 0; cons[:] = 0.0
        hit = -1
        for i in range(k):
            if P[i, c] <= v + 1e-12: hit = i; break
        if hit < 0:
            v += 1.0; ng += 1
        else:
            v -= P[hit, c]
            for j in range(3): cons[j] += P[hit, j]
    for j in range(3): out[j] = (ng - cons[j]) / max(ng, 1)

@nb.njit(cache=True)
def sample(k, N, seed, codes):
    np.random.seed(seed)
    P = np.zeros((k, 3)); d = np.zeros((3, 3))
    for n in range(N):
        scale = 0.3 + 3.0 * np.random.random()
        for i in range(k):
            for j in range(3): P[i, j] = 0.05 + scale * np.random.random()
        for c in range(3): mode(P, c, 3000, d[c])
        code = 0; mult = 1
        for (q, p) in ((2, 0), (2, 1), (0, 1), (0, 2), (1, 2), (1, 0)):
            s = 1 if d[q][p] > 0.01 else (2 if d[q][p] < -0.01 else 0)
            code += mult * s; mult *= 3
        codes[n] = code

k, N = int(sys.argv[1]), int(sys.argv[2])
codes = np.zeros(N, dtype=np.int64); sample(k, N, 7, codes)
cnt = collections.Counter(codes.tolist())
names = ["x in Mz", "y in Mz", "y in Mx", "z in Mx", "z in My", "x in My"]
print("k=%d samples=%d; order of signs:" % (k, N), names)
for code, c in cnt.most_common():
    s = []; q = code
    for _ in range(6): s.append("0+-"[q % 3]); q //= 3
    print("".join(s), c)
