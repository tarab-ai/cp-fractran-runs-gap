"""Hypothesis H.  Family: consumers + generator (1,..,1) in D coordinates, real thresholds.
m_p = consumption rates (per generator step) in mode M_p (only coordinate p limited).
H: if coordinate q is in surplus in M_p (m_p[q] < 1) then m_q >= m_p in every coordinate.
usage: modes3d.py D K N"""
import sys, numpy as np, numba as nb

@nb.njit(cache=True)
def mode(P, c, steps, out):
    k, D = P.shape
    v = 0.0; ng = 0
    cons = np.zeros(D)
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
            for j in range(D): cons[j] += P[hit, j]
    for j in range(D): out[j] = cons[j] / max(ng, 1)

@nb.njit(cache=True)
def sample(D, k, N, seed, res):
    np.random.seed(seed)
    P = np.zeros((k, D)); m = np.zeros((D, D))
    worst = 0.0
    for n in range(N):
        scale = 0.3 + 3.0 * np.random.random()
        for i in range(k):
            for j in range(D): P[i, j] = 0.05 + scale * np.random.random()
        for c in range(D): mode(P, c, 6000, m[c])
        for p in range(D):
            for q in range(D):
                if p == q: continue
                if m[p][q] < 0.99:
                    res[0] += 1
                    bad = False
                    for r in range(D):
                        gap = m[p][r] - m[q][r]
                        if gap > 0.02:
                            bad = True
                            if gap > worst: worst = gap
                    if bad: res[1] += 1
    return worst

D, k, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
res = np.zeros(2, dtype=np.int64); w = sample(D, k, N, 5, res)
print("D=%d k=%d samples=%d: surplus relations %d, violations of H %d, worst gap %.3f" % (D, k, N, res[0], res[1], w))
