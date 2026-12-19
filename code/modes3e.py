"""Cycle products.  Family: consumers + generator (1,..,1), real thresholds.  m_p[q] = consumption rate of q in mode M_p.
Test: for every cyclic sequence p1 -> p2 -> ... -> p1, the product of m_{p_i}[p_{i+1}] is >= 1.
usage: modes3e.py D K N"""
import sys, itertools, numpy as np, numba as nb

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
def sample(D, k, N, seed, cyc, out, keep):
    np.random.seed(seed)
    P = np.zeros((k, D)); m = np.zeros((D, D))
    lo = 1e9
    for n in range(N):
        scale = 0.3 + 3.0 * np.random.random()
        for i in range(k):
            for j in range(D): P[i, j] = 0.05 + scale * np.random.random()
        for c in range(D): mode(P, c, 8000, m[c])
        for a in range(cyc.shape[0]):
            L = 0
            while L < cyc.shape[1] and cyc[a, L] >= 0: L += 1
            pr = 1.0
            for i in range(L): pr *= m[cyc[a, i]][cyc[a, (i+1) % L]]
            out[0] += 1
            if pr < 0.995: out[1] += 1
            if pr < lo:
                lo = pr
                for i in range(k):
                    for j in range(D): keep[i, j] = P[i, j]
    return lo

D, k, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
cycs = []
for L in range(2, D+1):
    for c in itertools.permutations(range(D), L):
        if c[0] == min(c): cycs.append(list(c) + [-1]*(D-L))
cyc = np.array(cycs, dtype=np.int64)
out = np.zeros(2, dtype=np.int64); keep = np.zeros((k, D))
lo = sample(D, k, N, 3, cyc, out, keep)
print("D=%d k=%d samples=%d: cycle products tested %d, below 1: %d, smallest %.4f" % (D, k, N, out[0], out[1], lo))
if out[1]: print(keep)
