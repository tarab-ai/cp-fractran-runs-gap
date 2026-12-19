"""Which scalar index of a mode orders the 'surplus' relation?  Family: consumers + generator (1,1,1), real thresholds.
Relation: q is in surplus in M_p (q grows when p is the limiting coordinate).  Candidates for an index s with
(q surplus in M_p) => s_q < s_p :  (a) smallest threshold in the coordinate; (b) generator steps per consumer firing in the mode."""
import sys, numpy as np, numba as nb

@nb.njit(cache=True)
def mode(P, c, steps, out):
    k = P.shape[0]
    v = 0.0; ng = 0; nf = 0
    cons = np.zeros(3)
    burn = steps // 4
    for t in range(steps):
        if t == burn:
            ng = 0; nf = 0; cons[:] = 0.0
        hit = -1
        for i in range(k):
            if P[i, c] <= v + 1e-12: hit = i; break
        if hit < 0:
            v += 1.0; ng += 1
        else:
            v -= P[hit, c]; nf += 1
            for j in range(3): cons[j] += P[hit, j]
    for j in range(3): out[j] = (ng - cons[j]) / max(ng, 1)
    return ng / max(nf, 1)

@nb.njit(cache=True)
def sample(k, N, seed, res):
    np.random.seed(seed)
    P = np.zeros((k, 3)); d = np.zeros((3, 3)); per = np.zeros(3); mn = np.zeros(3)
    for n in range(N):
        scale = 0.3 + 3.0 * np.random.random()
        for i in range(k):
            for j in range(3): P[i, j] = 0.05 + scale * np.random.random()
        for c in range(3):
            per[c] = mode(P, c, 3000, d[c])
            mn[c] = P[:, c].min()
        for p in range(3):
            for q in range(3):
                if p == q: continue
                if d[p][q] > 0.01:            # q in surplus in M_p
                    res[0] += 1
                    if not (mn[q] < mn[p]): res[1] += 1
                    if not (per[q] < per[p] - 1e-9): res[2] += 1

k, N = int(sys.argv[1]), int(sys.argv[2])
res = np.zeros(3, dtype=np.int64); sample(k, N, 11, res)
print("k=%d samples=%d: surplus relations %d | violations of (a) min threshold: %d | of (b) steps per firing: %d" % (k, N, res[0], res[1], res[2]))
