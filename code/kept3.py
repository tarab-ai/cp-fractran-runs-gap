"""Games with kept primes on D primes: a rule is (threshold t >= 0, effect e >= -t); applies iff v >= t; first applicable fires.
Random search for runs that neither halt nor become periodic.   usage: kept3.py D K M N SEED"""
import sys, random, time, numpy as np, numba as nb

@nb.njit(cache=True)
def run(th, ef, start, T, seq):
    k, d = th.shape
    v = start.copy()
    for t in range(T):
        hit = -1
        for i in range(k):
            ok = True
            for j in range(d):
                if v[j] < th[i, j]: ok = False; break
            if ok: hit = i; break
        if hit < 0: return t
        for j in range(d): v[j] += ef[hit, j]
        seq[t] = hit
    return -1

@nb.njit(cache=True)
def tail_period(seq, T, pi):
    L = T // 2
    pi[0] = 0
    for i in range(1, L):
        j = pi[i-1]
        a = seq[T-1-i]
        while j > 0 and a != seq[T-1-j]: j = pi[j-1]
        if a == seq[T-1-j]: j += 1
        pi[i] = j
    return L - pi[L-1]

@nb.njit(cache=True)
def classify(th, ef, starts, T1, T2, seq, pi):
    for s in range(starts.shape[0]):
        r = run(th, ef, starts[s], T1, seq)
        if r >= 0: continue
        if 3 * tail_period(seq, T1, pi) <= T1 // 2: continue
        r = run(th, ef, starts[s], T2, seq)
        if r >= 0: continue
        if 3 * tail_period(seq, T2, pi) <= T2 // 2: continue
        return s + 1
    return 0

d, k, m, N, seed = (int(a) for a in sys.argv[1:6])
rng = random.Random(seed)
T1, T2 = 4000, 400000
seq = np.zeros(T2, dtype=np.int8); pi = np.zeros(T2, dtype=np.int64)
starts = np.array([[n if j == i else 0 for j in range(d)] for n in (1, 2, 3, 5, 7, 12, 27) for i in range(d)] + [[3]*d], dtype=np.int64)
bad = 0; t0 = time.time()
for n in range(N):
    th = np.array([[rng.randint(0, m) for _ in range(d)] for _ in range(k)], dtype=np.int64)
    ef = np.array([[rng.randint(-int(th[i, j]), m) for j in range(d)] for i in range(k)], dtype=np.int64)
    w = classify(th, ef, starts, T1, T2, seq, pi)
    if w:
        bad += 1
        if bad <= 4: print("UNDECIDED thresholds", th.tolist(), "effects", ef.tolist(), "start", starts[w-1].tolist(), flush=True)
print("kept d=%d k=%d m=%d: programs %d, undecided %d, time %.0fs" % (d, k, m, N, bad, time.time()-t0), flush=True)
