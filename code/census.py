"""Census of small vector games (FRACTRAN on d primes).  A rule is an integer vector; it applies if the result is
non-negative; the first applicable rule fires.  For each program and several starting vectors, decide whether the
run halts or its rule sequence becomes periodic.  Report programs for which neither is seen.
usage: census.py D K M MODE [N SEED]   D primes, K rules, entries in [-M, M]; MODE = all | random"""
import sys, itertools, numpy as np, numba as nb, random, time

@nb.njit(cache=True)
def run(rules, start, T, seq):
    k, d = rules.shape
    v = start.copy()
    for t in range(T):
        hit = -1
        for i in range(k):
            ok = True
            for j in range(d):
                if v[j] + rules[i, j] < 0: ok = False; break
            if ok: hit = i; break
        if hit < 0: return t
        for j in range(d): v[j] += rules[hit, j]
        seq[t] = hit
    return -1

@nb.njit(cache=True)
def tail_period(seq, T, pi):
    L = T // 2
    off = T - L
    pi[0] = 0
    for i in range(1, L):          # prefix function of the reversed tail
        j = pi[i-1]
        a = seq[T-1-i]
        while j > 0 and a != seq[T-1-j]: j = pi[j-1]
        if a == seq[T-1-j]: j += 1
        pi[i] = j
    return L - pi[L-1]

@nb.njit(cache=True)
def classify(rules, starts, T1, T2, seq, pi):
    worst = 0
    for s in range(starts.shape[0]):
        r = run(rules, starts[s], T1, seq)
        if r >= 0: continue
        p = tail_period(seq, T1, pi)
        if 3 * p <= T1 // 2: continue
        r = run(rules, starts[s], T2, seq)
        if r >= 0: continue
        p = tail_period(seq, T2, pi)
        if 3 * p <= T2 // 2: continue
        worst = s + 1
        break
    return worst

def main():
    d, k, m, mode = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    T1, T2 = 4000, 400000
    seq = np.zeros(T2, dtype=np.int8); pi = np.zeros(T2, dtype=np.int64)
    vecs = [v for v in itertools.product(range(-m, m+1), repeat=d) if any(v)]
    starts = []
    for n in (1, 2, 3, 5, 7, 12, 27, 50):
        for j in range(d):
            s = [0]*d; s[j] = n; starts.append(s)
    starts.append([3]*d); starts.append([10, 1] + [0]*(d-2)); starts.append([1, 10] + [0]*(d-2))
    starts = np.array(starts, dtype=np.int64)
    if mode == "all":
        progs = itertools.product(vecs, repeat=k); total = len(vecs)**k
    else:
        N = int(sys.argv[5]); rng = random.Random(int(sys.argv[6]))
        progs = (tuple(rng.choice(vecs) for _ in range(k)) for _ in range(N)); total = N
    t0 = time.time(); n = 0; unknown = []
    for P in progs:
        n += 1
        w = classify(np.array(P, dtype=np.int64), starts, T1, T2, seq, pi)
        if w:
            unknown.append((P, starts[w-1].tolist()))
            if len(unknown) <= 12: print("UNDECIDED", P, "start", starts[w-1].tolist(), flush=True)
    print("d=%d k=%d m=%d %s: programs %d, undecided %d, time %.0fs" % (d, k, m, mode, n, len(unknown), time.time()-t0), flush=True)
main()
