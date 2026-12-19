"""Special family on d primes: k pure consumers (every entry negative) in list order, then one free generator rho >= 0.
The state grows by rho until a consumer fits; the first that fits fires.  Decide: is the rule sequence eventually periodic?
usage: freegen.py D K M MODE [N SEED]     consumers have entries in [-M,-1], rho in [0,M]; MODE = all | random"""
import sys, itertools, random, time
import numpy as np, numba as nb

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
    pi[0] = 0
    for i in range(1, L):
        j = pi[i-1]
        a = seq[T-1-i]
        while j > 0 and a != seq[T-1-j]: j = pi[j-1]
        if a == seq[T-1-j]: j += 1
        pi[i] = j
    return L - pi[L-1]

@nb.njit(cache=True)
def classify(rules, starts, T1, T2, seq, pi):
    for s in range(starts.shape[0]):
        r = run(rules, starts[s], T1, seq)
        p = tail_period(seq, T1, pi)
        if 3 * p <= T1 // 2: continue
        r = run(rules, starts[s], T2, seq)
        p = tail_period(seq, T2, pi)
        if 3 * p <= T2 // 2: continue
        return s + 1
    return 0

def main():
    d, k, m, mode = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    T1, T2 = 6000, 600000
    seq = np.zeros(T2, dtype=np.int8); pi = np.zeros(T2, dtype=np.int64)
    cons = list(itertools.product(range(-m, 0), repeat=d))
    gens = [g for g in itertools.product(range(0, m+1), repeat=d) if any(g)]
    starts = np.array([[0]*d, [7]*d] + [[23 if j == i else 0 for j in range(d)] for i in range(d)], dtype=np.int64)
    if mode == "all":
        progs = (c + (g,) for c in itertools.product(cons, repeat=k) for g in gens)
    else:
        N = int(sys.argv[5]); rng = random.Random(int(sys.argv[6]))
        progs = (tuple(rng.choice(cons) for _ in range(k)) + (rng.choice(gens),) for _ in range(N))
    t0 = time.time(); n = 0; bad = 0
    for P in progs:
        n += 1
        w = classify(np.array(P, dtype=np.int64), starts, T1, T2, seq, pi)
        if w:
            bad += 1
            if bad <= 15: print("UNDECIDED", P, "start", starts[w-1].tolist(), flush=True)
    print("freegen d=%d k=%d m=%d %s: programs %d, undecided %d, time %.0fs" % (d, k, m, mode, n, bad, time.time()-t0), flush=True)
main()
