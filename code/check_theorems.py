"""Independent checks of Lemma 1, Theorem 4, Corollary 5 and Theorem 6 of the paper.
A game is a list of (b, a) pairs of exponent vectors (denominator, numerator), lowest terms
(disjoint supports). FRACTRAN's order: use the first fraction i with v >= b_i."""
import random, sys
from fractions import Fraction
from math import gcd

def first(game, v):
    for i, (b, a) in enumerate(game):
        if all(v[p] >= b[p] for p in range(len(v))):
            return i
    return -1

def rand_game(rng, d, m, E):
    g = []
    for _ in range(m):
        while True:
            b = [0]*d; a = [0]*d
            for p in range(d):
                r = rng.random()
                if r < 0.35: b[p] = rng.randint(1, E)
                elif r < 0.7: a[p] = rng.randint(1, E)
            if any(b) or any(a): break
        g.append((b, a))
    return g

def params(game):
    Th = max(max(b) for b, a in game); C = max(max(a) for b, a in game)
    return Th, C

# ---------- Part A: Lemma 1, Theorem 2 on every prefix, Corollary, step by step ----------
def part_A(trials, seed):
    rng = random.Random(seed); viol = 0; worst = 0.0; ncomp = 0; corviol = 0
    for t in range(trials):
        d = rng.randint(2, 5); m = rng.randint(2, 8)
        game = rand_game(rng, d, m, 3)
        Th, C = params(game)
        if C == 0: continue
        K = Th + C - 1
        v = [rng.randint(0, 12) for _ in range(d)]; x = max(v)
        runs = []          # (fraction, length)
        N = 0
        for step in range(5000):
            i = first(game, v)
            if i < 0: break
            b, a = game[i]
            if not any(b):
                # a whole number: either an earlier fraction cuts in within Theta steps, or it runs forever
                pass
            if runs and runs[-1][0] == i: runs[-1][1] += 1
            else:
                if runs and i < runs[-1][0] and runs[-1][1] > Th: viol += 1   # Lemma 1
                runs.append([i, 1])
            for p in range(d): v[p] += a[p] - b[p]
            N += 1
            R = len(runs)
            # Theorem 2 for this prefix; a run of a whole number longer than Theta is endless: stop counting there
            if not any(game[runs[-1][0]][0]) and runs[-1][1] > Th: N -= 1; break
            bound = (1 + C) ** (m - 1) * (K * R + m * x)
            if N > bound: viol += 1
            worst = max(worst, N / bound)
        ncomp += 1
        # Corollary on the first R runs, R = all runs recorded
        R = len(runs)
        lam = [0]*m; lam[0] = K + 1
        for i in range(1, m): lam[i] = K + C * R * lam[i-1]
        for i in range(m):
            g = sum(1 for f, L in runs if f == i and L >= lam[i])
            if g > 2 ** i: corviol += 1
    return ncomp, viol, corviol, worst

# ---------- fast simulator: runs counted, a run jumped once Theta+1 steps have passed (Lemma 1) ----------
def fast(game, v, maxruns):
    """Returns (halted, runs, final v, fraction sequence)."""
    Th, C = params(game); d = len(v); runs = 0; seq = []; last = -1
    while runs < maxruns:
        i = first(game, v)
        if i < 0: return True, runs, v, seq
        b, a = game[i]
        runs += 1; seq.append(i)
        k = 0
        while True:                      # single steps
            for p in range(d): v[p] += a[p] - b[p]
            k += 1
            j = first(game, v)
            if j != i: break
            if k > Th:                    # no earlier fraction can cut in now: jump
                if not any(b): return False, runs, v, seq      # endless run of a whole number
                jump = min((v[p] - b[p]) // b[p] + 1 for p in range(d) if b[p])
                for p in range(d): v[p] += jump * (a[p] - b[p])
                assert first(game, v) != i
                break
    return False, runs, v, seq

def part_C(games, seed, P=12):
    """Theorem 3: start 2^x * marker, classes x mod P, x = base + j*P at three scales.
    Each class must either have the same number of runs at all scales (fast) or runs growing
    linearly / not halting (slow); fast classes of one game share one slope vector."""
    rng = random.Random(seed); stats = {"fast": 0, "slow": 0, "between": 0}; slopeviol = 0
    for g in range(games):
        d = rng.randint(2, 4); m = rng.randint(2, 6)
        game = rand_game(rng, d, m, 3)
        Th, C = params(game)
        marker = [0] + [rng.randint(0, 2) for _ in range(d - 1)]
        slopes = set()
        for r in range(P):
            res = []; seqs = []
            for X in (10**4, 10**5, 10**6):
                x = X - X % P + r
                v = marker[:]; v[0] += x
                h, R, w, seq = fast(game, v, 3000)
                res.append((h, R, w[:], x)); seqs.append(seq)
            if all(h for h, R, w, x in res) and len({R for h, R, w, x in res}) == 1:
                stats["fast"] += 1
                (h1, R1, w1, x1), (h2, R2, w2, x2) = res[0], res[1]
                (h3, R3, w3, x3) = res[2]
                sl = tuple(Fraction(w2[p] - w1[p], x2 - x1) for p in range(d))
                # exact affinity in x across the three inputs
                if seqs[0] != seqs[1] or seqs[1] != seqs[2] or any((w3[p] - w2[p]) * (x2 - x1) != (w2[p] - w1[p]) * (x3 - x2) for p in range(d)):
                    stats["between"] += 1
                slopes.add(sl)
            elif not res[0][0] or res[0][1] >= 3000:
                stats["slow"] += 1
            else:
                Rs = [R for h, R, w, x in res]
                # slow-but-halting: runs must grow with x (at least by a factor 5 per factor 10)
                if all(h for h, R, w, x in res) and Rs[1] >= 5 * Rs[0] and Rs[2] >= 5 * Rs[1]:
                    stats["slow"] += 1
                elif not all(h for h, R, w, x in res):
                    stats["slow"] += 1
                else:
                    stats["between"] += 1
        if len(slopes) > 1: slopeviol += 1
    return stats, slopeviol

if __name__ == "__main__":
    nA = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    nC = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    c, v, cv, w = part_A(nA, 1)
    print(f"A: {c} computations of random lowest-terms games (2-5 primes, 2-8 fractions, entries <= 3, start <= 12, <= 5000 steps):")
    print(f"   Lemma 1 and Theorem 4 (every prefix) violations: {v}; Corollary 5 violations: {cv}; largest N/bound = {w:.4f}")
    s, sv = part_C(nC, 2)
    print(f"C: {nC} random games x 12 classes, x near 10^4, 10^5, 10^6 (run cap 3000): {s}; games with two slope vectors among fast classes: {sv}")
