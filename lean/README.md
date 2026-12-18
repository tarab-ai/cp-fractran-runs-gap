# Lean formalisation: Counting runs in FRACTRAN: polynomial time with kept primes, and a gap between bounded and linear in lowest terms

Self-contained Lake project. Lean `v4.36.0`, Mathlib `v4.36.0`.

    lake exe cache get
    lake build
    lake env lean Check.lean   # prints the axioms of the two main theorems

No `sorry`. Both main theorems depend only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

| Lean | Paper |
|---|---|
| `Game`, `Game.Applies`, `Game.LowestTerms`, `Computation` (`FractranRunsGap/Basic.lean`) | §2: games as exponent vectors, FRACTRAN's order (first applicable fraction) |
| `runLen`, `cnt`, `runs`, `below`, `totalRuns` | runs, steps per fraction, runs per fraction, steps by earlier fractions, total runs |
| `lemma1` (`FractranRunsGap/Lemma1.lean`) | Lemma 1 (any game, kept primes allowed) |
| `fraction_bound` (`FractranRunsGap/Theorem4.lean`) | proof of Theorem 4: `N_i ≤ x + K R_i + C N_{<i}` for `b_i ≠ 0` (the episode inequality, as a potential-function induction over time) |
| `whole_bound` | proof of Theorem 4: `N_i ≤ K R_i` for a whole number, via Lemma 1 |
| `theorem4` | Theorem 4: `N ≤ (1 + C)^(m - 1) * (m * x + K * R)`, `K = Θ + C - 1`, `C ≥ 1` |

How Theorem 4's exclusion of "a final endless run of a whole number" is stated: the hypothesis `hlast` requires that the run of each whole number that is in progress at time `N` has length at most `Θ`. By Lemma 1 a longer run of a whole number is endless, so this is the same restriction.

Not formalised: Theorem 2 (kept primes, Turing machines), Corollary 5, Theorem 6 (the gap), Theorem 8.
