# Lean formalisation: Counting runs in FRACTRAN: polynomial time with kept primes, and a gap between bounded and linear in lowest terms

Self-contained Lake project. Lean `v4.36.0`, Mathlib `v4.36.0`.

    lake exe cache get
    lake build
    lake env lean Check.lean   # prints the axioms of the three main theorems

No `sorry`. All three main theorems (`lemma1`, `theorem4`, `gap`) depend only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

| Lean | Paper |
|---|---|
| `Game`, `Game.Applies`, `Game.LowestTerms`, `Computation` (`FractranRunsGap/Basic.lean`) | §2: games as exponent vectors, FRACTRAN's order (first applicable fraction) |
| `runLen`, `cnt`, `runs`, `below`, `totalRuns` | runs, steps per fraction, runs per fraction, steps by earlier fractions, total runs |
| `lemma1` (`FractranRunsGap/Lemma1.lean`) | Lemma 1 (any game, kept primes allowed) |
| `fraction_bound` (`FractranRunsGap/Theorem4.lean`) | proof of Theorem 4: `N_i ≤ x + K R_i + C N_{<i}` for `b_i ≠ 0` (the episode inequality, as a potential-function induction over time) |
| `whole_bound` | proof of Theorem 4: `N_i ≤ K R_i` for a whole number, via Lemma 1 |
| `theorem4` | Theorem 4: `N ≤ (1 + C)^(m - 1) * (m * x + K * R)`, `K = Θ + C - 1`, `C ≥ 1` |
| `firstApp`, `step`, `exec`, `choice`, `RunStart`, `runsUpTo` (`FractranRunsGap/Exec.lean`) | FRACTRAN as a function: the first applicable fraction, the state after `n` steps, runs among the first `n` steps; halting = no fraction applies |
| `Tmpl`, `kind`, `next`, `traj` (`FractranRunsGap/Template.lean`) | proof of Theorem 6: a state `α z + β` on the class `x = P z + r` ("uniform state"); one symbolic step is a single step, or a whole run of the fraction ρ whose denominator lives on large primes ("stage change"), or halt / diverge |
| `not_apply_after_long`, `not_apply_earlier_after_long` | after a stage change by ρ, neither ρ nor an earlier fraction applies |
| `interleave`, `sep_card`, `nLong_bound` (`FractranRunsGap/Count.lean`) | between two stage changes by the same fraction there is one by an earlier fraction; hence at most `2^m - 1` stage changes (used instead of Corollary 5) |
| `alpha_dvd`, `not_stuck` | with `P = (Θ!)^(2^m)` every stage change has an integral slope |
| `sim_step`, `sim_many`, `runs_le`, `diverge_never_halts` (`FractranRunsGap/Simulate.lean`) | for large `z` the real game makes exactly the symbolic steps; runs ≤ symbolic steps |
| `redComp`, `redComp_last`, `slow_tail` (`FractranRunsGap/Reduced.lean`) | the reduced game after the last stage change; Theorem 4 applied to it gives at least `x / E` runs |
| `chainStep`, `slope`, `traj_alpha` (`FractranRunsGap/Gap.lean`) | the slopes depend only on the previous slopes, so all fast classes share `α` |
| `class_dichotomy`, `gap` | Theorem 6 |

Statement of `gap`: for a lowest-terms game `G`, start vector `startVec μ p0 x = μ + x e_{p0}`, there are `P > 0`, `X`, `E` and `α ≥ 0` (rational) such that for every `r < P` either (fast) there are `R` and `β` with: for all `x ≥ X`, `x ≡ r (mod P)`, the game halts at some time `n` with at most `R` runs before `n` and final vector `α x + β`; or (slow) for all such `x` and every halting time `n`, `x ≤ E · (runs before n)` (vacuous if the game never halts). Not formalised from the paper's statement: that the fractions of the successive runs form the same sequence on a fast class. Here `P = (Θ'!)^(2^m)` with `Θ' = 1 + Σ b`, and `ε = 1/E`.

How Theorem 4's exclusion of "a final endless run of a whole number" is stated: the hypothesis `hlast` requires that the run of each whole number that is in progress at time `N` has length at most `Θ`. By Lemma 1 a longer run of a whole number is endless, so this is the same restriction.

Not formalised: Theorem 2 (kept primes, Turing machines), Corollary 5, Theorem 8.
