# Lean formalisation: Counting runs in FRACTRAN: polynomial time with kept primes, and a gap between bounded and linear in lowest terms

Self-contained Lake project. Lean `v4.36.0`, Mathlib `v4.36.0`.

    lake exe cache get
    lake build
    lake env lean Check.lean   # prints the axioms of the main theorems

No `sorry`. All main theorems (listed in `Check.lean`), including those added in version 1.1, depend only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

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
| `runSeq`, `runSeq_rt` (`FractranRunsGap/RunSeq.lean`) | the fractions of the successive runs; on a fast class they are the symbolic sequence, the same for all `x` |
| `class_dichotomy`, `gap` | Theorem 6 (all clauses) |
| `lam`, `sep_long`, `cor5`, `cor5_total` (`FractranRunsGap/Cor5.lean`) | Corollary 5: fraction `i` (0-based) has at most `2^i` runs reaching length `λ_i`; at most `2^m - 1` runs longer than `(K+1)(CR+1)^(m-1)` |
| `NoCut`, `Seg`, `Seg.comp`, `Seg.run` (`FractranRunsGap/Segment.lean`) | pieces of a computation in which every run ends because its fraction stops applying |
| `applyN`, `ExStep`, `ExRun`, `ExStep.det`, `exRun_of_nocut`, `Seg.exRun` (`FractranRunsGap/Exhaust.lean`) | the exhaustive clock; without cut-ins its steps are the runs of FRACTRAN's order |
| `Machine`, `Cfg`, `Machine.Reach`, `num`, `inTape`, `readOut`, `tab`, `game`, `op_mul`, `op_div`, `phase_*`, `tm_game`, `tm_game_clocks` (`FractranRunsGap/TMGame.lean`) | Theorem 2(b): the kept-prime game of a one-tape Turing machine; at most `8T + 9n + 8m + 16` runs, halts at `2^y`, same sequence under both clocks |
| `applies_applyN_iff`, `no_cut_after`, `run_growth`, `runs_growth`, `exStep_growth`, `exRun_growth` (`FractranRunsGap/Theorem2a.lean`) | Theorem 2(a): run length by one linear condition per prime; no cut-in after `Θ` uses; entries after `R` runs at most `(1+C)^R (B+Θ)` (exhaustive clock: `(1+C)^R B`). Running time itself not formalised |
| `Prog`, `frac`, `game`, `lowestTerms`, `loop_run`, `Visit`, `visit_run`, `Chain`, `Chain.run`, `chain_mul`, `chain_div` (`FractranRunsGap/LTCompile.lean`) | Theorem 8, compiler: marker-doubling loops, one-off and pending primes; lowest terms; a visit costs at most `log₂ V + 5` exhaustive steps |
| `K8`, `prog`, `chain_in`, `chain_step`, `chain_out`, `theorem8`, `theorem8_space` (`FractranRunsGap/Theorem8.lean`) | Theorem 8: at most `(4T + 6n + 4m + 9)(log₂ V + 5)` exhaustive steps; with space `S`, `(4T+6n+4m+9)((S+1)(⌊log₂ g⌋+1)+5)` |
| `KeptThree.G`, `sel`, `nxt`, `round`, `at_start`, `choice_in_run`, `choice_after_run`, `never_halts`, `not_periodic` (`FractranRunsGap/KeptThree.lean`) | Theorem 14 (version 1.1): `450/100, 12/90, 10` from 2; `(n+1,1,2) → (4n+1,1,2)` in `5n` steps; runs of length `6·4^k` of the first fraction, each followed by the second; never halts; the sequence of fractions is not eventually periodic |
| `OneMode.pick`, `next`, `orbit`, `step_same`, `same_word` (`FractranRunsGap/OneMode.lean`) | Lemma 15(c), core (version 1.1): if the one-prime computation from `u + δ` never goes below `δ`, the computations from `u` and `u + δ` use the same fractions for ever and stay `δ` apart |

Statement of `gap`: for a lowest-terms game `G`, start vector `startVec μ p0 x = μ + x e_{p0}`, there are `P > 0`, `X`, `E` and `α ≥ 0` (rational) such that for every `r < P` either (fast) there are `R` and `β` with: for all `x ≥ X`, `x ≡ r (mod P)`, the game halts at some time `n` with at most `R` runs before `n` and final vector `α x + β`; or (slow) for all such `x` and every halting time `n`, `x ≤ E · (runs before n)` (vacuous if the game never halts); on a fast class the list of fractions of the successive runs is the same for all such `x`. Here `P = (Θ'!)^(2^m)` with `Θ' = 1 + Σ b`, and `ε = 1/E`.

How Theorem 4's exclusion of "a final endless run of a whole number" is stated: the hypothesis `hlast` requires that the run of each whole number that is in progress at time `N` has length at most `Θ`. By Lemma 1 a longer run of a whole number is endless, so this is the same restriction.

Not formalised: the running-time claims of Theorem 2(a) and Theorem 8 (Lean has no cost model); their formal content is the growth and run-length statements above.
