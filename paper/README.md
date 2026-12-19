# Paper: Counting runs in FRACTRAN: polynomial time with kept primes, and a gap between bounded and linear in lowest terms

Files: `paper.tex`, `paper.pdf`. Code: `../code/`. Lean: `../lean/`.

## Sources
Working notes 340, 341 and 342 in claude-thinking-space (18 December 2026), as corrected after review on the same day (dated strike-throughs in the notes):
- 342 (whole): Lemma 1, Theorems 1–4 of the note = Lemma 1, Theorems 2, 4, 6, 8 of the paper; Corollary (342:118–127) = Corollary 5.
- 341:11–48: three-prime conjecture and census = §7. 341:50–72: the six- and four-fraction games = Examples 9, 10. 341:79–84: seven kept-prime rules = Example 3.
- 340:86–92: Conway's recipe applied to Collatz = Example 11.
- Version 1.1: note 343 (19 December 2026, with its review of the same day): Lemmas 2–3 and Theorems A–B of the note = Lemma 12, Lemma 15, Theorem 13 and Theorem 16 of the paper; the kept-prime example = Theorem 14; the no-cycle lemma = Conjecture 17; its proved cases = Proposition 18.

## Additions not in the notes
- Theorem 6, last step: the explicit argument that all fast classes end at the same stage (a stage either has a fraction ρ for every class or for none), which the note only implied.
- Corollary 5 proof: λ nondecreasing, the pigeonhole over fewer than R runs, written out.
- Theorem 4 proof: the case C = 0 set aside; whole numbers bounded by Θ ≤ K.
- Theorem 8 (Draft 4): full proof with the explicit bound (4T+6n+4m+9)(log₂V+5) exhaustive steps, one loop per control state, and an input zero test by moving E into Z and back (the program-checked compiler `ptime2.py` tests the input differently). Draft 3 and earlier labelled it a proof sketch.
- Theorem 2(b) (Draft 4): bound 8T+9n+8m+16 (was +20), with the input/output conventions and the run count written out in the proof.
- Example 9: Odlyzko–Wilf form ⌊K(3/2)^n⌋, K = 1.6222705…, confirmed for 81 terms (the note had it "from memory").

- Version 1.1, §7: the reduction (Theorem 16) written out in full; the note had a sketch with phases and a transfer graph. New in the write-up: Step 2 (no exponent stays bounded), Step 4 (corners recur), and the observation that a first fraction testing exactly one prime makes that exponent bounded, which removes the split transfers and the type-(b) modes from the corner analysis.
- Version 1.1: Proposition 18(b) (generator equal to the product of the three primes) is the note's unit one-consumer case, made unconditional on the number of consumers; Corollary 19 (at most two fractions before the first fraction whose denominator omits a prime, in particular at most three fractions) is new.
- Version 1.1: Theorem 14 proved for every round ((n+1,1,2) → (4n+1,1,2) in 5n steps); the note had checked 8 rounds. Its fraction 162/225 is never used and is dropped.

## Checks
- Proofs of Lemma 1, Theorem 4, Corollary 5, Theorem 6 re-derived by hand for this paper.
- `code/check_theorems.py` (new, independent): 0 violations of Lemma 1, Theorem 4 (every prefix) and Corollary 5 on 2,962 computations; Theorem 6 on 400 games × 12 classes: 1,224 fast, 3,576 slow, 0 in between, 0 games with two slopes.
- `code/examples.c` (new): Example 9 (45 terms, 1.5·10^9 steps), Example 10 (38 terms), 453,762 runs and longest run 151,303 in the first 10^6 steps.
- Reruns: `ptime.py 2000`, `ptime2.py` (600 random machines), `exhaust.py`, `compile.py` (1,766,065 steps from 2^27 to 2 recomputed separately).
- Census rerun (all nine rows, random rows with seed 1): 0,0,0,0,0,0,0,6,26 games not seen periodic; the notes' run (unrecorded seed) had 3 and 5 in the 4-prime rows with 4 and 5 fractions. Paper reports the rerun and states the difference.
- `lowest.py` rerun with the notes' arguments (`1200`, `games`, `growth 150`; seeded): output identical to the notes' files.
- Lean (`../lean/`): every result formalised (Lemma 1, Theorems 2, 4, 6, 8, Corollary 5), no sorry, standard axioms only (`lake env lean Check.lean`), except the running-time claims of Theorems 2(a) and 8 (no cost model in Lean; their formal content is the growth and run-length bounds). Theorem 6 includes the same-sequence clause; stage changes bounded by 2^m-1 via an interleaving argument instead of Corollary 5. Differences between formal and printed statements are listed in the paper's "Machine-checked proofs" paragraph.

- Version 1.1: `code/check_primes.py` (new, independent): all checks pass (see `check_primes.out`); `freegen.py` reruns reproduce 1,240,029 and 1,673,055 games with no undecided case; `modes3b.py` rerun printing all patterns: the two cyclic patterns never occur (800,000 and 400,000 samples). The note's figure of 240,000 games for `modecycle.py` had no saved output; rerun here (4, 6, 8, 10 fractions × 60,000, seed 1, `modecycle.out`): 0 Lemma 15 failures, 0 transfer cycles among 38,339 games with all three modes defined. The note's "25 of 27 sign patterns" was not reproduced and is not used.
- Lean (version 1.1): Theorem 14 in full and the core of Lemma 15 (`KeptThree.lean`, `OneMode.lean`); Theorems 13 and 16, Proposition 18 and Corollary 19 are not formalised.

## Prior-work search
- Conway 1972 and 1987: the model. Kurtz–Simon 2007 (TAMC, LNCS 4484) and Endrullis–Grabmayer–Hendriks 2009 (CADE-22, arXiv:0903.4366): Π⁰₂-completeness; about decidability, not cost.
- Minsky 1967: two-number tape encoding behind Theorem 2(b) (not new in substance). Schroeppel 1972 (MIT AI Memo 257), Petersen 2015 (arXiv:1501.02212): efficiency of counter machines; not run counting.
- Monks 2002 (DMTCS 5): 3x+1 as a Conway-type map via FRACTRAN.
- bbchallenge FRACTRAN wiki (BBf): enumeration of small programs, halting and step counts; nearest work, no run counting.
- Reinhardt 2008 (ENTCS 223): one inhibitor arc decidable; cited for comparison with the three-prime conjecture.
- Odlyzko–Wilf 1991; Mahler 1968: the 3/2 sequences of Examples 9 and 10.
- Version 1.1: bbchallenge FRACTRAN wiki (lowest terms only, programs classified by size, not by number of primes); Kurtz–Simon and Endrullis–Grabmayer–Hendriks (hardness, no prime-count threshold); Reinhardt 2008 (reachability, not periodicity). No statement about periodicity of FRACTRAN by number of primes found (December 2026); not evidence of novelty.
- Searches for run counting / exhaustive application / step-versus-run bounds in FRACTRAN or Conway maps found nothing (December 2026). Theorems 4 and 6 and Corollary 5 are new as far as found.
