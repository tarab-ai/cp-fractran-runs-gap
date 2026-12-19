# Code

Python 3 (standard library only) and C. Outputs are next to the programs.

| file | what it checks | paper |
|---|---|---|
| `check_theorems.py` → `check_theorems.out` | Written for the paper, independent of the other programs. Lemma 1, Theorem 4 at every prefix, Corollary 5 (random lowest-terms games, step by step); Theorem 6 (random games, 12 residue classes, x near 10^4, 10^5, 10^6, run-by-run simulation). Run: `python3 check_theorems.py 3000 400` (about 45 s). | §§2, 4, 9 |
| `examples.c` → `examples.out` | Examples 9 and 10, and the steps-per-run figures after Theorem 4. `cc -O2 -o bin/examples examples.c && bin/examples` (about 11 s). | §§4, 6 |
| `ptime.py` → `ptime.out` | Compiler of Theorem 2(b) (kept primes); random Turing machines; asserts runs ≤ 8T+9n+8m+20 and that both clocks agree. `python3 ptime.py 2000` (about 2 min). | §3 |
| `ptime2.py` → `ptime2.out` | Lowest-terms back end of Theorem 8 (marker doubling), exhaustive clock; also runs the same list in FRACTRAN's order on small inputs. | §5 |
| `lowest.py` → `lowest_main.out`, `lowest_games.out`, `lowest_growth.out` | Earlier check of Lemma 1, Theorems 4 and 6 and Corollary 5 with exponents near 10^40 and 10^60. Rerun: `python3 lowest.py 1200`, `python3 lowest.py games`, `python3 lowest.py growth 150` (seeded; reproduces `notes-outputs/lowest_*.txt`). Imports `ptime.py`. | §9 |
| `exhaust.py` → `exhaust.out` | Example 3: seven kept-prime fractions, 4 runs per Collatz step. | §3 |
| `compile.py` → `compile.out` | Example 11: Conway's 1972 recipe applied to the Collatz map, 23 fractions on 2, 3, 5, 7. | §6 |
| `census.py` → `census_*.out` | Census table of §8. Needs `numpy` and `numba`. Rerun of all nine rows: `python3 census.py D K M all` or `python3 census.py D K M random 400000 1` (seed 1). The notes' outputs (`notes-outputs/census_*.txt`) used an unrecorded seed for the random rows. | §8 |
| `check_primes.py` → `check_primes.out` | Version 1.1, independent of the programs below, standard library only. Theorem 14 (run lengths 6·4^k, the round (n+1,1,2) → (4n+1,1,2) in 5n steps, 162/225 never used), Lemma 15, Theorem 13 (random two-prime kept-prime games), hill-climbing for a counterexample to Conjecture 17, Corollary 19 on random games. `python3 check_primes.py` (about 10 min). | §§7, 9 |
| `freegen.py` → `freegen_3_3_3.out`, `freegen_4_2_3.out` | Consumer–generator games, all with the given sizes, five starts each, tail-period test. Needs `numpy` and `numba`. `python3 freegen.py 3 3 3 all` (about 6 min), `python3 freegen.py 4 2 3 all` (about 10 min). The notes' random runs: `notes-outputs/freegen_*r.txt`. | §§7, 9 |
| `modes3b.py` → `modes3b_3.out`, `modes3b_5.out` | Sign patterns of the six drifts, consumers with real requirements, generator (1,1,1). `python3 modes3b.py 3 800000`, `python3 modes3b.py 5 400000` (seconds; numba). Printing changed from the 40 commonest patterns to all of them. | §7 |
| `modes3c.py`, `modes3d.py`, `modes3e.py` | Candidate orderings for Conjecture 17 that fail (smallest requirement, generator uses per consumer, monotone consumption, cycle products). numba. | §7 |
| `kept3.py` | Random search for kept-prime games that are not periodic; found the game of Theorem 14. numba. | §7 |
| `modecycle.py` → `modecycle.out` | General random lowest-terms games on three primes: Lemma 15 and absence of transfer cycles among the modes. `for k in 4 6 8 10; do python3 modecycle.py $k 4 60000 1; done` (about 1 min). | §9 |

`ptime.py`, `ptime2.py`, `lowest.py`, `exhaust.py`, `compile.py` and `census.py` were written with the working notes and are reproduced unchanged. All `.out` files are reruns made for this paper; `notes-outputs/` keeps the outputs from the working notes for comparison. `check_theorems.py` and `examples.c` are new. Version 1.1 adds `check_primes.py` (new) and the working notes' programs `freegen.py`, `modes3b.py` (printing of all patterns), `modes3c.py`, `modes3d.py`, `modes3e.py`, `kept3.py`, `modecycle.py` (unchanged otherwise).
