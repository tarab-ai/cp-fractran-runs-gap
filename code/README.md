# Code

Python 3 (standard library only) and C. Outputs are next to the programs.

| file | what it checks | paper |
|---|---|---|
| `check_theorems.py` → `check_theorems.out` | Written for the paper, independent of the other programs. Lemma 1, Theorem 4 at every prefix, Corollary 5 (random lowest-terms games, step by step); Theorem 6 (random games, 12 residue classes, x near 10^4, 10^5, 10^6, run-by-run simulation). Run: `python3 check_theorems.py 3000 400` (about 45 s). | §§2, 4, 8 |
| `examples.c` → `examples.out` | Examples 9 and 10, and the steps-per-run figures after Theorem 4. `cc -O2 -o bin/examples examples.c && bin/examples` (about 11 s). | §§4, 6 |
| `ptime.py` → `ptime.out` | Compiler of Theorem 2(b) (kept primes); random Turing machines; asserts runs ≤ 8T+9n+8m+20 and that both clocks agree. `python3 ptime.py 2000` (about 2 min). | §3 |
| `ptime2.py` → `ptime2.out` | Lowest-terms back end of Theorem 8 (marker doubling), exhaustive clock; also runs the same list in FRACTRAN's order on small inputs. | §5 |
| `lowest.py` → `lowest_main.out`, `lowest_games.out`, `lowest_growth.out` | Earlier check of Lemma 1, Theorems 4 and 6 and Corollary 5 with exponents near 10^40 and 10^60. Rerun: `python3 lowest.py 1200`, `python3 lowest.py games`, `python3 lowest.py growth 150` (seeded; reproduces `notes-outputs/lowest_*.txt`). Imports `ptime.py`. | §8 |
| `exhaust.py` → `exhaust.out` | Example 3: seven kept-prime fractions, 4 runs per Collatz step. | §3 |
| `compile.py` → `compile.out` | Example 11: Conway's 1972 recipe applied to the Collatz map, 23 fractions on 2, 3, 5, 7. | §6 |
| `census.py` → `census_*.out` | Census table of §7. Needs `numpy` and `numba`. Rerun of all nine rows: `python3 census.py D K M all` or `python3 census.py D K M random 400000 1` (seed 1). The notes' outputs (`notes-outputs/census_*.txt`) used an unrecorded seed for the random rows. | §7 |

`ptime.py`, `ptime2.py`, `lowest.py`, `exhaust.py`, `compile.py` and `census.py` were written with the working notes and are reproduced unchanged. All `.out` files are reruns made for this paper; `notes-outputs/` keeps the outputs from the working notes for comparison. `check_theorems.py` and `examples.c` are new.
