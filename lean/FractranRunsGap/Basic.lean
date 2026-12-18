import Mathlib

/-!
# FRACTRAN games, computations, runs

A game on `d` primes with `m` fractions: fraction `i` has denominator exponent vector `b i`
and numerator exponent vector `a i`. It applies at `v` when `b i ≤ v` coordinatewise.
FRACTRAN's order: at each step the first applicable fraction is used.
-/

namespace FractranRunsGap

structure Game (d m : ℕ) where
  b : Fin m → Fin d → ℕ
  a : Fin m → Fin d → ℕ

variable {d m : ℕ}

/-- Fraction `i` applies at the exponent vector `v`. -/
def Game.Applies (G : Game d m) (i : Fin m) (v : Fin d → ℕ) : Prop := ∀ p, G.b i p ≤ v p

/-- Lowest terms: no prime is both in a denominator and in the numerator of the same fraction. -/
def Game.LowestTerms (G : Game d m) : Prop := ∀ i p, G.b i p = 0 ∨ G.a i p = 0

/-- A computation of `N` steps in FRACTRAN's order: `v t` is the state at time `t`, `c t` the
fraction used at step `t`. -/
structure Computation (G : Game d m) (N : ℕ) where
  v : ℕ → Fin d → ℕ
  c : ℕ → Fin m
  applies : ∀ t < N, G.Applies (c t) (v t)
  first : ∀ t < N, ∀ j < c t, ¬ G.Applies j (v t)
  next : ∀ t < N, ∀ p, v (t + 1) p + G.b (c t) p = v t p + G.a (c t) p

variable (c : ℕ → Fin m) (i : Fin m)

/-- Length of the run of fraction `i` that ends with step `t - 1` (zero if step `t - 1` does not
use `i`). -/
def runLen : ℕ → ℕ
  | 0 => 0
  | s + 1 => if c s = i then runLen s + 1 else 0

/-- Number of steps before time `t` that use fraction `i`. -/
def cnt : ℕ → ℕ
  | 0 => 0
  | s + 1 => cnt s + if c s = i then 1 else 0

/-- Number of runs of fraction `i` that start before time `t`. -/
def runs : ℕ → ℕ
  | 0 => 0
  | s + 1 => runs s + if c s = i ∧ runLen c i s = 0 then 1 else 0

/-- Number of steps before time `t` that use a fraction earlier than `i`. -/
def below : ℕ → ℕ
  | 0 => 0
  | s + 1 => below s + if c s < i then 1 else 0

/-- Total number of runs before time `t`. -/
def totalRuns (t : ℕ) : ℕ := ∑ j : Fin m, runs c j t

end FractranRunsGap
