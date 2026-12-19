import FractranRunsGap.Exec

/-!
# Three primes with kept primes: a game that is not periodic

The game `450/100, 12/90, 10` on the primes `2, 3, 5` (exponent vectors `(x, y, z)`), started
at `2`.  From `(n+1, 1, 2)` it reaches `(4n+1, 1, 2)` in `5n` steps, the first `n` of them a run
of the first fraction; so the runs of the first fraction have lengths `6 · 4^k` and the
sequence of fractions is not eventually periodic (paper, Theorem "three primes with a kept prime").
-/

namespace FractranRunsGap

namespace KeptThree

/-- `450/100`, `12/90`, `10` as denominator and numerator exponent vectors on `2, 3, 5`. -/
def G : Game 3 3 where
  b := ![![2, 0, 2], ![1, 2, 1], ![0, 0, 0]]
  a := ![![1, 2, 2], ![2, 1, 0], ![1, 0, 1]]

/-- The fraction used at `(x, y, z)`. -/
def sel (x y z : ℕ) : Fin 3 :=
  if 2 ≤ x ∧ 2 ≤ z then 0 else if 1 ≤ x ∧ 2 ≤ y ∧ 1 ≤ z then 1 else 2

/-- The state after one step from `(x, y, z)`. -/
def nxt (x y z : ℕ) : Fin 3 → ℕ :=
  if 2 ≤ x ∧ 2 ≤ z then ![x - 1, y + 2, z]
  else if 1 ≤ x ∧ 2 ≤ y ∧ 1 ≤ z then ![x + 1, y - 1, z - 1] else ![x + 1, y, z + 1]

theorem applies_iff (i : Fin 3) (x y z : ℕ) :
    G.Applies i ![x, y, z] ↔ G.b i 0 ≤ x ∧ G.b i 1 ≤ y ∧ G.b i 2 ≤ z := by
  unfold Game.Applies
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ p
    fin_cases p
    · exact h0
    · exact h1
    · exact h2

theorem firstApp_xyz (x y z : ℕ) : firstApp G ![x, y, z] = some (sel x y z) := by
  rw [firstApp_eq_some]
  unfold sel
  split_ifs with h1 h2
  · refine ⟨(applies_iff _ _ _ _).2 ?_, ?_⟩
    · simp [G]; omega
    · intro j hj; exact absurd hj (Fin.not_lt_zero j)
  · refine ⟨(applies_iff _ _ _ _).2 ?_, ?_⟩
    · simp [G]; omega
    · intro j hj
      have : j = 0 := by
        rcases j with ⟨j, hj'⟩
        simp [Fin.lt_def] at hj; ext; simp; omega
      subst this
      rw [applies_iff]; simp [G]; omega
  · refine ⟨(applies_iff _ _ _ _).2 ?_, ?_⟩
    · simp [G]
    · intro j hj
      rcases j with ⟨j, hj'⟩
      have hj2 : j < 2 := by simpa [Fin.lt_def] using hj
      interval_cases j
      · rw [show (⟨0, hj'⟩ : Fin 3) = 0 from rfl, applies_iff]; simp [G]; omega
      · rw [show (⟨1, hj'⟩ : Fin 3) = 1 from rfl, applies_iff]; simp [G]; omega

theorem step_xyz (x y z : ℕ) : step G ![x, y, z] = nxt x y z := by
  rw [step_of_some G (firstApp_xyz x y z)]
  funext p
  unfold sel nxt
  split_ifs with h1 h2 <;> fin_cases p <;> simp [G] <;> omega

theorem nxt_A {x y z : ℕ} (h : 2 ≤ x ∧ 2 ≤ z) : nxt x y z = ![x - 1, y + 2, z] := by
  simp [nxt, h]

theorem nxt_B {x y z : ℕ} (h0 : ¬ (2 ≤ x ∧ 2 ≤ z)) (h1 : 1 ≤ x ∧ 2 ≤ y ∧ 1 ≤ z) :
    nxt x y z = ![x + 1, y - 1, z - 1] := by
  unfold nxt; split_ifs; rfl

theorem nxt_C {x y z : ℕ} (h0 : ¬ (2 ≤ x ∧ 2 ≤ z)) (h1 : ¬ (1 ≤ x ∧ 2 ≤ y ∧ 1 ≤ z)) :
    nxt x y z = ![x + 1, y, z + 1] := by
  unfold nxt; split_ifs; rfl

theorem vec_eq {x y z x' y' z' : ℕ} (hx : x = x') (hy : y = y') (hz : z = z') :
    (![x, y, z] : Fin 3 → ℕ) = ![x', y', z'] := by subst hx hy hz; rfl

theorem exec_add (v : Fin 3 → ℕ) (a b : ℕ) : exec G v (a + b) = exec G (exec G v a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, exec_succ, ih, exec_succ]

theorem exec_succ' (v : Fin 3 → ℕ) (k : ℕ) : exec G v (k + 1) = exec G (step G v) k := by
  rw [Nat.add_comm, exec_add]; rfl

theorem exec_two (v : Fin 3 → ℕ) : exec G v 2 = step G (step G v) := rfl

/-- The run of the first fraction: from `(n+1, 1, 2)`, after `j ≤ n` steps the state is
`(n+1-j, 1+2j, 2)`. -/
theorem phase1 (n j : ℕ) (hj : j ≤ n) :
    exec G ![n + 1, 1, 2] j = ![n + 1 - j, 1 + 2 * j, 2] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [exec_succ, ih (by omega), step_xyz, nxt_A (by omega)]
    exact vec_eq (by omega) (by omega) rfl

/-- Alternating `10` and `12/90`: `(x, j+1, 0)` goes to `(x + 2j, 1, 0)` in `2j` steps. -/
theorem phase3 (j x : ℕ) : exec G ![x, j + 1, 0] (2 * j) = ![x + 2 * j, 1, 0] := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, exec_succ', exec_succ', step_xyz,
      nxt_C (by omega) (by omega), step_xyz, nxt_B (by omega) (by omega)]
    rw [show j + 1 + 1 - 1 = j + 1 by omega, show 0 + 1 - 1 = 0 by rfl, ih]
    exact vec_eq (by omega) rfl rfl

/-- One round: `(n+1, 1, 2)` goes to `(4n+1, 1, 2)` in `5n` steps. -/
theorem round (n : ℕ) (hn : 1 ≤ n) : exec G ![n + 1, 1, 2] (5 * n) = ![4 * n + 1, 1, 2] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 : exec G ![m + 1 + 1, 1, 2] (m + 1) = ![1, 2 * m + 3, 2] := by
    rw [phase1 _ _ le_rfl]; exact vec_eq (by omega) (by omega) rfl
  have e2 : exec G ![1, 2 * m + 3, 2] 2 = ![3, 2 * m + 1, 0] := by
    rw [exec_two, step_xyz, nxt_B (by omega) (by omega), step_xyz, nxt_B (by omega) (by omega)]
    exact vec_eq rfl (by omega) rfl
  have e3 : exec G ![3, 2 * m + 1, 0] (2 * (2 * m)) = ![3 + 4 * m, 1, 0] := by
    rw [show 2 * m + 1 = 2 * m + 1 from rfl, phase3]; exact vec_eq (by omega) rfl rfl
  have e4 : exec G ![3 + 4 * m, 1, 0] 2 = ![4 * (m + 1) + 1, 1, 2] := by
    rw [exec_two, step_xyz, nxt_C (by omega) (by omega), step_xyz, nxt_C (by omega) (by omega)]
    exact vec_eq (by omega) rfl rfl
  rw [show 5 * (m + 1) = (m + 1) + 2 + 2 * (2 * m) + 2 by ring, exec_add, exec_add, exec_add,
    e1, e2, e3, e4]

/-- The start `2 = 2^1`. -/
def v2 : Fin 3 → ℕ := ![1, 0, 0]

theorem start10 : exec G v2 10 = ![6 + 1, 1, 2] := by
  have s : ∀ x y z, exec G ![x, y, z] 1 = nxt x y z := fun x y z => step_xyz x y z
  rw [show (10 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by rfl]
  simp only [exec_add, v2]
  repeat (rw [s]; simp only [nxt]; norm_num)

/-- Length of the `k`-th long run of the first fraction, and the time it starts. -/
def len (k : ℕ) : ℕ := 6 * 4 ^ k

def start : ℕ → ℕ
  | 0 => 10
  | k + 1 => start k + 5 * len k

theorem len_pos (k : ℕ) : 1 ≤ len k := by
  have : 0 < len k := by unfold len; positivity
  omega

theorem at_start (k : ℕ) : exec G v2 (start k) = ![len k + 1, 1, 2] := by
  induction k with
  | zero => exact start10
  | succ k ih =>
    rw [start, exec_add, ih, round _ (len_pos k)]
    exact vec_eq (by unfold len; ring) rfl rfl

theorem choice_in_run (k j : ℕ) (hj : j < len k) : choice G v2 (start k + j) = some 0 := by
  unfold choice
  rw [exec_add, at_start, phase1 _ _ hj.le, firstApp_xyz]
  unfold sel; split_ifs <;> first | rfl | (exfalso; omega)

theorem choice_after_run (k : ℕ) : choice G v2 (start k + len k) = some 1 := by
  unfold choice
  have hl := len_pos k
  rw [exec_add, at_start, phase1 _ _ le_rfl, firstApp_xyz]
  unfold sel; split_ifs <;> first | rfl | (exfalso; omega)

/-- The game never halts. -/
theorem never_halts (t : ℕ) : choice G v2 t ≠ none := by
  unfold choice
  intro h
  rw [firstApp_eq_none] at h
  exact h 2 (fun p => by fin_cases p <;> simp [G])

theorem start_ge (k : ℕ) : k ≤ start k := by
  induction k with
  | zero => simp [start]
  | succ k ih => have := len_pos k; simp only [start]; omega

/-- The sequence of fractions is not eventually periodic. -/
theorem not_periodic :
    ¬ ∃ N P : ℕ, 0 < P ∧ ∀ t ≥ N, choice G v2 (t + P) = choice G v2 t := by
  rintro ⟨N, P, hP, hper⟩
  have hlen : P < len (N + P) := by
    have : N + P < 4 ^ (N + P) := Nat.lt_pow_self (by norm_num)
    unfold len; omega
  have hs := start_ge (N + P)
  have h := hper (start (N + P) + (len (N + P) - P)) (by omega)
  rw [show start (N + P) + (len (N + P) - P) + P = start (N + P) + len (N + P) by omega,
    choice_after_run, choice_in_run _ _ (by omega)] at h
  exact absurd (Option.some.inj h) (by decide)

end KeptThree

end FractranRunsGap
