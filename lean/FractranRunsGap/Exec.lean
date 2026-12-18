import FractranRunsGap.Theorem4

/-!
# FRACTRAN as a function: the first applicable fraction, steps, runs, halting
-/

namespace FractranRunsGap

open Classical

variable {d m : ℕ} (G : Game d m)

/-- The first fraction that applies at `v`, if any. -/
noncomputable def firstApp (v : Fin d → ℕ) : Option (Fin m) :=
  if h : ∃ i, G.Applies i v then some (Fin.find (fun i => G.Applies i v) h) else none

theorem firstApp_eq_some {v : Fin d → ℕ} {i : Fin m} :
    firstApp G v = some i ↔ G.Applies i v ∧ ∀ j < i, ¬ G.Applies j v := by
  unfold firstApp
  split_ifs with h
  · constructor
    · intro hi
      simp only [Option.some.injEq] at hi
      subst hi
      exact ⟨Fin.find_spec h, fun j hj => Fin.find_min h hj⟩
    · rintro ⟨hi, hmin⟩
      simp only [Option.some.injEq]
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        exact Fin.find_min h hlt hi
      · by_contra hlt
        push Not at hlt
        exact hmin _ hlt (Fin.find_spec h)
  · simp only [reduceCtorEq, false_iff, not_and]
    intro hi; exact absurd ⟨i, hi⟩ h

theorem firstApp_eq_none {v : Fin d → ℕ} : firstApp G v = none ↔ ∀ i, ¬ G.Applies i v := by
  unfold firstApp
  split_ifs with h
  · simp only [reduceCtorEq, false_iff, not_forall, not_not]; exact h
  · simp only [true_iff]; push Not at h; exact h

/-- One step of FRACTRAN (a halted state stays put). -/
noncomputable def step (v : Fin d → ℕ) : Fin d → ℕ :=
  match firstApp G v with
  | none => v
  | some i => fun p => v p - G.b i p + G.a i p

/-- The state after `n` steps from `v0`. -/
noncomputable def exec (v0 : Fin d → ℕ) : ℕ → Fin d → ℕ
  | 0 => v0
  | n + 1 => step G (exec v0 n)

/-- The fraction used at step `n` (`none` once the game has halted). -/
noncomputable def choice (v0 : Fin d → ℕ) (n : ℕ) : Option (Fin m) := firstApp G (exec G v0 n)

/-- Step `t` starts a run. -/
def RunStart (v0 : Fin d → ℕ) (t : ℕ) : Prop :=
  choice G v0 t ≠ none ∧ (t = 0 ∨ choice G v0 t ≠ choice G v0 (t - 1))

/-- The number of runs among the first `n` steps. -/
noncomputable def runsUpTo (v0 : Fin d → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (RunStart G v0)).card

theorem exec_succ (v0 : Fin d → ℕ) (n : ℕ) : exec G v0 (n + 1) = step G (exec G v0 n) := rfl

theorem step_of_some {v : Fin d → ℕ} {i : Fin m} (h : firstApp G v = some i) :
    step G v = fun p => v p - G.b i p + G.a i p := by
  unfold step; rw [h]

theorem runsUpTo_mono (v0 : Fin d → ℕ) {n n' : ℕ} (h : n ≤ n') :
    runsUpTo G v0 n ≤ runsUpTo G v0 n' := by
  unfold runsUpTo
  apply Finset.card_le_card
  intro t; simp only [Finset.mem_filter, Finset.mem_range]
  intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

end FractranRunsGap
