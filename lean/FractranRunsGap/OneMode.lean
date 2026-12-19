import Mathlib

/-!
# One small exponent holds one mode (lowest terms)

A lowest-terms game seen through one prime `c`, all other exponents being large: fraction `i`
either tests `c` with threshold `t i > 0` (and then lowers `c` by `t i`) or does not test it
(`t i = 0`, and then raises `c` by `a i`).  FRACTRAN's order: the first fraction with
`t i ≤ w` is used.

`same_word`: if the computation from `u + δ` never goes below `δ`, then the computations from
`u` and from `u + δ` use the same fractions for ever and stay `δ` apart.  Applied with
`u + δ` the minimum of a cycle and `u` the smallest point of any cycle, this is the paper's
lemma "one mode": all cycles are translates of one another and have the same word.
-/

namespace FractranRunsGap

namespace OneMode

open Classical

variable {m : ℕ} (t a : Fin m → ℕ)

/-- The fraction used at `w`, if any. -/
noncomputable def pick (w : ℕ) : Option (Fin m) :=
  if h : ∃ i, t i ≤ w then some (Fin.find (fun i => t i ≤ w) h) else none

/-- One step (a halted state stays put). -/
noncomputable def next (w : ℕ) : ℕ :=
  match pick t w with
  | none => w
  | some i => if t i = 0 then w + a i else w - t i

noncomputable def orbit (w : ℕ) : ℕ → ℕ
  | 0 => w
  | n + 1 => next t a (orbit w n)

theorem pick_spec {w : ℕ} {i : Fin m} (h : pick t w = some i) :
    t i ≤ w ∧ ∀ j < i, w < t j := by
  unfold pick at h
  split_ifs at h with hex
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨Fin.find_spec hex, fun j hj => lt_of_not_ge (Fin.find_min hex hj)⟩

theorem pick_none {w : ℕ} (h : pick t w = none) : ∀ i, w < t i := by
  unfold pick at h
  split_ifs at h with hex
  push Not at hex
  exact hex

theorem pick_of {w : ℕ} {i : Fin m} (hi : t i ≤ w) (hmin : ∀ j < i, w < t j) :
    pick t w = some i := by
  have hex : ∃ i, t i ≤ w := ⟨i, hi⟩
  unfold pick
  split_ifs
  congr 1
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    exact Fin.find_min hex hlt hi
  · by_contra hlt
    push Not at hlt
    exact absurd (Fin.find_spec hex) (not_le.2 (hmin _ hlt))

/-- One step of the induction: if the upper point does not go below `δ`, both points make the
same move. -/
theorem step_same (u δ : ℕ) (hlow : δ ≤ next t a (u + δ)) :
    next t a (u + δ) = next t a u + δ ∧ pick t (u + δ) = pick t u := by
  cases hp : pick t (u + δ) with
  | none =>
    have hn := pick_none t hp
    have hu : pick t u = none := by
      unfold pick; split_ifs with hex
      · obtain ⟨i, hi⟩ := hex; have := hn i; omega
      · rfl
    simp [next, hp, hu]
  | some j =>
    obtain ⟨hj, hmin⟩ := pick_spec t hp
    by_cases hju : t j ≤ u
    · have hu : pick t u = some j := pick_of t hju (fun k hk => by have := hmin k hk; omega)
      refine ⟨?_, hu.symm⟩
      simp only [next, hp, hu]
      split_ifs <;> omega
    · exfalso
      have hpos : t j ≠ 0 := by omega
      simp only [next, hp, hpos, ↓reduceIte] at hlow
      omega

theorem same_word (u δ : ℕ) (h : ∀ n, δ ≤ orbit t a (u + δ) n) :
    ∀ n, orbit t a (u + δ) n = orbit t a u n + δ ∧
      pick t (orbit t a (u + δ) n) = pick t (orbit t a u n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    have := (step_same t a u δ (h 1)).2
    simpa [orbit] using this
  | succ n ih =>
    have e : orbit t a (u + δ) (n + 1) = orbit t a u (n + 1) + δ := by
      simp only [orbit]
      rw [ih.1]
      exact (step_same t a _ δ (by have := h (n + 1); simp only [orbit, ih.1] at this; exact this)).1
    refine ⟨e, ?_⟩
    rw [e]
    have h2 := h (n + 2)
    rw [show orbit t a (u + δ) (n + 2) = next t a (orbit t a (u + δ) (n + 1)) from rfl, e] at h2
    exact (step_same t a _ δ h2).2

end OneMode

end FractranRunsGap
