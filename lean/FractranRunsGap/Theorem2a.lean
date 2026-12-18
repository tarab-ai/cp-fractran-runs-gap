import FractranRunsGap.Exhaust

/-!
# Theorem 2(a): runs can be computed fast

A run of fraction `i` from `v` moves along `v + t (a_i - b_i)`.  After `Θ` steps no earlier
fraction can cut in, so the length of a run is found by at most `Θ` single steps and one
division; and each finished run multiplies the largest entry by at most `1 + C`
(plus `Θ C`).
-/

namespace FractranRunsGap

open Classical Finset

variable {d m : ℕ} {G : Game d m} {Θ C : ℕ}

theorem applyN_add_mul {i : Fin m} {v : Fin d → ℕ} :
    ∀ t, (∀ t' < t, G.Applies i (applyN G i v t')) →
      ∀ p, applyN G i v t p + t * G.b i p = v p + t * G.a i p := by
  intro t
  induction t with
  | zero => intro _ p; simp [applyN]
  | succ t ih =>
    intro h p
    have h1 := ih (fun t' ht' => h t' (by omega)) p
    have h2 := h t (by omega) p
    simp only [applyN]
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

/-- Whether fraction `i` still applies after `t` uses is a linear condition in `t`: the first
`t` at which it fails is found by one division per prime. -/
theorem applies_applyN_iff {i : Fin m} {v : Fin d → ℕ} {t : ℕ}
    (h : ∀ t' < t, G.Applies i (applyN G i v t')) :
    G.Applies i (applyN G i v t) ↔ ∀ p, (t + 1) * G.b i p ≤ v p + t * G.a i p := by
  have e := applyN_add_mul t h
  constructor
  · intro ha p; have := ha p; have := e p; rw [Nat.succ_mul]; omega
  · intro hp p; have h3 := hp p; have h4 := e p; rw [Nat.succ_mul] at h3; omega

variable (hΘ : ∀ j p, G.b j p ≤ Θ) (hC : ∀ j p, G.a j p ≤ C)

include hΘ in
/-- After `Θ` uses of fraction `i` no earlier fraction can cut in. -/
theorem no_cut_after {i : Fin m} {v : Fin d → ℕ}
    (hrun : firstApp G (applyN G i v Θ) = some i) (hΘ0 : ∀ t' < Θ, G.Applies i (applyN G i v t')) :
    ∀ t, Θ ≤ t → (∀ t' ≤ t, G.Applies i (applyN G i v t')) →
      firstApp G (applyN G i v t) = some i := by
  intro t ht hap
  rw [firstApp_eq_some] at hrun ⊢
  refine ⟨hap t le_rfl, fun j hj hja => ?_⟩
  apply hrun.2 j hj
  intro p
  have eΘ := applyN_add_mul Θ hΘ0 p
  have et := applyN_add_mul t (fun t' ht' => hap t' ht'.le) p
  have hb := hja p
  have hbj := hΘ j p
  rcases le_or_gt (G.a i p) (G.b i p) with hab | hab
  · -- this prime does not grow: its exponent at time `Θ` is at least that at time `t`
    have : t * G.a i p + Θ * G.b i p ≤ Θ * G.a i p + t * G.b i p := by
      have h1 : (t - Θ) * G.a i p ≤ (t - Θ) * G.b i p := Nat.mul_le_mul_left _ hab
      have h2 : t = Θ + (t - Θ) := by omega
      rw [h2, Nat.add_mul, Nat.add_mul]; omega
    nlinarith
  · -- this prime grows: after `Θ` uses its exponent is at least `Θ`
    have : Θ * G.b i p + Θ ≤ Θ * G.a i p := by
      have := Nat.mul_le_mul_left Θ hab; rw [Nat.mul_succ] at this; exact this
    omega

include hΘ hC in
/-- **Theorem 2(a), one run.** A run of fraction `i` from `v` that ends after `k` steps leaves
every entry at most `(1 + C) B + Θ C` when every entry of `v` is at most `B`. -/
theorem run_growth {v : Fin d → ℕ} {B : ℕ} (hB : ∀ p, v p ≤ B) {i : Fin m} {k : ℕ}
    (hrun : ∀ t < k, choice G v t = some i) (hend : choice G v k ≠ some i) :
    ∀ p, exec G v k p ≤ (1 + C) * B + Θ * C := by
  have hap := exec_eq_applyN hrun
  have happ : ∀ t < k, G.Applies i (applyN G i v t) := by
    intro t ht; have := hrun t ht; unfold choice at this; rw [hap t ht.le] at this
    exact ((firstApp_eq_some G).1 this).1
  have hgrow : ∀ p, exec G v k p ≤ B + k * C := by
    intro p; rw [hap k le_rfl]
    have := applyN_add_mul k happ p
    have := Nat.mul_le_mul_left k (hC i p)
    have := hB p
    omega
  -- either the run is short, or it ends because `i` stops applying, and then `k ≤ B`
  have hk : k ≤ Θ ∨ k ≤ B := by
    by_contra hcon
    push Not at hcon
    have hfail : ¬ G.Applies i (applyN G i v k) := by
      intro hi
      have := no_cut_after hΘ (i := i) (v := v)
        (by have := hrun Θ (by omega); unfold choice at this; rwa [hap Θ (by omega)] at this)
        (fun t' ht' => happ t' (by omega)) k (by omega)
        (fun t' ht' => by rcases Nat.lt_or_ge t' k with h | h
                          · exact happ t' h
                          · rw [show t' = k by omega]; exact hi)
      apply hend; unfold choice; rw [hap k le_rfl]; exact this
    rw [applies_applyN_iff happ] at hfail
    push Not at hfail
    obtain ⟨q, hq⟩ := hfail
    have h0 := happ (k - 1) (by omega)
    rw [applies_applyN_iff (fun t' ht' => happ t' (by omega))] at h0
    have h0q := h0 q
    rw [show k - 1 + 1 = k by omega] at h0q
    -- from `k b ≤ v + (k-1) a` and `v + k a < (k+1) b`: `a < b`, hence `k ≤ v`
    have hab : G.a i q < G.b i q := by
      by_contra hab; push Not at hab
      have := Nat.mul_le_mul_left (k - 1) hab
      have e : k * G.a i q = (k - 1) * G.a i q + G.a i q := by
        rw [show k = k - 1 + 1 by omega, Nat.succ_mul]; simp
      have e2 : (k + 1) * G.b i q = k * G.b i q + G.b i q := Nat.succ_mul _ _
      omega
    have : k ≤ v q := by
      have e : k * G.b i q = (k - 1) * G.b i q + G.b i q := by
        rw [show k = k - 1 + 1 by omega, Nat.succ_mul]; simp
      have := Nat.mul_le_mul_left (k - 1) (Nat.succ_le_of_lt hab)
      rw [Nat.mul_succ] at this
      omega
    have := hB q; omega
  intro p
  have := hgrow p
  rcases hk with hk | hk
  · have := Nat.mul_le_mul_right C hk; nlinarith
  · have := Nat.mul_le_mul_right C hk; nlinarith

include hΘ hC in
/-- **Theorem 2(a), many runs.** If every entry of `v` is at most `B`, then at the end of any
run (at a time `n` where the fraction changes or the game has halted), every entry is at most
`(1 + C)^R (B + Θ)`, where `R` is the number of runs so far. -/
theorem runs_growth : ∀ (n : ℕ) (v : Fin d → ℕ) (B : ℕ), (∀ p, v p ≤ B) →
    (n = 0 ∨ choice G v n ≠ choice G v (n - 1)) →
    ∀ p, exec G v n p ≤ (1 + C) ^ runsUpTo G v n * (B + Θ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v B hB hbd p
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [exec, runsUpTo]; have := hB p; omega
  rcases hc : choice G v 0 with _ | i
  · -- halted from the start
    have hfix : ∀ t, exec G v t = v := by
      intro t; induction t with
      | zero => rfl
      | succ t ih' => rw [exec_succ, ih']; unfold step; unfold choice at hc; rw [exec] at hc; rw [hc]
    rw [hfix]; have := hB p
    calc v p ≤ 1 * (B + Θ) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
  have hbd' : choice G v n ≠ choice G v (n - 1) := hbd.resolve_left (by omega)
  have hex : ∃ k, 0 < k ∧ choice G v k ≠ some i := by
    by_contra hno; push Not at hno
    have h2 : choice G v (n - 1) = some i := by
      rcases Nat.eq_zero_or_pos (n - 1) with h | h
      · rw [h]; exact hc
      · exact hno _ h
    exact hbd' ((hno n hn).trans h2.symm)
  set k := Nat.find hex with hkdef
  have hk := Nat.find_spec hex
  have hall : ∀ j < k, choice G v j = some i := by
    intro j hj; rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact hc
    · by_contra hcn; exact Nat.find_min hex hj ⟨hj0, hcn⟩
  have hkn : k ≤ n := by
    by_contra hkn; push Not at hkn
    exact hbd' ((hall n hkn).trans (hall (n - 1) (by omega)).symm)
  have hv1 := run_growth hΘ hC hB hall hk.2
  have ih1 := ih (n - k) (by omega) (exec G v k) ((1 + C) * B + Θ * C) hv1
    (by
      rcases Nat.eq_zero_or_pos (n - k) with h | h
      · exact Or.inl h
      · right
        rw [← choice_add, ← choice_add, Nat.add_sub_cancel' hkn,
          show k + (n - k - 1) = n - 1 by omega]
        exact hbd') p
  rw [← exec_add, Nat.add_sub_cancel' hkn] at ih1
  have h0 : RunStart G v k ↔ RunStart G (exec G v k) 0 := by
    unfold RunStart
    rw [← choice_add, Nat.add_zero]
    constructor
    · rintro ⟨a, -⟩; exact ⟨a, Or.inl rfl⟩
    · rintro ⟨a, -⟩
      refine ⟨a, Or.inr ?_⟩
      rw [hall (k - 1) (by omega)]; exact hk.2
  have hseq := runSeq_append h0 (n - k)
  rw [Nat.add_sub_cancel' hkn, runSeq_const k hk.1 hall] at hseq
  have hruns : runsUpTo G v n = runsUpTo G (exec G v k) (n - k) + 1 := by
    rw [← runSeq_length, ← runSeq_length, hseq]; simp [Nat.add_comm]
  rw [hruns, pow_succ]
  calc exec G v n p ≤ (1 + C) ^ runsUpTo G (exec G v k) (n - k) * ((1 + C) * B + Θ * C + Θ) := ih1
    _ = _ := by ring

/-- A use count `k` after which fraction `i` fails, while it applied just before, is at most
the exponent of some prime that `i` lowers. -/
theorem len_le_of_fail {i : Fin m} {v : Fin d → ℕ} {k : ℕ} (hk : 0 < k)
    (happ : ∀ t < k, G.Applies i (applyN G i v t)) (hfail : ¬ G.Applies i (applyN G i v k)) :
    ∃ q, k ≤ v q := by
  rw [applies_applyN_iff happ] at hfail
  push Not at hfail
  obtain ⟨q, hq⟩ := hfail
  have h0 := happ (k - 1) (by omega)
  rw [applies_applyN_iff (fun t' ht' => happ t' (by omega))] at h0
  have h0q := h0 q
  rw [show k - 1 + 1 = k by omega] at h0q
  have hab : G.a i q < G.b i q := by
    by_contra hab; push Not at hab
    have := Nat.mul_le_mul_left (k - 1) hab
    have e : k * G.a i q = (k - 1) * G.a i q + G.a i q := by
      rw [show k = k - 1 + 1 by omega, Nat.succ_mul]; simp
    have e2 : (k + 1) * G.b i q = k * G.b i q + G.b i q := Nat.succ_mul _ _
    omega
  refine ⟨q, ?_⟩
  have e : k * G.b i q = (k - 1) * G.b i q + G.b i q := by
    rw [show k = k - 1 + 1 by omega, Nat.succ_mul]; simp
  have := Nat.mul_le_mul_left (k - 1) (Nat.succ_le_of_lt hab)
  rw [Nat.mul_succ] at this
  omega

include hC in
/-- **Theorem 2(a), exhaustive clock.** One step of the exhaustive clock multiplies the largest
entry by at most `1 + C`. -/
theorem exStep_growth {v v' : Fin d → ℕ} {B : ℕ} (hB : ∀ p, v p ≤ B) {i : Fin m}
    (h : ExStep G v i v') : ∀ p, v' p ≤ (1 + C) * B := by
  obtain ⟨-, k, hk0, happ, hfail, rfl⟩ := h
  obtain ⟨q, hq⟩ := len_le_of_fail hk0 happ hfail
  intro p
  have := applyN_add_mul k happ p
  have := Nat.mul_le_mul_left k (hC i p)
  have := Nat.mul_le_mul_right C (hq.trans (hB q))
  have := hB p
  nlinarith

include hC in
theorem exRun_growth {v v' : Fin d → ℕ} {L : List (Fin m)} (h : ExRun G v L v') :
    ∀ B, (∀ p, v p ≤ B) → ∀ p, v' p ≤ (1 + C) ^ L.length * B := by
  induction h with
  | nil v => intro B hB p; simpa using hB p
  | cons hs _ ih =>
    intro B hB p
    have := ih _ (exStep_growth hC hB hs) p
    rw [List.length_cons, pow_succ]; linarith

end FractranRunsGap
