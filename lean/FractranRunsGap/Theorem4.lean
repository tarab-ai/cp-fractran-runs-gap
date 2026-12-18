import FractranRunsGap.Lemma1

/-!
# Theorem 4: steps are paid for by runs (lowest terms, FRACTRAN's order)

For a lowest-terms game with all denominator exponents `≤ Θ`, all numerator exponents `≤ C`
(`C ≥ 1`), `K = Θ + C - 1`, and a start with all exponents `≤ x`: a computation of `N` steps
with `R` runs, whose last run is not a run of a whole number longer than `Θ`, satisfies
`N ≤ (1 + C)^(m - 1) * (m * x + K * R)`.
-/

namespace FractranRunsGap

variable {d m : ℕ} {G : Game d m} {N : ℕ}

/-- Steps before time `t` that use a fraction with index `< k`. -/
def cntLt (c : ℕ → Fin m) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => cntLt c k s + if (c s).val < k then 1 else 0

theorem below_eq_cntLt (c : ℕ → Fin m) (i : Fin m) : ∀ t, below c i t = cntLt c i.val t := by
  intro t
  induction t with
  | zero => rfl
  | succ s ih =>
    simp only [below, cntLt, ih]
    congr 1

theorem cntLt_succ (c : ℕ → Fin m) (k : ℕ) (hk : k < m) :
    ∀ t, cntLt c (k + 1) t = cntLt c k t + cnt c ⟨k, hk⟩ t := by
  intro t
  induction t with
  | zero => rfl
  | succ s ih =>
    simp only [cntLt, cnt, ih]
    have : c s = ⟨k, hk⟩ ↔ (c s).val = k := by rw [Fin.ext_iff]
    by_cases h1 : (c s).val < k
    · have h2 : (c s).val < k + 1 := by omega
      have h3 : ¬ c s = ⟨k, hk⟩ := by rw [this]; omega
      simp [h1, h2, h3]; omega
    · by_cases h4 : (c s).val = k
      · have h2 : (c s).val < k + 1 := by omega
        have h3 : c s = ⟨k, hk⟩ := by rw [this]; exact h4
        simp [h1, h2, h3]; omega
      · have h2 : ¬ (c s).val < k + 1 := by omega
        have h3 : ¬ c s = ⟨k, hk⟩ := by rw [this]; exact h4
        simp [h1, h2, h3]

theorem cntLt_zero (c : ℕ → Fin m) : ∀ t, cntLt c 0 t = 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ s ih => simp [cntLt, ih]

theorem cntLt_all (c : ℕ → Fin m) : ∀ t, cntLt c m t = t := by
  intro t
  induction t with
  | zero => rfl
  | succ s ih => simp [cntLt, ih, (c s).isLt]

/-- The per-fraction bound for a fraction with a nonzero denominator:
`N_i ≤ x + K R_i + C N_{<i}`. -/
theorem fraction_bound (Cmp : Computation G N) (hlow : G.LowestTerms)
    {Θ C x : ℕ} (hΘ : ∀ j p, G.b j p ≤ Θ) (hC : ∀ j p, G.a j p ≤ C)
    (hx : ∀ p, Cmp.v 0 p ≤ x) (i : Fin m) (hi : ∃ q, G.b i q ≠ 0) :
    cnt Cmp.c i N ≤ x + (Θ + C - 1) * runs Cmp.c i N + C * below Cmp.c i N := by
  set K := Θ + C - 1 with hK
  -- the potential, in ℤ
  let Ψ : ℕ → ℤ := fun t => (cnt Cmp.c i t : ℤ) - C * (below Cmp.c i t) - K * (runs Cmp.c i t)
  let f : ℕ → ℤ := fun t => if runLen Cmp.c i t = 0 then 1 else 0
  have key : ∀ t ≤ N, Ψ t ≤ x ∧
      (G.Applies i (Cmp.v t) → ∃ p, G.b i p ≠ 0 ∧ Ψ t + Cmp.v t p ≤ x + K * f t) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨by simp [Ψ, cnt, below, runs], fun _ => ?_⟩
      obtain ⟨q, hq⟩ := hi
      refine ⟨q, hq, ?_⟩
      have := hx q
      simp only [Ψ, f, cnt, below, runs, runLen]
      push_cast; omega
    | succ t ih =>
      intro htN
      have ht : t < N := htN
      obtain ⟨hG, hA⟩ := ih (Nat.le_of_lt ht)
      have hnext := Cmp.next t ht
      have happ := Cmp.applies t ht
      have hfirst := Cmp.first t ht
      -- the recursions at `t + 1`
      have ecnt : cnt Cmp.c i (t + 1) = cnt Cmp.c i t + if Cmp.c t = i then 1 else 0 := rfl
      have ebel : below Cmp.c i (t + 1) = below Cmp.c i t + if Cmp.c t < i then 1 else 0 := rfl
      have eruns : runs Cmp.c i (t + 1) = runs Cmp.c i t +
          if Cmp.c t = i ∧ runLen Cmp.c i t = 0 then 1 else 0 := rfl
      have elen : runLen Cmp.c i (t + 1) = if Cmp.c t = i then runLen Cmp.c i t + 1 else 0 := rfl
      have hK0 : (0 : ℤ) ≤ K := by positivity
      have hC0 : (0 : ℤ) ≤ C := by positivity
      -- the three kinds of step
      by_cases hci : Cmp.c t = i
      · have hlt : ¬ Cmp.c t < i := by rw [hci]; exact lt_irrefl _
        have e1 : cnt Cmp.c i (t + 1) = cnt Cmp.c i t + 1 := by rw [ecnt, if_pos hci]
        have e2 : below Cmp.c i (t + 1) = below Cmp.c i t := by rw [ebel, if_neg hlt, Nat.add_zero]
        have e4 : runLen Cmp.c i (t + 1) = runLen Cmp.c i t + 1 := by rw [elen, if_pos hci]
        have hAi : G.Applies i (Cmp.v t) := hci ▸ happ
        obtain ⟨p, hp, hle⟩ := hA hAi
        have hbp : 1 ≤ G.b i p := Nat.one_le_iff_ne_zero.mpr hp
        have hap : G.a i p = 0 := (hlow i p).resolve_left hp
        have hn := hnext p
        rw [hci, hap] at hn
        have hn' : ((Cmp.v (t + 1) p : ℕ) : ℤ) + 1 ≤ Cmp.v t p := by
          have : Cmp.v (t + 1) p + 1 ≤ Cmp.v t p := by omega
          exact_mod_cast this
        have hvp : (1 : ℤ) ≤ Cmp.v t p := by
          have := hAi p; have : 1 ≤ Cmp.v t p := by omega
          exact_mod_cast this
        by_cases hr : runLen Cmp.c i t = 0
        · have e3 : runs Cmp.c i (t + 1) = runs Cmp.c i t + 1 := by
            rw [eruns, if_pos ⟨hci, hr⟩]
          have hf : f t = 1 := by simp [f, hr]
          have hf1 : f (t + 1) = 0 := by simp [f, e4]
          have hP : Ψ (t + 1) = Ψ t + 1 - K := by
            simp only [Ψ]; rw [e1, e2, e3]; push_cast; ring
          rw [hf] at hle
          refine ⟨by linarith, fun _ => ⟨p, hp, ?_⟩⟩
          rw [hP, hf1]; linarith
        · have e3 : runs Cmp.c i (t + 1) = runs Cmp.c i t := by
            rw [eruns, if_neg (fun h => hr h.2), Nat.add_zero]
          have hf : f t = 0 := by simp [f, hr]
          have hf1 : f (t + 1) = 0 := by simp [f, e4]
          have hP : Ψ (t + 1) = Ψ t + 1 := by
            simp only [Ψ]; rw [e1, e2, e3]; push_cast; ring
          rw [hf] at hle
          refine ⟨by linarith, fun _ => ⟨p, hp, ?_⟩⟩
          rw [hP, hf1]; linarith
      · have e1 : cnt Cmp.c i (t + 1) = cnt Cmp.c i t := by rw [ecnt, if_neg hci, Nat.add_zero]
        have e3 : runs Cmp.c i (t + 1) = runs Cmp.c i t := by
          rw [eruns, if_neg (fun h => hci h.1), Nat.add_zero]
        have e4 : runLen Cmp.c i (t + 1) = 0 := by rw [elen, if_neg hci]
        have hf1 : f (t + 1) = 1 := by simp [f, e4]
        have hPle : Ψ (t + 1) ≤ Ψ t := by
          simp only [Ψ]; rw [e1, e3, ebel]; push_cast
          split_ifs <;> push_cast <;> nlinarith
        have hG' : Ψ (t + 1) ≤ x := le_trans hPle hG
        refine ⟨hG', fun hAi1 => ?_⟩
        by_cases hAi : G.Applies i (Cmp.v t)
        · -- step by an earlier fraction inside an episode of `i`
          have hlt : Cmp.c t < i := by
            rcases lt_trichotomy (Cmp.c t) i with h | h | h
            · exact h
            · exact absurd h hci
            · exact absurd hAi (hfirst i h)
          have e2 : below Cmp.c i (t + 1) = below Cmp.c i t + 1 := by rw [ebel, if_pos hlt]
          have hP : Ψ (t + 1) = Ψ t - C := by
            simp only [Ψ]; rw [e1, e2, e3]; push_cast; ring
          obtain ⟨p, hp, hle⟩ := hA hAi
          refine ⟨p, hp, ?_⟩
          have hn := hnext p
          have hap := hC (Cmp.c t) p
          have hv : ((Cmp.v (t + 1) p : ℕ) : ℤ) ≤ Cmp.v t p + C := by
            have : Cmp.v (t + 1) p ≤ Cmp.v t p + C := by omega
            exact_mod_cast this
          have hf : f t ≤ 1 := by simp only [f]; split_ifs <;> norm_num
          rw [hP, hf1]; nlinarith
        · -- a new episode of `i` starts at `t + 1`
          simp only [Game.Applies, not_forall, not_le] at hAi
          obtain ⟨q, hq⟩ := hAi
          have hq0 : G.b i q ≠ 0 := by omega
          refine ⟨q, hq0, ?_⟩
          have hn := hnext q
          have haq := hC (Cmp.c t) q
          have hbq := hΘ i q
          have hvq : Cmp.v (t + 1) q ≤ K := by omega
          have : ((Cmp.v (t + 1) q : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hvq
          rw [hf1]; linarith
  have := (key N le_rfl).1
  simp only [Ψ] at this
  have h2 : ((cnt Cmp.c i N : ℕ) : ℤ) ≤ (x + K * runs Cmp.c i N + C * below Cmp.c i N : ℕ) := by
    push_cast; linarith
  exact_mod_cast h2

/-- The per-fraction bound for a whole number (`b i = 0`), using Lemma 1:
all its runs except a final one are at most `Θ ≤ K` long. -/
theorem whole_bound (Cmp : Computation G N) {Θ C : ℕ} (hΘ : ∀ j p, G.b j p ≤ Θ)
    (hC1 : 1 ≤ C) (i : Fin m) (hi : ∀ q, G.b i q = 0)
    (hlast : runLen Cmp.c i N ≤ Θ) :
    cnt Cmp.c i N ≤ (Θ + C - 1) * runs Cmp.c i N := by
  set K := Θ + C - 1 with hK
  have hΘK : Θ ≤ K := by omega
  have key : ∀ t ≤ N, cnt Cmp.c i t + (if runLen Cmp.c i t = 0 then 0 else K) ≤
      K * runs Cmp.c i t + runLen Cmp.c i t := by
    intro t
    induction t with
    | zero => intro _; simp [cnt, runs, runLen]
    | succ t ih =>
      intro htN
      have ht : t < N := htN
      have ih' := ih (Nat.le_of_lt ht)
      have ecnt : cnt Cmp.c i (t + 1) = cnt Cmp.c i t + if Cmp.c t = i then 1 else 0 := rfl
      have eruns : runs Cmp.c i (t + 1) = runs Cmp.c i t +
          if Cmp.c t = i ∧ runLen Cmp.c i t = 0 then 1 else 0 := rfl
      have elen : runLen Cmp.c i (t + 1) = if Cmp.c t = i then runLen Cmp.c i t + 1 else 0 := rfl
      rw [ecnt, eruns, elen]
      by_cases hci : Cmp.c t = i
      · by_cases hr : runLen Cmp.c i t = 0
        · simp [hci, hr] at ih' ⊢; nlinarith
        · simp [hci, hr] at ih' ⊢; omega
      · simp only [hci, if_false, false_and, add_zero, if_true]
        by_cases hr : runLen Cmp.c i t = 0
        · simp [hr] at ih'; simpa using ih'
        · -- the run of `i` ended because an earlier fraction cut in
          have hAi : G.Applies i (Cmp.v t) := fun p => by rw [hi p]; exact Nat.zero_le _
          have hlt : Cmp.c t < i := by
            rcases lt_trichotomy (Cmp.c t) i with h | h | h
            · exact h
            · exact absurd h hci
            · exact absurd hAi (Cmp.first t ht i h)
          have hL := lemma1 Cmp hΘ ht hlt
          simp [hr] at ih'
          simp
          omega
  have := key N le_rfl
  split_ifs at this <;> omega

/-- **Theorem 4.** -/
theorem theorem4 (Cmp : Computation G N) (hlow : G.LowestTerms)
    {Θ C x : ℕ} (hΘ : ∀ j p, G.b j p ≤ Θ) (hC : ∀ j p, G.a j p ≤ C) (hC1 : 1 ≤ C)
    (hx : ∀ p, Cmp.v 0 p ≤ x)
    (hlast : ∀ i, (∀ q, G.b i q = 0) → runLen Cmp.c i N ≤ Θ) :
    N ≤ (1 + C) ^ (m - 1) * (m * x + (Θ + C - 1) * totalRuns Cmp.c N) := by
  set K := Θ + C - 1 with hK
  -- per-fraction bound in a uniform shape
  have hfr : ∀ i : Fin m, cnt Cmp.c i N ≤ x + K * runs Cmp.c i N + C * cntLt Cmp.c i.val N := by
    intro i
    rw [← below_eq_cntLt]
    by_cases hi : ∃ q, G.b i q ≠ 0
    · exact fraction_bound Cmp hlow hΘ hC hx i hi
    · push_neg at hi
      have h := whole_bound Cmp hΘ hC1 i hi (hlast i hi)
      rw [← hK] at h
      omega
  -- partial sums of runs
  let Rs : ℕ → ℕ := fun k => ∑ j ∈ Finset.range k, if h : j < m then runs Cmp.c ⟨j, h⟩ N else 0
  have main : ∀ k ≤ m, cntLt Cmp.c k N ≤ (1 + C) ^ (k - 1) * (k * x + K * Rs k) := by
    intro k
    induction k with
    | zero => intro _; simp [cntLt_zero]
    | succ k ih =>
      intro hk
      have hkm : k < m := hk
      have ih' := ih (Nat.le_of_lt hkm)
      rw [cntLt_succ Cmp.c k hkm N]
      have hf := hfr ⟨k, hkm⟩
      simp only at hf
      have hRs : Rs (k + 1) = Rs k + runs Cmp.c ⟨k, hkm⟩ N := by
        simp only [Rs, Finset.sum_range_succ, dif_pos hkm]
      rw [hRs]
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0
        simp only [Nat.zero_sub, pow_zero, one_mul, zero_mul, zero_add] at ih' ⊢
        simp [Rs] at ih' ⊢
        nlinarith
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at ih' ⊢
        have hp1 : 1 ≤ (1 + C) ^ k' := Nat.one_le_pow _ _ (by omega)
        have hpow : (1 + C) ^ (k' + 1) = (1 + C) * (1 + C) ^ k' := by ring
        rw [hpow]
        set P := (1 + C) ^ k'
        set A := cntLt Cmp.c (k' + 1) N
        set r := runs Cmp.c ⟨k' + 1, hkm⟩ N
        set Q := Rs (k' + 1)
        have h1 : (1 + C) * A ≤ (1 + C) * (P * ((k' + 1) * x + K * Q)) :=
          Nat.mul_le_mul_left _ ih'
        have h2 : x + K * r ≤ (1 + C) * P * (x + K * r) := by
          have : 1 ≤ (1 + C) * P := Nat.one_le_iff_ne_zero.mpr (by positivity)
          calc x + K * r = 1 * (x + K * r) := by ring
            _ ≤ (1 + C) * P * (x + K * r) := Nat.mul_le_mul_right _ this
        calc A + cnt Cmp.c ⟨k' + 1, hkm⟩ N ≤ A + (x + K * r + C * A) := by omega
          _ = (1 + C) * A + (x + K * r) := by ring
          _ ≤ (1 + C) * (P * ((k' + 1) * x + K * Q)) + (1 + C) * P * (x + K * r) :=
              Nat.add_le_add h1 h2
          _ = (1 + C) * P * ((k' + 1 + 1) * x + K * (Q + r)) := by ring
  have hm := main m le_rfl
  rw [cntLt_all] at hm
  have hR : Rs m = totalRuns Cmp.c N := by
    simp only [Rs, totalRuns]
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < m then runs Cmp.c ⟨j, h⟩ N else 0) m]
    apply Finset.sum_congr rfl
    intro j _
    simp [j.isLt]
  rw [hR] at hm
  exact hm

end FractranRunsGap
