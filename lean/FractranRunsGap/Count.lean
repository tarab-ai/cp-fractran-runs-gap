import FractranRunsGap.Template

/-!
# At most `2^m - 1` long runs

Between two long runs of fraction `i` there is a long run of an earlier fraction.  A labelled
set with this property and `n` labels has fewer than `2^n` elements.
-/

namespace FractranRunsGap

open Classical Finset

/-- A set of times, labelled by `lo, …, lo+n-1`, in which between two equal labels there is a
smaller one, has at most `2^n - 1` elements. -/
theorem sep_card (lab : ℕ → ℕ) : ∀ (n lo : ℕ) (S : Finset ℕ),
    (∀ t ∈ S, lo ≤ lab t ∧ lab t < lo + n) →
    (∀ t1 ∈ S, ∀ t2 ∈ S, t1 < t2 → lab t1 = lab t2 → ∃ u ∈ S, t1 < u ∧ u < t2 ∧ lab u < lab t1) →
    S.card + 1 ≤ 2 ^ n := by
  intro n
  induction n with
  | zero =>
    intro lo S hl _
    have : S = ∅ := by
      ext t; simp only [Finset.notMem_empty, iff_false]
      intro ht; have := hl t ht; omega
    simp [this]
  | succ n ih =>
    intro lo S hl hs
    by_cases h0 : ∃ t0 ∈ S, lab t0 = lo
    · obtain ⟨t0, ht0, hlab0⟩ := h0
      set L := S.filter (· < t0)
      set R := (S.filter (fun t => ¬ t < t0)).filter (t0 < ·)
      have hlabs : ∀ t ∈ S, t ≠ t0 → lo + 1 ≤ lab t := by
        intro t ht hne
        have h1 := (hl t ht).1
        by_contra hc
        have heq : lab t = lo := by omega
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · obtain ⟨u, hu, -, -, hu3⟩ := hs t ht t0 ht0 hlt (by rw [heq, hlab0])
          have := (hl u hu).1; omega
        · obtain ⟨u, hu, -, -, hu3⟩ := hs t0 ht0 t ht hlt (by rw [heq, hlab0])
          have := (hl u hu).1; omega
      have hL : L.card + 1 ≤ 2 ^ n := by
        apply ih (lo + 1) L
        · intro t ht
          simp only [L, Finset.mem_filter] at ht
          have := hlabs t ht.1 (by omega)
          have := (hl t ht.1).2
          omega
        · intro t1 ht1 t2 ht2 h12 he
          simp only [L, Finset.mem_filter] at ht1 ht2
          obtain ⟨u, hu, h1, h2, h3⟩ := hs t1 ht1.1 t2 ht2.1 h12 he
          exact ⟨u, by simp only [L, Finset.mem_filter]; exact ⟨hu, by omega⟩, h1, h2, h3⟩
      have hR : R.card + 1 ≤ 2 ^ n := by
        apply ih (lo + 1) R
        · intro t ht
          simp only [R, Finset.mem_filter] at ht
          have := hlabs t ht.1.1 (by omega)
          have := (hl t ht.1.1).2
          omega
        · intro t1 ht1 t2 ht2 h12 he
          simp only [R, Finset.mem_filter] at ht1 ht2
          obtain ⟨u, hu, h1, h2, h3⟩ := hs t1 ht1.1.1 t2 ht2.1.1 h12 he
          exact ⟨u, by simp only [R, Finset.mem_filter]; exact ⟨⟨hu, by omega⟩, by omega⟩, h1, h2, h3⟩
      have hrest : ((S.filter (fun t => ¬ t < t0)).filter (fun t => ¬ t0 < t)).card ≤ 1 := by
        apply Finset.card_le_one.2
        intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        omega
      have e1 : L.card + (S.filter (fun t => ¬ t < t0)).card = S.card :=
        Finset.card_filter_add_card_filter_not _
      have e2 : R.card + ((S.filter (fun t => ¬ t < t0)).filter (fun t => ¬ t0 < t)).card =
          (S.filter (fun t => ¬ t < t0)).card :=
        Finset.card_filter_add_card_filter_not _
      rw [pow_succ]
      omega
    · push Not at h0
      have := ih (lo + 1) S (by
        intro t ht
        have h1 := hl t ht; have h2 := h0 t ht
        omega) hs
      rw [pow_succ]; omega

variable {d m : ℕ} {G : Game d m} {Θ : ℕ}

theorem valid_traj (hlow : G.LowestTerms) {S0 : Tmpl d} (hv : Valid S0) :
    ∀ t, Valid (traj G Θ S0 t)
  | 0 => hv
  | t + 1 => valid_next hlow (valid_traj hlow hv t)

theorem alpha_const {S0 : Tmpl d} (u : ℕ) : ∀ k,
    (∀ w, u ≤ w → w < u + k → ∀ i, kind G Θ (traj G Θ S0 w) ≠ .long i) →
    (traj G Θ S0 (u + k)).α = (traj G Θ S0 u).α
  | 0, _ => rfl
  | k + 1, h => by
    have ih := alpha_const u k (fun w h1 h2 => h w h1 (by omega))
    show (next G Θ (traj G Θ S0 (u + k))).α = _
    rw [next_alpha_of_not_long (h (u + k) (by omega) (by omega)), ih]

variable (hlow : G.LowestTerms) (hΘ : ∀ j p, G.b j p ≤ Θ)
include hlow hΘ

/-- Between two long runs of `i` there is a long run of an earlier fraction. -/
theorem interleave {S0 : Tmpl d} (hv0 : Valid S0) {t1 t2 : ℕ} (h12 : t1 < t2) {i : Fin m}
    (h1 : kind G Θ (traj G Θ S0 t1) = .long i) (h2 : kind G Θ (traj G Θ S0 t2) = .long i) :
    ∃ u, t1 < u ∧ u < t2 ∧ ∃ j, kind G Θ (traj G Θ S0 u) = .long j ∧ j < i := by
  have hA : ¬ SymApplies G (traj G Θ S0 (t1 + 1)) i := not_apply_after_long hlow h1
  have hB : SymApplies G (traj G Θ S0 t2) i := ((firstSym_eq_some G).1 (kind_long h2).1).1
  have h12' : t1 + 1 < t2 := by
    rcases Nat.lt_or_ge (t1 + 1) t2 with h | h
    · exact h
    · have : t2 = t1 + 1 := by omega
      subst this; exact absurd hB hA
  set U := (Finset.Ico (t1 + 1) t2).filter (fun w => ¬ SymApplies G (traj G Θ S0 w) i)
  have hne : U.Nonempty := ⟨t1 + 1, by simp only [U, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨le_refl _, h12'⟩, hA⟩⟩
  set u := U.max' hne
  have hu : u ∈ U := U.max'_mem hne
  simp only [U, Finset.mem_filter, Finset.mem_Ico] at hu
  have hafter : ∀ w, u < w → w ≤ t2 → SymApplies G (traj G Θ S0 w) i := by
    intro w hw1 hw2
    rcases Nat.lt_or_ge w t2 with hw | hw
    · by_contra hna
      have : w ∈ U := by simp only [U, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, hw⟩, hna⟩
      have := U.le_max' w this
      omega
    · have : w = t2 := by omega
      subst this; exact hB
  have hnu := hu.2
  unfold SymApplies at hnu
  push Not at hnu
  obtain ⟨p, hp0, hplt⟩ := hnu
  have hbp : G.b i p ≠ 0 := by
    have := valid_traj hlow hv0 u p hp0
    intro h0; rw [h0] at hplt; push_cast at hplt; omega
  have hαt2 : (traj G Θ S0 t2).α p ≠ 0 := fun h0 => hbp ((kind_long h2).2.1 p h0)
  have hlong : ∃ w, u ≤ w ∧ w < t2 ∧ ∃ j, kind G Θ (traj G Θ S0 w) = .long j := by
    by_contra hc
    push Not at hc
    have := alpha_const (G := G) (Θ := Θ) (S0 := S0) u (t2 - u)
      (fun w h1 h2 j => hc w h1 (by omega) j)
    rw [show u + (t2 - u) = t2 by omega] at this
    rw [this] at hαt2; exact hαt2 hp0
  obtain ⟨w, hw1, hw2, j, hj⟩ := hlong
  refine ⟨w, by omega, hw2, j, hj, ?_⟩
  have hw' := hafter (w + 1) (by omega) (by omega)
  rcases lt_trichotomy j i with h | h | h
  · exact h
  · subst h; exact absurd hw' (not_apply_after_long hlow hj)
  · exact absurd hw' (not_apply_earlier_after_long hΘ (valid_traj hlow hv0 w) hj h)

def IsLong (k : Kind m) : Prop := ∃ i, k = .long i

def lidx : Kind m → ℕ
  | .long i => i.val
  | _ => 0

omit hlow hΘ in
/-- Number of long runs before symbolic time `t`. -/
noncomputable def nLong (G : Game d m) (Θ : ℕ) (S0 : Tmpl d) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun w => IsLong (kind G Θ (traj G Θ S0 w)))).card

theorem nLong_bound {S0 : Tmpl d} (hv0 : Valid S0) (t : ℕ) : nLong G Θ S0 t + 1 ≤ 2 ^ m := by
  unfold nLong
  apply sep_card (fun w => lidx (kind G Θ (traj G Θ S0 w))) m 0
  · intro w hw
    simp only [Finset.mem_filter] at hw
    obtain ⟨i, hi⟩ := hw.2
    simp only [hi, lidx]; omega
  · intro t1 ht1 t2 ht2 h12 he
    simp only [Finset.mem_filter, Finset.mem_range] at ht1 ht2
    obtain ⟨i, hi⟩ := ht1.2
    obtain ⟨i', hi'⟩ := ht2.2
    simp only [hi, hi', lidx] at he
    have : i' = i := Fin.ext he.symm
    subst this
    obtain ⟨u, hu1, hu2, j, hj, hji⟩ := interleave hlow hΘ hv0 h12 hi hi'
    refine ⟨u, ?_, hu1, hu2, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, j, hj⟩
    · simp only [hj, hi, lidx]; exact hji

omit hlow hΘ in
theorem nLong_succ (S0 : Tmpl d) (t : ℕ) : nLong G Θ S0 (t + 1) =
    nLong G Θ S0 t + if IsLong (kind G Θ (traj G Θ S0 t)) then 1 else 0 := by
  unfold nLong
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- The slopes stay divisible by a power of `Θ!` that shrinks by one at each long run. -/
theorem alpha_dvd {S0 : Tmpl d} (hv0 : Valid S0)
    (h0 : ∀ p, Θ.factorial ^ (2 ^ m) ∣ S0.α p) :
    ∀ t p, Θ.factorial ^ (2 ^ m - nLong G Θ S0 t) ∣ (traj G Θ S0 t).α p
  | 0, p => by
    simp only [nLong, Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.sub_zero]
    exact h0 p
  | t + 1, p => by
    have ih := alpha_dvd hv0 h0 t
    have hb := nLong_bound hlow hΘ hv0 (t + 1)
    rw [nLong_succ] at hb ⊢
    show _ ∣ (next G Θ (traj G Θ S0 t)).α p
    by_cases hl : IsLong (kind G Θ (traj G Θ S0 t))
    · obtain ⟨i, hi⟩ := id hl
      rw [if_pos hl] at hb ⊢
      rw [next_long hi]
      obtain ⟨-, -, -, hbq, -⟩ := kind_long hi
      obtain ⟨q, hq, hs, -⟩ := sl_cst_eq (S := traj G Θ S0 t) hbq
      set e := 2 ^ m - (nLong G Θ S0 t + 1)
      have he : 2 ^ m - nLong G Θ S0 t = e + 1 := by omega
      rw [he] at ih
      have hF : G.b i q ∣ Θ.factorial :=
        Nat.dvd_factorial (Nat.pos_of_ne_zero hq) (hΘ i q)
      have hαp : Θ.factorial ^ e ∣ (traj G Θ S0 t).α p :=
        (pow_dvd_pow _ (Nat.le_succ e)).trans (ih p)
      have hsl : Θ.factorial ^ e ∣ sl G (traj G Θ S0 t) i := by
        rw [hs]
        apply Nat.dvd_div_of_mul_dvd
        have : Θ.factorial ^ e * G.b i q ∣ Θ.factorial ^ (e + 1) := by
          rw [pow_succ]; exact Nat.mul_dvd_mul_left _ hF
        rw [mul_comm]; exact this.trans (ih q)
      simp only
      exact Nat.dvd_sub (dvd_add hαp (Dvd.dvd.mul_right hsl _)) (Dvd.dvd.mul_right hsl _)
    · rw [if_neg hl]
      rw [next_alpha_of_not_long (fun i hi => hl ⟨i, hi⟩)]
      simpa using ih p

theorem not_stuck {S0 : Tmpl d} (hv0 : Valid S0)
    (h0 : ∀ p, Θ.factorial ^ (2 ^ m) ∣ S0.α p) (t : ℕ) :
    kind G Θ (traj G Θ S0 t) ≠ .stuck := by
  intro hk
  obtain ⟨i, -, hng⟩ := kind_stuck hk
  apply hng
  intro q hq
  have hb := nLong_bound hlow hΘ hv0 t
  have h1 := alpha_dvd hlow hΘ hv0 h0 t q
  have hF : G.b i q ∣ Θ.factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero hq) (hΘ i q)
  exact hF.trans ((dvd_pow_self _ (by omega)).trans h1)

end FractranRunsGap
