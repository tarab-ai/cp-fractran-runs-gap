import FractranRunsGap.Reduced

/-!
# Corollary 5: few long runs
-/

namespace FractranRunsGap

open Classical Finset

variable {d m : ℕ}

/-! ### Facts about `runLen` -/

theorem runLen_succ_eq (c : ℕ → Fin m) (i : Fin m) {s : ℕ} (h : c s = i) :
    runLen c i (s + 1) = runLen c i s + 1 := by simp [runLen, h]

theorem runLen_add (c : ℕ → Fin m) (i : Fin m) (e : ℕ) : ∀ k,
    (∀ w, e ≤ w → w < e + k → c w = i) → runLen c i (e + k) = runLen c i e + k
  | 0, _ => rfl
  | k + 1, h => by
    rw [← Nat.add_assoc, runLen_succ_eq c i (h (e + k) (by omega) (by omega)),
      runLen_add c i e k (fun w h1 h2 => h w h1 (by omega))]
    ring

theorem runLen_start (c : ℕ → Fin m) (i : Fin m) : ∀ e,
    e - runLen c i e = 0 ∨ c (e - runLen c i e - 1) ≠ i
  | 0 => by simp [runLen]
  | e + 1 => by
    by_cases hc : c e = i
    · rw [runLen_succ_eq c i hc, show e + 1 - (runLen c i e + 1) = e - runLen c i e by omega]
      exact runLen_start c i e
    · right; simp only [runLen, if_neg hc]; simpa using hc

theorem runLen_of_start (c : ℕ → Fin m) (j : Fin m) (s : ℕ) (hs : s = 0 ∨ c (s - 1) ≠ j) :
    ∀ k, (∀ w, s ≤ w → w < s + k → c w = j) → runLen c j (s + k) = k := by
  intro k hk
  rw [runLen_add c j s k hk]
  rcases hs with h | h
  · subst h; simp [runLen]
  · have : runLen c j s = 0 := by
      cases s with
      | zero => rfl
      | succ s' =>
        simp only [runLen]
        rw [if_neg]
        simpa using h
    omega

theorem runLen_pos (c : ℕ → Fin m) (i : Fin m) {e : ℕ} (h : 0 < runLen c i e) :
    1 ≤ e ∧ c (e - 1) = i := by
  cases e with
  | zero => simp [runLen] at h
  | succ e =>
    simp only [runLen] at h
    split_ifs at h with hc
    · exact ⟨by omega, by simpa using hc⟩
    · omega

/-! ### Two counting lemmas -/

/-- If between any two elements of `A` there is an element of `B`, then `|A| ≤ |B| + 1`. -/
theorem between_card : ∀ (n : ℕ) (A B : Finset ℕ), A.card = n →
    (∀ a1 ∈ A, ∀ a2 ∈ A, a1 < a2 → ∃ b ∈ B, a1 < b ∧ b < a2) → A.card ≤ B.card + 1
  | 0, A, B, h, _ => by omega
  | n + 1, A, B, h, hs => by
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    set a1 := A.max' hne
    set A' := A.erase a1
    have hA' : A'.card = n := by rw [Finset.card_erase_of_mem (A.max'_mem hne)]; omega
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · omega
    · have hne' : A'.Nonempty := Finset.card_pos.1 (by omega)
      set a0 := A'.max' hne'
      have ha0 : a0 ∈ A' := A'.max'_mem hne'
      have ha0A : a0 ∈ A := Finset.mem_of_mem_erase ha0
      have ha01 : a0 < a1 := lt_of_le_of_ne (A.le_max' a0 ha0A) (Finset.ne_of_mem_erase ha0)
      obtain ⟨b, hb, hb1, hb2⟩ := hs a0 ha0A a1 (A.max'_mem hne) ha01
      have ih := between_card n A' (B.filter (· < a0)) hA' (by
        intro x hx y hy hxy
        obtain ⟨u, hu, h1, h2⟩ := hs x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
        exact ⟨u, Finset.mem_filter.2 ⟨hu, lt_of_lt_of_le h2 (A'.le_max' y hy)⟩, h1, h2⟩)
      have hsub : B.filter (· < a0) ⊂ B := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun he => ?_⟩
        have : b ∈ B.filter (· < a0) := by rw [he]; exact hb
        simp only [Finset.mem_filter] at this; omega
      have := Finset.card_lt_card hsub
      omega

variable {G : Game d m} {N : ℕ}

/-- The episode inequality on an interval in which only fractions `≤ i` are used. -/
theorem episode_ineq (Cmp : Computation G N) (hlow : G.LowestTerms) {C : ℕ}
    (hC : ∀ j p, G.a j p ≤ C) {i : Fin m} {p : Fin d} (hb : G.b i p ≠ 0) (s : ℕ) :
    ∀ t, s ≤ t → t ≤ N → (∀ w, s ≤ w → w < t → Cmp.c w ≤ i) →
      Cmp.v t p + ((Finset.Ico s t).filter (fun w => Cmp.c w = i)).card ≤
        Cmp.v s p + C * ((Finset.Ico s t).filter (fun w => Cmp.c w < i)).card := by
  intro t hst
  induction t, hst using Nat.le_induction with
  | base => intro _ _; simp
  | succ t hst ih =>
    intro htN hle
    have ih' := ih (by omega) (fun w h1 h2 => hle w h1 (by omega))
    have hnext := Cmp.next t (by omega) p
    rw [Nat.Ico_succ_right_eq_insert_Ico hst, Finset.filter_insert, Finset.filter_insert]
    have hnot : t ∉ Finset.Ico s t := by simp
    rcases lt_or_eq_of_le (hle t hst (by omega)) with hlt | heq
    · rw [if_neg (ne_of_lt hlt), if_pos hlt, Finset.card_insert_of_notMem (by simp)]
      have := hC (Cmp.c t) p
      nlinarith
    · rw [if_pos heq, if_neg (by rw [heq]; exact lt_irrefl _), Finset.card_insert_of_notMem (by simp)]
      have ha : G.a i p = 0 := (hlow i p).resolve_left hb
      rw [heq, ha] at hnext
      have : 1 ≤ G.b i p := Nat.pos_of_ne_zero hb
      omega

/-- The thresholds `λ_1 = K + 1`, `λ_{i+1} = K + C R λ_i` (indexed from `0`). -/
def lam (K C R : ℕ) : ℕ → ℕ
  | 0 => K + 1
  | k + 1 => K + C * R * lam K C R k

theorem lam_ge {K C R : ℕ} (hC1 : 1 ≤ C) (hR : 1 ≤ R) : ∀ k, K + 1 ≤ lam K C R k
  | 0 => le_refl _
  | k + 1 => by
    have := lam_ge (K := K) hC1 hR k
    have : 1 ≤ C * R * lam K C R k := Nat.mul_pos (Nat.mul_pos hC1 hR) (by omega)
    simp only [lam]; omega

theorem lam_mono {K C R : ℕ} (hC1 : 1 ≤ C) (hR : 1 ≤ R) : Monotone (lam K C R) := by
  apply monotone_nat_of_le_succ
  intro k
  show lam K C R k ≤ K + C * R * lam K C R k
  have : 1 ≤ C * R := Nat.one_le_iff_ne_zero.2 (by positivity)
  nlinarith

theorem lam_le {K C R : ℕ} : ∀ k, lam K C R k ≤ (K + 1) * (C * R + 1) ^ k
  | 0 => by simp [lam]
  | k + 1 => by
    have ih := lam_le (K := K) (C := C) (R := R) k
    have h1 : K ≤ (K + 1) * (C * R + 1) ^ k :=
      le_trans (Nat.le_succ K) (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
    have h2 := Nat.mul_le_mul_left (C * R) ih
    simp only [lam, pow_succ]
    nlinarith

variable (Cmp : Computation G N) (hlow : G.LowestTerms) {Θ C : ℕ} (hΘ : ∀ j p, G.b j p ≤ Θ)
  (hC : ∀ j p, G.a j p ≤ C) (hC1 : 1 ≤ C)
include hlow hΘ hC hC1

/-- Between two long runs of `i` (their `λ_i`-th steps at `e1 < e2`) there is a long run of an
earlier fraction. -/
theorem sep_long {i : Fin m} {e1 e2 : ℕ} (h12 : e1 < e2) (he2 : e2 ≤ N)
    (h1 : runLen Cmp.c i e1 = lam (Θ + C - 1) C (totalRuns Cmp.c N) i.val)
    (h2 : runLen Cmp.c i e2 = lam (Θ + C - 1) C (totalRuns Cmp.c N) i.val) :
    ∃ q, e1 < q ∧ q < e2 ∧ ∃ j < i,
      runLen Cmp.c j q = lam (Θ + C - 1) C (totalRuns Cmp.c N) j.val := by
  set K := Θ + C - 1 with hK
  set R := totalRuns Cmp.c N with hRdef
  have hR : 1 ≤ R := by
    rw [hRdef, totalRuns_eq]
    exact Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Or.inl rfl⟩⟩
  set L := lam K C R i.val with hL
  have hLge : K + 1 ≤ L := lam_ge hC1 hR _
  -- run 2 occupies [s2, e2)
  set s2 := e2 - L with hs2
  have hrun2 : ∀ w, s2 ≤ w → w < e2 → Cmp.c w = i := runLen_ge Cmp.c i e2 L (by omega)
  have hst2 := runLen_start Cmp.c i e2
  rw [h2] at hst2
  have hLe2 : L ≤ e2 := by have := runLen_le Cmp.c i e2; omega
  have hpos1 := runLen_pos Cmp.c i (e := e1) (by omega)
  have he1s2 : e1 ≤ s2 := by
    by_contra hc
    have := runLen_add Cmp.c i e1 (e2 - e1) (fun w hw1 hw2 => hrun2 w (by omega) (by omega))
    rw [Nat.add_sub_cancel' h12.le] at this
    omega
  have he1s2' : e1 < s2 := by
    rcases lt_or_eq_of_le he1s2 with h | h
    · exact h
    · exfalso
      rcases hst2 with h' | h'
      · omega
      · apply h'; rw [← hs2, ← h]; exact hpos1.2
  have hex : ∃ f, e1 ≤ f ∧ Cmp.c f ≠ i := ⟨s2 - 1, by omega, by
    rcases hst2 with h' | h'
    · omega
    · exact h'⟩
  set f1 := Nat.find hex with hf1
  have hf1spec := Nat.find_spec hex
  have hf1min : ∀ w, e1 ≤ w → w < f1 → Cmp.c w = i := by
    intro w hw1 hw2
    by_contra hc
    exact Nat.find_min hex hw2 ⟨hw1, hc⟩
  have hf1s2 : f1 < s2 := by
    have := Nat.find_min' hex (m := s2 - 1) ⟨by omega, by
      rcases hst2 with h' | h'
      · omega
      · exact h'⟩
    omega
  have hrl1 : runLen Cmp.c i f1 = L + (f1 - e1) := by
    have := runLen_add Cmp.c i e1 (f1 - e1) (fun w hw1 hw2 => hf1min w hw1 (by omega))
    rw [Nat.add_sub_cancel' hf1spec.1] at this
    rw [this, h1]
  have hnapp : ¬ G.Applies i (Cmp.v f1) := by
    intro happ
    have hle : Cmp.c f1 ≤ i := by
      by_contra hlt; push Not at hlt
      exact Cmp.first f1 (by omega) i hlt happ
    have hlt : Cmp.c f1 < i := lt_of_le_of_ne hle hf1spec.2
    have := lemma1 Cmp hΘ (t := f1) (by omega) hlt
    omega
  -- the last time before s2 at which i does not apply
  set U := (Finset.Ico f1 s2).filter (fun w => ¬ G.Applies i (Cmp.v w))
  have hUne : U.Nonempty := ⟨f1, by simp only [U, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨le_rfl, hf1s2⟩, hnapp⟩⟩
  set u := U.max' hUne
  have hu : u ∈ U := U.max'_mem hUne
  simp only [U, Finset.mem_filter, Finset.mem_Ico] at hu
  have happ_after : ∀ w, u < w → w ≤ s2 → G.Applies i (Cmp.v w) := by
    intro w hw1 hw2
    rcases lt_or_eq_of_le hw2 with hw | hw
    · by_contra hna
      have : w ∈ U := by simp only [U, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, hw⟩, hna⟩
      have := U.le_max' w this
      omega
    · rw [hw]; have := Cmp.applies s2 (by omega); rwa [hrun2 s2 le_rfl (by omega)] at this
  have hcle : ∀ w, u + 1 ≤ w → w < e2 → Cmp.c w ≤ i := by
    intro w hw1 hw2
    rcases Nat.lt_or_ge w s2 with h | h
    · by_contra hlt; push Not at hlt
      exact Cmp.first w (by omega) i hlt (happ_after w (by omega) h.le)
    · rw [hrun2 w h hw2]
  obtain ⟨p, hp⟩ : ∃ p, Cmp.v u p < G.b i p := by
    have := hu.2; unfold Game.Applies at this; push Not at this; exact this
  have hbp : G.b i p ≠ 0 := by omega
  have hvu1 : Cmp.v (u + 1) p ≤ K := by
    have hn := Cmp.next u (by omega) p
    have := hC (Cmp.c u) p
    have := hΘ i p
    omega
  have hepi := episode_ineq Cmp hlow hC hbp (u + 1) e2 (by omega) he2 hcle
  set W := (Finset.Ico (u + 1) e2).filter (fun w => Cmp.c w < i) with hW
  have hni : L ≤ ((Finset.Ico (u + 1) e2).filter (fun w => Cmp.c w = i)).card := by
    have : Finset.Ico s2 e2 ⊆ (Finset.Ico (u + 1) e2).filter (fun w => Cmp.c w = i) := by
      intro w hw
      simp only [Finset.mem_Ico] at hw
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, hw.2⟩, hrun2 w hw.1 hw.2⟩
    have := Finset.card_le_card this
    rw [Nat.card_Ico] at this
    omega
  -- i is not the first fraction
  obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := by
    rcases Nat.eq_zero_or_pos i.val with h0 | h0
    · exfalso
      have : W = ∅ := by
        ext w; simp only [hW, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hlt; have := Fin.lt_def.1 hlt; omega
      rw [this] at hepi
      simp only [Finset.card_empty, mul_zero] at hepi
      have : L = K + 1 := by rw [hL, h0]; rfl
      omega
    · exact ⟨i.val - 1, by omega⟩
  set L' := lam K C R k with hL'
  have hLL : L = K + C * R * L' := by rw [hL, hk]; rfl
  have hL'1 : 1 ≤ L' := le_trans (by omega) (lam_ge (K := K) hC1 hR k)
  have hW1 : R * L' ≤ W.card := by
    have : C * (R * L') ≤ C * W.card := by
      rw [hLL] at hni
      have := hepi
      nlinarith [mul_assoc C R L']
    exact Nat.le_of_mul_le_mul_left this (by omega)
  -- pigeonhole: some earlier run inside the window has length at least L'
  have hlong : ∃ w ∈ W, L' ≤ runLen Cmp.c (Cmp.c w) (w + 1) := by
    by_contra hcon
    push Not at hcon
    set rsf := fun w => w + 1 - runLen Cmp.c (Cmp.c w) (w + 1)
    have hfib : ∀ b0 ∈ W.image rsf, (W.filter (fun w => rsf w = b0)).card ≤ L' - 1 := by
      intro b0 _
      have : W.filter (fun w => rsf w = b0) ⊆ Finset.Ico b0 (b0 + (L' - 1)) := by
        intro w hw
        simp only [Finset.mem_filter] at hw
        have h1 := hcon w hw.1
        have h2 : 1 ≤ runLen Cmp.c (Cmp.c w) (w + 1) := by rw [runLen_succ_eq Cmp.c _ rfl]; omega
        simp only [Finset.mem_Ico]
        simp only [rsf] at hw
        omega
      have := Finset.card_le_card this
      rw [Nat.card_Ico] at this; omega
    have himg : W.image rsf ⊆ (Finset.range N).filter (fun s => s = 0 ∨ Cmp.c s ≠ Cmp.c (s - 1)) := by
      intro b0 hb0
      simp only [Finset.mem_image] at hb0
      obtain ⟨w, hw, rfl⟩ := hb0
      simp only [hW, Finset.mem_filter, Finset.mem_Ico] at hw
      have h2 : 1 ≤ runLen Cmp.c (Cmp.c w) (w + 1) := by rw [runLen_succ_eq Cmp.c _ rfl]; omega
      have hst := runLen_start Cmp.c (Cmp.c w) (w + 1)
      have hall := runLen_ge Cmp.c (Cmp.c w) (w + 1) _ le_rfl
      have hcs : Cmp.c (rsf w) = Cmp.c w := hall (rsf w) le_rfl (by simp only [rsf]; omega)
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by simp only [rsf]; omega, ?_⟩
      rcases hst with h | h
      · left; exact h
      · right; rw [hcs]; exact fun he => h he.symm
    have hcard := Finset.card_le_mul_card_image W (L' - 1) hfib
    have hcard2 := Finset.card_le_card himg
    rw [← totalRuns_eq, ← hRdef] at hcard2
    have : (L' - 1) * (W.image rsf).card ≤ (L' - 1) * R := Nat.mul_le_mul_left _ hcard2
    have : (L' - 1) * R < R * L' := by
      rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  obtain ⟨w, hwW, hwL⟩ := hlong
  simp only [hW, Finset.mem_filter, Finset.mem_Ico] at hwW
  set j := Cmp.c w with hj
  have hji : j < i := hwW.2
  have hws2 : w < s2 := by
    by_contra h; push Not at h; have := hrun2 w h hwW.1.2; rw [← hj] at this; rw [this] at hji
    exact lt_irrefl _ hji
  set Lw := runLen Cmp.c j (w + 1)
  set sj := w + 1 - Lw with hsj
  have hLwle : Lw ≤ w + 1 := runLen_le Cmp.c j (w + 1)
  have hallj := runLen_ge Cmp.c j (w + 1) Lw le_rfl
  have hstj := runLen_start Cmp.c j (w + 1)
  have hlamj : lam K C R j.val ≤ L' := by
    apply lam_mono hC1 hR
    have := Fin.lt_def.1 hji; omega
  have hlamj1 : 1 ≤ lam K C R j.val := le_trans (by omega) (lam_ge (K := K) hC1 hR _)
  have hsjf1 : f1 ≤ sj := by
    by_contra hcon; push Not at hcon
    have h1' := hallj (f1 - 1) (by omega) (by omega)
    have h2' : Cmp.c (f1 - 1) = i := by
      rcases lt_or_eq_of_le hf1spec.1 with h | h
      · exact hf1min (f1 - 1) (by omega) (by omega)
      · have hfe : f1 = e1 := h.symm
        rw [hfe]; exact hpos1.2
    rw [h1'] at h2'; rw [h2'] at hji; exact lt_irrefl _ hji
  refine ⟨sj + lam K C R j.val, by omega, by omega, j, hji, ?_⟩
  apply runLen_of_start Cmp.c j sj
  · rcases hstj with h | h
    · left; exact h
    · right; exact h
  · intro x hx1 hx2; exact hallj x (by omega) (by omega)

/-- **Corollary 5**, first part.  With `R` the number of runs of the computation, fraction `i`
(counted from `0`) has at most `2^i` runs of length at least `λ_i`; such a run is counted once,
at the time its length reaches `λ_i`. -/
theorem cor5 (i : Fin m) :
    ((Finset.range (N + 1)).filter (fun e =>
      runLen Cmp.c i e = lam (Θ + C - 1) C (totalRuns Cmp.c N) i.val)).card ≤ 2 ^ i.val := by
  set K := Θ + C - 1
  set R := totalRuns Cmp.c N with hRdef
  rcases Nat.eq_zero_or_pos N with hN | hN
  · calc _ ≤ (Finset.range (N + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 1 := by simp [hN]
      _ ≤ 2 ^ i.val := Nat.one_le_two_pow
  have hR : 1 ≤ R := by
    rw [hRdef, totalRuns_eq]
    exact Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hN, Or.inl rfl⟩⟩
  set B := (Finset.range (N + 1)).filter (fun e =>
    ∃ j : Fin m, j < i ∧ runLen Cmp.c j e = lam K C R j.val)
  have hB : B.card + 1 ≤ 2 ^ i.val := by
    apply sep_card (fun e => (Cmp.c (e - 1)).val) i.val 0 B
    · intro e he
      simp only [B, Finset.mem_filter] at he
      obtain ⟨j, hj, hr⟩ := he.2
      have := runLen_pos Cmp.c j (e := e) (by rw [hr]; have := lam_ge (K := K) hC1 hR j.val; omega)
      simp only [this.2]
      exact ⟨Nat.zero_le _, by simpa using Fin.lt_def.1 hj⟩
    · intro t1 ht1 t2 ht2 h12 hlab
      simp only [B, Finset.mem_filter, Finset.mem_range] at ht1 ht2
      obtain ⟨j1, hj1, hr1⟩ := ht1.2
      obtain ⟨j2, hj2, hr2⟩ := ht2.2
      have hp1 := runLen_pos Cmp.c j1 (e := t1) (by rw [hr1]; have := lam_ge (K := K) hC1 hR j1.val; omega)
      have hp2 := runLen_pos Cmp.c j2 (e := t2) (by rw [hr2]; have := lam_ge (K := K) hC1 hR j2.val; omega)
      rw [hp1.2, hp2.2] at hlab
      have hj : j2 = j1 := Fin.ext hlab.symm
      subst hj
      obtain ⟨q, hq1, hq2, j', hj', hr'⟩ := sep_long Cmp hlow hΘ hC hC1 h12 (by omega) hr1 hr2
      have hpq := runLen_pos Cmp.c j' (e := q) (by rw [hr']; have := lam_ge (K := Θ + C - 1) (R := totalRuns Cmp.c N) hC1 hR j'.val; omega)
      refine ⟨q, ?_, hq1, hq2, ?_⟩
      · simp only [B, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, j', lt_trans hj' hj2, hr'⟩
      · simp only [hpq.2, hp1.2]; exact Fin.lt_def.1 hj'
  have hAB := between_card _ ((Finset.range (N + 1)).filter (fun e =>
      runLen Cmp.c i e = lam K C R i.val)) B rfl (by
    intro a1 ha1 a2 ha2 h12
    simp only [Finset.mem_filter, Finset.mem_range] at ha1 ha2
    obtain ⟨q, hq1, hq2, j, hj, hr⟩ := sep_long Cmp hlow hΘ hC hC1 h12 (by omega) ha1.2 ha2.2
    exact ⟨q, by simp only [B, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, j, hj, hr⟩,
      hq1, hq2⟩)
  omega

/-- **Corollary 5**, second part: at most `2^m - 1` runs are longer than
`(K + 1) (C R + 1)^(m - 1)`; such a run is counted once, at the time its length exceeds that
bound. -/
theorem cor5_total :
    ((Finset.range (N + 1)).filter (fun e => 1 ≤ e ∧ runLen Cmp.c (Cmp.c (e - 1)) e =
      (Θ + C - 1 + 1) * (C * totalRuns Cmp.c N + 1) ^ (m - 1) + 1)).card + 1 ≤ 2 ^ m := by
  set K := Θ + C - 1
  set R := totalRuns Cmp.c N with hRdef
  set Λ := (K + 1) * (C * R + 1) ^ (m - 1)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have : (Finset.range (N + 1)).filter (fun e => 1 ≤ e ∧ runLen Cmp.c (Cmp.c (e - 1)) e =
        Λ + 1) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [this]; simp only [Finset.card_empty, zero_add]; exact Nat.one_le_two_pow
  have hR : 1 ≤ R := by
    rw [hRdef, totalRuns_eq]
    exact Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hN, Or.inl rfl⟩⟩
  set S := (Finset.range (N + 1)).filter (fun e => ∃ j : Fin m, runLen Cmp.c j e = lam K C R j.val)
  have hS : S.card + 1 ≤ 2 ^ m := by
    apply sep_card (fun e => (Cmp.c (e - 1)).val) m 0 S
    · intro e he
      simp only [S, Finset.mem_filter] at he
      obtain ⟨j, hr⟩ := he.2
      have := runLen_pos Cmp.c j (e := e) (by rw [hr]; have := lam_ge (K := K) hC1 hR j.val; omega)
      simp only [this.2]
      exact ⟨Nat.zero_le _, by simp⟩
    · intro t1 ht1 t2 ht2 h12 hlab
      simp only [S, Finset.mem_filter, Finset.mem_range] at ht1 ht2
      obtain ⟨j1, hr1⟩ := ht1.2
      obtain ⟨j2, hr2⟩ := ht2.2
      have hp1 := runLen_pos Cmp.c j1 (e := t1) (by rw [hr1]; have := lam_ge (K := K) hC1 hR j1.val; omega)
      have hp2 := runLen_pos Cmp.c j2 (e := t2) (by rw [hr2]; have := lam_ge (K := K) hC1 hR j2.val; omega)
      rw [hp1.2, hp2.2] at hlab
      have hj : j2 = j1 := Fin.ext hlab.symm
      subst hj
      obtain ⟨q, hq1, hq2, j', hj', hr'⟩ := sep_long Cmp hlow hΘ hC hC1 h12 (by omega) hr1 hr2
      have hpq := runLen_pos Cmp.c j' (e := q) (by rw [hr']; have := lam_ge (K := Θ + C - 1) (R := totalRuns Cmp.c N) hC1 hR j'.val; omega)
      refine ⟨q, ?_, hq1, hq2, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, j', hr'⟩
      · simp only [hpq.2, hp1.2]; exact Fin.lt_def.1 hj'
  have hlamΛ : ∀ j : Fin m, lam K C R j.val ≤ Λ := fun j =>
    (lam_le j.val).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  -- each long run gives its own point of `S`
  set f := fun e => e - (Λ + 1) + lam K C R (Cmp.c (e - 1)).val
  have key : ∀ e, 1 ≤ e → runLen Cmp.c (Cmp.c (e - 1)) e = Λ + 1 →
      Λ + 1 ≤ e ∧ runLen Cmp.c (Cmp.c (e - 1)) (f e) = lam K C R (Cmp.c (e - 1)).val ∧
        f e ≤ e ∧ Cmp.c (f e - 1) = Cmp.c (e - 1) := by
    intro e he1 hr
    simp only [f]
    generalize hj : Cmp.c (e - 1) = j at hr ⊢
    have hle := runLen_le Cmp.c j e
    have hall := runLen_ge Cmp.c j e (Λ + 1) (by omega)
    have hst := runLen_start Cmp.c j e
    rw [hr] at hst
    have hl1 : 1 ≤ lam K C R j.val := le_trans (by omega) (lam_ge (K := K) hC1 hR j.val)
    have hlj := hlamΛ j
    refine ⟨by omega, ?_, by omega, hall _ (by omega) (by omega)⟩
    exact runLen_of_start Cmp.c j (e - (Λ + 1)) hst _ (fun w h1 h2 => hall w h1 (by omega))
  have hinj := Finset.card_le_card_of_injOn f (s := (Finset.range (N + 1)).filter (fun e =>
      1 ≤ e ∧ runLen Cmp.c (Cmp.c (e - 1)) e = Λ + 1)) (t := S)
    (by
      intro e he
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at he
      obtain ⟨h1, h2, h3⟩ := key e he.2.1 he.2.2
      simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      exact ⟨by omega, _, h2⟩)
    (by
      intro e1 he1 e2 he2 hf
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at he1 he2
      obtain ⟨a1, -, -, a4⟩ := key e1 he1.2.1 he1.2.2
      obtain ⟨b1, -, -, b4⟩ := key e2 he2.2.1 he2.2.2
      have hc : Cmp.c (e1 - 1) = Cmp.c (e2 - 1) := by rw [← a4, ← b4, hf]
      simp only [f, hc] at hf
      omega)
  omega

end FractranRunsGap
