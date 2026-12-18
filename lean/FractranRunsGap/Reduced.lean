import FractranRunsGap.Simulate

/-!
# Classes that keep making single steps are slow

After the last long run the symbolic machine runs the game restricted to the constant
coordinates.  Theorem 4 applied to that game gives linearly many runs.
-/

namespace FractranRunsGap

open Classical Finset

variable {d m : ℕ}

theorem runLen_zero_iff (c : ℕ → Fin m) (N : ℕ) :
    runLen c (c N) N = 0 ↔ N = 0 ∨ c N ≠ c (N - 1) := by
  cases N with
  | zero => simp [runLen]
  | succ s =>
    simp only [runLen, Nat.add_sub_cancel]
    constructor
    · intro h; right; intro he; rw [if_pos he.symm] at h; omega
    · rintro (h | h)
      · omega
      · rw [if_neg (Ne.symm h)]

theorem totalRuns_eq (c : ℕ → Fin m) : ∀ N,
    totalRuns c N = ((Finset.range N).filter (fun s => s = 0 ∨ c s ≠ c (s - 1))).card
  | 0 => by simp [totalRuns, runs]
  | N + 1 => by
    have ih := totalRuns_eq c N
    have e1 : totalRuns c (N + 1) = totalRuns c N + if runLen c (c N) N = 0 then 1 else 0 := by
      unfold totalRuns
      simp only [runs]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (c N)]
      · simp
      · intro j _ hj; rw [if_neg]; rintro ⟨h, -⟩; exact hj h.symm
      · simp
    rw [e1, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : runLen c (c N) N = 0
    · rw [if_pos h, if_pos ((runLen_zero_iff c N).1 h), Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg h, if_neg (fun h' => h ((runLen_zero_iff c N).2 h'))]; rfl

theorem runLen_ge (c : ℕ → Fin m) (i : Fin m) : ∀ N k, k ≤ runLen c i N →
    ∀ s, N - k ≤ s → s < N → c s = i
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, k, hk, s, h1, h2 => by
    simp only [runLen] at hk
    by_cases hc : c N = i
    · rw [if_pos hc] at hk
      rcases Nat.lt_or_ge s N with hs | hs
      · exact runLen_ge c i N (k - 1) (by omega) s (by omega) hs
      · rw [show s = N by omega]; exact hc
    · rw [if_neg hc] at hk; omega

theorem runLen_le (c : ℕ → Fin m) (i : Fin m) : ∀ N, runLen c i N ≤ N
  | 0 => le_refl 0
  | N + 1 => by
    simp only [runLen]; split_ifs
    · have := runLen_le c i N; omega
    · omega

/-- The game seen by the constant coordinates. -/
def redGame (G : Game d m) (α : Fin d → ℕ) : Game d m :=
  ⟨fun j p => if α p = 0 then G.b j p else 0, fun j p => if α p = 0 then G.a j p else 0⟩

def Kind.idx (dflt : Fin m) : Kind m → Fin m
  | .single i => i
  | .long i => i
  | .diverge i => i
  | _ => dflt

variable {G : Game d m} {Θ C : ℕ}

/-- Absolute size of the change made by fraction `i`. -/
def wsum (G : Game d m) : ℕ := ∑ j, ∑ p, (G.a j p + G.b j p)

theorem bsum_single {S : Tmpl d} {i : Fin m} (hk : kind G Θ S = .single i) :
    bsum (next G Θ S) ≤ bsum S + wsum G := by
  rw [next_single hk]
  unfold bsum
  calc ∑ p, (S.β p + G.δ i p).natAbs ≤ ∑ p, ((S.β p).natAbs + (G.a i p + G.b i p)) := by
        apply Finset.sum_le_sum
        intro p _
        refine le_trans (Int.natAbs_add_le _ _) ?_
        unfold Game.δ
        omega
    _ = ∑ p, (S.β p).natAbs + ∑ p, (G.a i p + G.b i p) := Finset.sum_add_distrib
    _ ≤ ∑ p, (S.β p).natAbs + wsum G := by
        unfold wsum
        exact Nat.add_le_add_left (Finset.single_le_sum (f := fun j => ∑ p, (G.a j p + G.b j p))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) _

/-- The reduced computation after symbolic time `T0`. -/
noncomputable def redComp (hlow : G.LowestTerms) {S0 : Tmpl d} (hv0 : Valid S0) (T0 : ℕ) (i0 : Fin m)
    (hS : ∀ s, ∃ i, kind G Θ (traj G Θ S0 (T0 + s)) = .single i) (N : ℕ) :
    Computation (redGame G (traj G Θ S0 T0).α) N where
  v s := fun p => if (traj G Θ S0 T0).α p = 0 then ((traj G Θ S0 (T0 + s)).β p).toNat else 0
  c s := (kind G Θ (traj G Θ S0 (T0 + s))).idx i0
  applies := by
    intro s _ p
    obtain ⟨i, hi⟩ := hS s
    simp only [hi, Kind.idx, redGame]
    have hα : (traj G Θ S0 (T0 + s)).α = (traj G Θ S0 T0).α :=
      alpha_const T0 s (fun w h1 h2 j hj => by
        obtain ⟨i', hi'⟩ := hS (w - T0); rw [Nat.add_sub_cancel' h1] at hi'; rw [hi'] at hj; cases hj)
    split_ifs with hp
    · have := ((firstSym_eq_some G).1 (kind_single hi).1).1 p (by rw [hα]; exact hp)
      omega
    · exact le_refl 0
  first := by
    intro s _ j hj happ
    obtain ⟨i, hi⟩ := hS s
    simp only [hi, Kind.idx] at hj
    have hα : (traj G Θ S0 (T0 + s)).α = (traj G Θ S0 T0).α :=
      alpha_const T0 s (fun w h1 h2 j hj => by
        obtain ⟨i', hi'⟩ := hS (w - T0); rw [Nat.add_sub_cancel' h1] at hi'; rw [hi'] at hj; cases hj)
    apply ((firstSym_eq_some G).1 (kind_single hi).1).2 j hj
    intro p hp
    have := happ p
    rw [hα] at hp
    simp only [redGame, hp, if_true] at this
    have h0 := valid_traj hlow hv0 (T0 + s) p (by rw [hα]; exact hp)
    omega
  next := by
    intro s _ p
    obtain ⟨i, hi⟩ := hS s
    have hα : (traj G Θ S0 (T0 + s)).α = (traj G Θ S0 T0).α :=
      alpha_const T0 s (fun w h1 h2 j hj => by
        obtain ⟨i', hi'⟩ := hS (w - T0); rw [Nat.add_sub_cancel' h1] at hi'; rw [hi'] at hj; cases hj)
    have hnext : traj G Θ S0 (T0 + (s + 1)) = next G Θ (traj G Θ S0 (T0 + s)) := rfl
    simp only [hi, Kind.idx, redGame, hnext, next_single hi]
    split_ifs with hp
    · have hb := ((firstSym_eq_some G).1 (kind_single hi).1).1 p (by rw [hα]; exact hp)
      unfold Game.δ
      omega
    · rfl

variable (hlow : G.LowestTerms) (hΘ : ∀ j p, G.b j p ≤ Θ)
include hlow

theorem redComp_c {S0 : Tmpl d} (hv0 : Valid S0) (T0 : ℕ) (i0 : Fin m)
    (hS : ∀ s, ∃ i, kind G Θ (traj G Θ S0 (T0 + s)) = .single i) (N s : ℕ) :
    kind G Θ (traj G Θ S0 (T0 + s)) = .single ((redComp (Θ := Θ) hlow hv0 T0 i0 hS N).c s) := by
  obtain ⟨i, hi⟩ := hS s
  simp only [redComp, hi, Kind.idx]

include hΘ in
/-- Runs of reduced whole numbers are short: the cut-in happens within `Θ` steps. -/
theorem redComp_last {S0 : Tmpl d} (hv0 : Valid S0) (T0 : ℕ) (i0 : Fin m)
    (hS : ∀ s, ∃ i, kind G Θ (traj G Θ S0 (T0 + s)) = .single i) (N : ℕ) (i : Fin m)
    (hi : ∀ q, (redGame G (traj G Θ S0 T0).α).b i q = 0) :
    runLen (redComp (Θ := Θ) hlow hv0 T0 i0 hS N).c i N ≤ Θ := by
  by_contra hc
  push Not at hc
  set Cm := redComp (Θ := Θ) hlow hv0 T0 i0 hS N
  have hrun := runLen_ge Cm.c i N (Θ + 1) hc
  have hN := runLen_le Cm.c i N
  set t0 := N - (Θ + 1)
  have hci : ∀ s ≤ Θ, kind G Θ (traj G Θ S0 (T0 + (t0 + s))) = .single i := by
    intro s hs
    rw [redComp_c hlow hv0 T0 i0 hS N, hrun (t0 + s) (by omega) (by omega)]
  have hαc : ∀ s, (traj G Θ S0 (T0 + s)).α = (traj G Θ S0 T0).α := fun s =>
    alpha_const T0 s (fun w h1 h2 j hj => by
      obtain ⟨i', hi'⟩ := hS (w - T0); rw [Nat.add_sub_cancel' h1] at hi'; rw [hi'] at hj; cases hj)
  have hβ : ∀ s ≤ Θ, ∀ p, (traj G Θ S0 (T0 + (t0 + s))).β p =
      (traj G Θ S0 (T0 + t0)).β p + s * G.δ i p := by
    intro s
    induction s with
    | zero => intro _ p; simp
    | succ s ih =>
      intro hs p
      have : traj G Θ S0 (T0 + (t0 + (s + 1))) = next G Θ (traj G Θ S0 (T0 + (t0 + s))) := rfl
      rw [this, next_single (hci s (by omega))]
      simp only
      rw [ih (by omega) p]; push_cast; ring
  have hk0 := hci 0 (by omega)
  simp only [Nat.add_zero] at hk0
  have hrw : RedWhole G (traj G Θ S0 (T0 + t0)).α i := by
    intro p hp
    have := hi p
    simp only [redGame] at this
    rw [hαc] at hp
    rwa [if_pos hp] at this
  obtain ⟨j, hj, hcut⟩ := (kind_single hk0).2.resolve_left (not_not.2 hrw)
  have hkΘ := hci Θ le_rfl
  apply ((firstSym_eq_some G).1 (kind_single hkΘ).1).2 j hj
  intro p hp
  rw [hβ Θ le_rfl p]
  rw [hαc, ← hαc (T0 + t0 - T0), Nat.add_sub_cancel_left] at hp
  exact hcut p hp

include hΘ in
/-- After the last long run, linearly many runs. -/
theorem slow_tail (hC : ∀ j p, G.a j p ≤ C) (hC1 : 1 ≤ C) {S0 : Tmpl d} (hv0 : Valid S0)
    (hact : ∀ t, Active (kind G Θ (traj G Θ S0 t))) (T0 : ℕ)
    (hS : ∀ s, ∃ i, kind G Θ (traj G Θ S0 (T0 + s)) = .single i) :
    ∃ Q E : ℕ, ∀ z, Q ≤ z → ∀ n, firstApp G (exec G (evalN S0 z) n) = none →
      z ≤ E * runsUpTo G (evalN S0 z) n := by
  obtain ⟨i0, -⟩ := hS 0
  set Z0 := (Finset.range (T0 + 1)).sup (fun t => bigZ Θ (traj G Θ S0 t)) with hZ0def
  set D := 2 * wsum G + 1 with hD
  set A := (1 + C) ^ (m - 1) with hA
  set K := Θ + C - 1 with hK
  set x' := bsum (traj G Θ S0 T0) with hx'
  set Q := D * A * m * x' + D * A * K + D + Z0 + 1 with hQ
  refine ⟨Q, D * A * K + Q, fun z hz n hn => ?_⟩
  set N := (z - Z0) / D with hN
  have hbig : ∀ s, bigZ Θ (traj G Θ S0 (T0 + s)) ≤ bigZ Θ (traj G Θ S0 T0) + 2 * wsum G * s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      obtain ⟨i, hi⟩ := hS s
      have h1 := bsum_single hi
      have e : traj G Θ S0 (T0 + (s + 1)) = next G Θ (traj G Θ S0 (T0 + s)) := rfl
      unfold bigZ at ih ⊢
      rw [e]
      rw [Nat.mul_succ]
      omega
  have hZ0 : ∀ t ≤ T0, bigZ Θ (traj G Θ S0 t) ≤ Z0 := fun t ht =>
    Finset.le_sup (f := fun t => bigZ Θ (traj G Θ S0 t)) (Finset.mem_range.2 (by omega))
  have hDN : N * D ≤ z - Z0 := Nat.div_mul_le_self _ _
  have hmod : D * N + (z - Z0) % D = z - Z0 := Nat.div_add_mod (z - Z0) D
  have hmodlt : (z - Z0) % D < D := Nat.mod_lt _ (by omega)
  have hF : Follows G Θ S0 z (T0 + N) := by
    intro t ht
    refine ⟨?_, hact t⟩
    rcases Nat.lt_or_ge t T0 with h | h
    · have := hZ0 t h.le; omega
    · have h1 := hbig (t - T0)
      rw [Nat.add_sub_cancel' h] at h1
      have h2 := hZ0 T0 le_rfl
      have hlt : t - T0 ≤ N := by omega
      have h3 : 2 * wsum G * (t - T0) ≤ N * D :=
        calc 2 * wsum G * (t - T0) ≤ 2 * wsum G * N := Nat.mul_le_mul_left _ hlt
          _ ≤ D * N := Nat.mul_le_mul_right _ (by omega)
          _ = N * D := Nat.mul_comm _ _
      have : Z0 + 1 ≤ z := by omega
      omega
  have hrt : ∀ s ≤ N, rt G Θ S0 z (T0 + s) = rt G Θ S0 z T0 + s := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      obtain ⟨i, hi⟩ := hS s
      rw [← Nat.add_assoc, (single_choice hlow hΘ hv0 hF (by omega) hi).1, ih (by omega)]
      ring
  set Cm := redComp (Θ := Θ) hlow hv0 T0 i0 hS N with hCm
  have hch : ∀ s < N, firstApp G (exec G (evalN S0 z) (rt G Θ S0 z T0 + s)) = some (Cm.c s) := by
    intro s hs
    have := (single_choice hlow hΘ hv0 hF (t := T0 + s) (by omega)
      (redComp_c hlow hv0 T0 i0 hS N s)).2
    rwa [hrt s hs.le] at this
  set R := runsUpTo G (evalN S0 z) n with hR
  have hruns : totalRuns Cm.c N ≤ R + 1 := by
    rw [totalRuns_eq]
    have hge := halt_ge hlow hΘ hv0 hF hn
    have hmono := runsUpTo_mono G (evalN S0 z) hge
    rw [hrt N le_rfl] at hmono
    have hsub : (Finset.range N).filter (fun s => s = 0 ∨ Cm.c s ≠ Cm.c (s - 1)) ⊆
        insert 0 ((Finset.range N).filter (fun s => s ≠ 0 ∧ Cm.c s ≠ Cm.c (s - 1))) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert] at hs ⊢
      by_cases h0 : s = 0
      · left; exact h0
      · right; exact ⟨hs.1, h0, hs.2.resolve_left h0⟩
    have hinj : ((Finset.range N).filter (fun s => s ≠ 0 ∧ Cm.c s ≠ Cm.c (s - 1))).card ≤
        runsUpTo G (evalN S0 z) (rt G Θ S0 z T0 + N) := by
      unfold runsUpTo
      apply Finset.card_le_card_of_injOn (fun s => rt G Θ S0 z T0 + s)
      · intro s hs
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hs
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
        refine ⟨by omega, ?_, ?_⟩
        · unfold choice; rw [hch s hs.1]; simp
        · right
          unfold choice
          rw [hch s hs.1, show rt G Θ S0 z T0 + s - 1 = rt G Θ S0 z T0 + (s - 1) by omega,
            hch (s - 1) (by omega)]
          intro he; apply hs.2.2; exact (Option.some.inj he)
      · intro a _ b _ h; simpa using h
    calc ((Finset.range N).filter (fun s => s = 0 ∨ Cm.c s ≠ Cm.c (s - 1))).card
        ≤ (insert 0 ((Finset.range N).filter (fun s => s ≠ 0 ∧ Cm.c s ≠ Cm.c (s - 1)))).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.range N).filter (fun s => s ≠ 0 ∧ Cm.c s ≠ Cm.c (s - 1))).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ R + 1 := by omega
  have hlowR : (redGame G (traj G Θ S0 T0).α).LowestTerms := by
    intro i p; simp only [redGame]; split_ifs
    · exact hlow i p
    · left; rfl
  have hΘR : ∀ j p, (redGame G (traj G Θ S0 T0).α).b j p ≤ Θ := by
    intro j p; simp only [redGame]; split_ifs
    · exact hΘ j p
    · exact Nat.zero_le _
  have hCR : ∀ j p, (redGame G (traj G Θ S0 T0).α).a j p ≤ C := by
    intro j p; simp only [redGame]; split_ifs
    · exact hC j p
    · exact Nat.zero_le _
  have hxR : ∀ p, Cm.v 0 p ≤ x' := by
    intro p
    simp only [hCm, redComp, Nat.add_zero]
    split_ifs
    · refine le_trans ?_ (Finset.single_le_sum (f := fun q => ((traj G Θ S0 T0).β q).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ p))
      omega
    · exact Nat.zero_le _
  have h4 := theorem4 Cm hlowR hΘR hCR hC1 hxR
    (fun i hi => redComp_last hlow hΘ hv0 T0 i0 hS N i hi)
  rw [← hA, ← hK] at h4
  have h5 : N ≤ A * (m * x' + K * (R + 1)) :=
    h4.trans (Nat.mul_le_mul_left A (Nat.add_le_add_left (Nat.mul_le_mul_left K hruns) _))
  have h6 : D * N ≤ D * A * m * x' + D * A * K * R + D * A * K := by
    have := Nat.mul_le_mul_left D h5
    nlinarith
  have hzle : z ≤ D * A * K * R + (Q - 1) := by
    have : Z0 + 1 ≤ z := by omega
    have : z ≤ Z0 + D * N + D := by omega
    omega
  have hR1 : 1 ≤ R := by
    by_contra h0
    push Not at h0
    have : R = 0 := by omega
    rw [this] at hzle; simp at hzle; omega
  calc z ≤ D * A * K * R + (Q - 1) := hzle
    _ ≤ D * A * K * R + Q * R := by
        have : Q ≤ Q * R := Nat.le_mul_of_pos_right Q hR1
        omega
    _ = (D * A * K + Q) * R := by ring

end FractranRunsGap
