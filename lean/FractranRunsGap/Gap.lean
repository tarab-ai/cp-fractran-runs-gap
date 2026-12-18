import FractranRunsGap.RunSeq

/-!
# Theorem 6: the gap between bounded and linear run counts

Started at `μ + x e_{p0}`, a lowest-terms game has a period `P`, a bound `X`, a constant `E`
and a slope vector `α` such that on every residue class of `x` modulo `P`, for `x ≥ X`, either
the game halts after at most `R` runs (a constant of the class) with final vector
`α x + β` (`β` depending on the class), or every halting time has at least `x / E` runs
before it (in particular, the game may never halt).
-/

namespace FractranRunsGap

open Classical Finset

variable {d m : ℕ} {G : Game d m} {Θ : ℕ}

/-! ### The chain of slopes depends only on the slopes -/

/-- The first fraction all of whose denominator primes are large. -/
noncomputable def rho (G : Game d m) (α : Fin d → ℕ) : Option (Fin m) :=
  if h : ∃ i, RedWhole G α i then some (Fin.find (fun i => RedWhole G α i) h) else none

theorem rho_eq_some {α : Fin d → ℕ} {i : Fin m} :
    rho G α = some i ↔ RedWhole G α i ∧ ∀ j < i, ¬ RedWhole G α j := by
  unfold rho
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

theorem rho_eq_none {α : Fin d → ℕ} : rho G α = none ↔ ∀ i, ¬ RedWhole G α i := by
  unfold rho
  split_ifs with h
  · simp only [reduceCtorEq, false_iff, not_forall, not_not]; exact h
  · simp only [true_iff]; push Not at h; exact h

theorem sl_indep {S S' : Tmpl d} (h : S.α = S'.α) {i : Fin m} (hb : ∃ q, G.b i q ≠ 0) :
    sl G S i = sl G S' i := by
  obtain ⟨q1, hq1, hs1, -⟩ := sl_cst_eq (S := S) hb
  obtain ⟨q2, hq2, hs2, -⟩ := sl_cst_eq (S := S') hb
  have a1 := sl_le (S := S') hq1
  have a2 := sl_le (S := S) hq2
  rw [← h] at a1 hs2
  omega

/-- One step of the chain of slopes. -/
noncomputable def chainStep (G : Game d m) (α : Fin d → ℕ) : Fin d → ℕ :=
  match rho G α with
  | some i => fun p => α p + sl G ⟨α, 0⟩ i * G.a i p - sl G ⟨α, 0⟩ i * G.b i p
  | none => α

theorem valid_redWhole_sym {S : Tmpl d} (hv : Valid S) {i : Fin m} (h : RedWhole G S.α i) :
    SymApplies G S i := by
  intro p hp; rw [h p hp]; simpa using hv p hp

theorem rho_of_long {S : Tmpl d} (hv : Valid S) {i : Fin m} (hk : kind G Θ S = .long i) :
    rho G S.α = some i := by
  obtain ⟨hf, hw, -, -, -⟩ := kind_long hk
  rw [rho_eq_some]
  refine ⟨hw, fun j hj hwj => ?_⟩
  exact ((firstSym_eq_some G).1 hf).2 j hj (valid_redWhole_sym hv hwj)

theorem rho_of_halt {S : Tmpl d} (hv : Valid S) (hk : kind G Θ S = .halt) :
    rho G S.α = none := by
  rw [rho_eq_none]
  intro i hw
  exact (firstSym_eq_none G).1 (kind_halt hk) i (valid_redWhole_sym hv hw)

theorem next_alpha_long {S : Tmpl d} (hv : Valid S) {i : Fin m} (hk : kind G Θ S = .long i) :
    (next G Θ S).α = chainStep G S.α := by
  rw [next_long hk]
  unfold chainStep
  rw [rho_of_long hv hk]
  obtain ⟨-, -, -, hb, -⟩ := kind_long hk
  rw [sl_indep (S := S) (S' := ⟨S.α, 0⟩) rfl hb]

theorem traj_alpha (hlow : G.LowestTerms) {S0 : Tmpl d} (hv0 : Valid S0) :
    ∀ t, (traj G Θ S0 t).α = (chainStep G)^[nLong G Θ S0 t] S0.α
  | 0 => by simp [nLong, traj]
  | t + 1 => by
    rw [nLong_succ]
    show (next G Θ (traj G Θ S0 t)).α = _
    by_cases hl : IsLong (kind G Θ (traj G Θ S0 t))
    · obtain ⟨i, hi⟩ := id hl
      rw [if_pos hl, next_alpha_long (valid_traj hlow hv0 t) hi, traj_alpha hlow hv0 t,
        Function.iterate_succ_apply']
    · rw [if_neg hl, Nat.add_zero, next_alpha_of_not_long (fun i hi => hl ⟨i, hi⟩),
        traj_alpha hlow hv0 t]

theorem chain_rho_before (hlow : G.LowestTerms) {S0 : Tmpl d} (hv0 : Valid S0) :
    ∀ t, ∀ k < nLong G Θ S0 t, rho G ((chainStep G)^[k] S0.α) ≠ none
  | 0 => by intro k hk; simp [nLong] at hk
  | t + 1 => by
    intro k hk
    rw [nLong_succ] at hk
    by_cases hl : IsLong (kind G Θ (traj G Θ S0 t))
    · rw [if_pos hl] at hk
      rcases Nat.lt_or_ge k (nLong G Θ S0 t) with h | h
      · exact chain_rho_before hlow hv0 t k h
      · obtain ⟨i, hi⟩ := hl
        have hk' : k = nLong G Θ S0 t := by omega
        rw [hk', ← traj_alpha hlow hv0 t, rho_of_long (valid_traj hlow hv0 t) hi]
        simp
    · rw [if_neg hl] at hk
      exact chain_rho_before hlow hv0 t k (by omega)

theorem ev_const (f : ℕ → ℕ) (hmono : Monotone f) (B : ℕ) (hB : ∀ t, f t ≤ B) :
    ∃ T0, ∀ t ≥ T0, f t = f T0 := by
  by_contra h
  push Not at h
  have : ∀ k, ∃ t, k ≤ f t := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨t', ht', hne⟩ := h t
      exact ⟨t', by have := hmono ht'; omega⟩
  obtain ⟨t, ht⟩ := this (B + 1)
  have := hB t
  omega

/-! ### One residue class -/

/-- The starting vector `μ + x e_{p0}`. -/
def startVec (μ : Fin d → ℕ) (p0 : Fin d) (x : ℕ) : Fin d → ℕ :=
  fun p => μ p + if p = p0 then x else 0

/-- The starting template of the class `x = P z + r`. -/
def startT (μ : Fin d → ℕ) (p0 : Fin d) (P r : ℕ) : Tmpl d :=
  ⟨fun p => if p = p0 then P else 0, fun p => ((μ p + if p = p0 then r else 0 : ℕ) : ℤ)⟩

theorem eval_startT (μ : Fin d → ℕ) (p0 : Fin d) (P r z : ℕ) :
    evalN (startT μ p0 P r) z = startVec μ p0 (P * z + r) := by
  funext p
  unfold evalN startT startVec
  simp only
  split_ifs with h
  · rw [show (P : ℤ) * z + ((μ p + r : ℕ) : ℤ) = ((μ p + (P * z + r) : ℕ) : ℤ) by push_cast; ring]
    rfl
  · rw [show ((0 : ℕ) : ℤ) * z + ((μ p + 0 : ℕ) : ℤ) = ((μ p + 0 : ℕ) : ℤ) by push_cast; ring]
    rfl

theorem valid_startT (μ : Fin d → ℕ) (p0 : Fin d) (P r : ℕ) : Valid (startT μ p0 P r) := by
  intro p _; unfold startT; positivity

/-- The common slope of the fast classes (in units of `x`). -/
noncomputable def slope (G : Game d m) (P : ℕ) (p0 : Fin d) : Fin d → ℚ :=
  if h : ∃ k, rho G ((chainStep G)^[k] (fun p => if p = p0 then P else 0)) = none then
    fun p => ((chainStep G)^[Nat.find h] (fun p => if p = p0 then P else 0) p : ℚ) / P
  else 0

theorem slope_nonneg (G : Game d m) (P : ℕ) (p0 : Fin d) (p : Fin d) : 0 ≤ slope G P p0 p := by
  unfold slope; split_ifs
  · positivity
  · simp

variable (hlow : G.LowestTerms) (hΘ : ∀ j p, G.b j p ≤ Θ) {C : ℕ} (hC : ∀ j p, G.a j p ≤ C)
  (hC1 : 1 ≤ C)
include hlow hΘ hC hC1

theorem class_dichotomy (μ : Fin d → ℕ) (p0 : Fin d) (P : ℕ) (hP : P = Θ.factorial ^ (2 ^ m))
    (r : ℕ) : ∃ X E : ℕ,
    (∃ R : ℕ, ∃ β : Fin d → ℚ, ∃ L : List (Fin m), ∀ x, X ≤ x → x % P = r → ∃ n,
      choice G (startVec μ p0 x) n = none ∧ runsUpTo G (startVec μ p0 x) n ≤ R ∧
      runSeq G (startVec μ p0 x) n = L ∧
      ∀ p, (exec G (startVec μ p0 x) n p : ℚ) = slope G P p0 p * x + β p) ∨
    (∀ x, X ≤ x → x % P = r → ∀ n, choice G (startVec μ p0 x) n = none →
      x ≤ E * runsUpTo G (startVec μ p0 x) n) := by
  set S0 := startT μ p0 P r with hS0
  have hv0 : Valid S0 := valid_startT μ p0 P r
  have hPpos : 0 < P := by rw [hP]; exact pow_pos (Nat.factorial_pos _) _
  have h0 : ∀ p, Θ.factorial ^ (2 ^ m) ∣ S0.α p := by
    intro p; simp only [hS0, startT]; split_ifs
    · rw [hP]
    · exact dvd_zero _
  have hxz : ∀ x, x % P = r → startVec μ p0 x = evalN S0 (x / P) := by
    intro x hx
    rw [hS0, eval_startT, ← hx, Nat.div_add_mod]
  have hzge : ∀ x Z, P * Z ≤ x → Z ≤ x / P := fun x Z h =>
    (Nat.le_div_iff_mul_le hPpos).2 (by rw [Nat.mul_comm]; exact h)
  by_cases hterm : ∃ t, ¬ Active (kind G Θ (traj G Θ S0 t))
  · set T := Nat.find hterm with hTdef
    have hTn : ¬ Active (kind G Θ (traj G Θ S0 T)) := Nat.find_spec hterm
    have hTact : ∀ t < T, Active (kind G Θ (traj G Θ S0 t)) := fun t ht => by
      have := Nat.find_min hterm ht; push Not at this; exact this
    set Zm := (Finset.range (T + 1)).sup (fun t => bigZ Θ (traj G Θ S0 t)) with hZm
    have hZm : ∀ t ≤ T, bigZ Θ (traj G Θ S0 t) ≤ Zm := fun t ht =>
      Finset.le_sup (f := fun t => bigZ Θ (traj G Θ S0 t)) (Finset.mem_range.2 (by omega))
    have hfol : ∀ z, Zm ≤ z → Follows G Θ S0 z T := fun z hz t ht =>
      ⟨(hZm t ht.le).trans hz, hTact t ht⟩
    refine ⟨P * Zm, 0, ?_⟩
    rcases hk : kind G Θ (traj G Θ S0 T) with i | i | _ | i | _
    · exact absurd ⟨i, Or.inl hk⟩ hTn
    · exact absurd ⟨i, Or.inr hk⟩ hTn
    · -- halts: fast
      left
      set αT := (traj G Θ S0 T).α
      set βT := (traj G Θ S0 T).β
      have hL : ∃ L : List (Fin m), ∀ z, Zm ≤ z → runSeq G (evalN S0 z) (rt G Θ S0 z T) = L := by
        rcases Nat.eq_zero_or_pos T with hT0 | hT0
        · exact ⟨[], fun z _ => by rw [hT0]; rfl⟩
        · obtain ⟨i0, -⟩ := hTact 0 hT0
          exact ⟨symSeq G Θ S0 i0 T, fun z hz => runSeq_rt hlow hΘ hv0 i0 T (hfol z hz)⟩
      obtain ⟨L, hL⟩ := hL
      refine ⟨T, fun p => (βT p : ℚ) - (αT p : ℚ) * r / P, L, fun x hxX hxr => ?_⟩
      set z := x / P with hzdef
      have hz : Zm ≤ z := hzge x Zm hxX
      rw [hxz x hxr]
      refine ⟨rt G Θ S0 z T, ?_, runs_le hlow hΘ hv0 (hfol z hz), hL z hz, ?_⟩
      · unfold choice
        rw [sim_many hlow hΘ hv0 T (hfol z hz)]
        exact firstApp_none_of_sym (valid_traj hlow hv0 T) (kind_halt hk)
      · intro p
        rw [sim_many hlow hΘ hv0 T (hfol z hz)]
        have hc := (eval_cast (valid_traj hlow hv0 T) ((hZm T le_rfl).trans hz) p).1
        have hcq : (evalN (traj G Θ S0 T) z p : ℚ) = (αT p : ℚ) * z + βT p := by
          exact_mod_cast hc
        rw [hcq]
        -- the slope
        have hα : αT = (chainStep G)^[nLong G Θ S0 T] S0.α := traj_alpha hlow hv0 T
        have hnone : rho G ((chainStep G)^[nLong G Θ S0 T] S0.α) = none := by
          rw [← hα]; exact rho_of_halt (valid_traj hlow hv0 T) hk
        have hex : ∃ k, rho G ((chainStep G)^[k] (fun p => if p = p0 then P else 0)) = none :=
          ⟨_, hnone⟩
        have hJ : Nat.find hex = nLong G Θ S0 T := by
          apply le_antisymm (Nat.find_min' hex hnone)
          by_contra hlt
          push Not at hlt
          exact chain_rho_before hlow hv0 T _ hlt (Nat.find_spec hex)
        have hsl : slope G P p0 p = (αT p : ℚ) / P := by
          unfold slope; rw [dif_pos hex, hJ, hα]; rfl
        rw [hsl]
        have hxq : (x : ℚ) = P * z + r := by
          rw [← hxr, hzdef]; exact_mod_cast (Nat.div_add_mod x P).symm
        have hPq : (P : ℚ) ≠ 0 := by exact_mod_cast hPpos.ne'
        rw [hxq]
        field_simp
        ring
    · -- diverges: slow (never halts)
      right
      intro x hxX hxr n hn
      exfalso
      set z := x / P
      have hz : Zm ≤ z := hzge x Zm hxX
      rw [hxz x hxr] at hn
      exact diverge_never_halts hlow hΘ hv0 (hfol z hz) hk ((hZm T le_rfl).trans hz) n hn
    · exact absurd hk (not_stuck hlow hΘ hv0 h0 T)
  · push Not at hterm
    have hmono : Monotone (nLong G Θ S0) := by
      apply monotone_nat_of_le_succ
      intro t; rw [nLong_succ]; omega
    obtain ⟨T0, hT0⟩ := ev_const (nLong G Θ S0) hmono (2 ^ m)
      (fun t => by have := nLong_bound hlow hΘ hv0 t; omega)
    have hS : ∀ s, ∃ i, kind G Θ (traj G Θ S0 (T0 + s)) = .single i := by
      intro s
      obtain ⟨i, hi | hi⟩ := hterm (T0 + s)
      · exact ⟨i, hi⟩
      · exfalso
        have h1 := hT0 (T0 + s + 1) (by omega)
        have h2 := hT0 (T0 + s) (by omega)
        rw [nLong_succ, if_pos ⟨i, hi⟩] at h1
        omega
    obtain ⟨Q, E, hQE⟩ := slow_tail hlow hΘ hC hC1 hv0 hterm T0 hS
    refine ⟨P * (Q + 1), P * E + P, Or.inr fun x hxX hxr n hn => ?_⟩
    set z := x / P with hzdef
    have hz : Q + 1 ≤ z := hzge x (Q + 1) hxX
    unfold choice at hn
    rw [hxz x hxr] at hn ⊢
    have h1 := hQE z (by omega) n hn
    set R := runsUpTo G (evalN S0 z) n
    have hR : 1 ≤ R := by
      rcases Nat.eq_zero_or_pos R with h | h
      · rw [h] at h1; omega
      · exact h
    have hx : x = P * z + r := by rw [← hxr, hzdef]; exact (Nat.div_add_mod x P).symm
    have hr : r < P := by rw [← hxr]; exact Nat.mod_lt x hPpos
    have h2 : P * z ≤ P * (E * R) := Nat.mul_le_mul_left P h1
    have h3 : P ≤ P * R := Nat.le_mul_of_pos_right P hR
    calc x = P * z + r := hx
      _ ≤ P * (E * R) + P * R := by omega
      _ = (P * E + P) * R := by ring

omit hlow hΘ hC hC1 in
/-- **Theorem 6 (the gap).** For a lowest-terms game started at `μ + x e_{p0}` there are a
period `P > 0`, a bound `X`, a constant `E` and a slope vector `α ≥ 0` such that each residue
class `r` of `x` modulo `P` is fast or slow for all `x ≥ X` in it:
* fast: the game halts, with at most `R` runs whose fractions form a list `L`, at the vector
  `α x + β` (`R`, `L` and `β` depending only on the class);
* slow: every halting time has at least `x / E` runs before it (the game may never halt). -/
theorem gap (G : Game d m) (hlow : G.LowestTerms) (μ : Fin d → ℕ) (p0 : Fin d) :
    ∃ P > 0, ∃ X E : ℕ, ∃ α : Fin d → ℚ, (∀ p, 0 ≤ α p) ∧ ∀ r < P,
      (∃ R : ℕ, ∃ β : Fin d → ℚ, ∃ L : List (Fin m), ∀ x, X ≤ x → x % P = r → ∃ n,
        choice G (startVec μ p0 x) n = none ∧ runsUpTo G (startVec μ p0 x) n ≤ R ∧
        runSeq G (startVec μ p0 x) n = L ∧
        ∀ p, (exec G (startVec μ p0 x) n p : ℚ) = α p * x + β p) ∨
      (∀ x, X ≤ x → x % P = r → ∀ n, choice G (startVec μ p0 x) n = none →
        x ≤ E * runsUpTo G (startVec μ p0 x) n) := by
  set Θ := 1 + ∑ j, ∑ p, G.b j p
  set C := 1 + ∑ j, ∑ p, G.a j p
  have hΘ : ∀ j p, G.b j p ≤ Θ := by
    intro j p
    have h1 := Finset.single_le_sum (f := fun p => G.b j p) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ p)
    have h2 := Finset.single_le_sum (f := fun j => ∑ p, G.b j p) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    omega
  have hC : ∀ j p, G.a j p ≤ C := by
    intro j p
    have h1 := Finset.single_le_sum (f := fun p => G.a j p) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ p)
    have h2 := Finset.single_le_sum (f := fun j => ∑ p, G.a j p) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    omega
  have hC1 : 1 ≤ C := by omega
  set P := Θ.factorial ^ (2 ^ m) with hP
  have hPpos : 0 < P := pow_pos (Nat.factorial_pos _) _
  have hcl := fun r => class_dichotomy hlow hΘ hC hC1 μ p0 P hP r
  choose Xf Ef hf using hcl
  refine ⟨P, hPpos, ∑ r ∈ Finset.range P, Xf r, ∑ r ∈ Finset.range P, Ef r, slope G P p0,
    slope_nonneg G P p0, fun r hr => ?_⟩
  have hX : Xf r ≤ ∑ r ∈ Finset.range P, Xf r :=
    Finset.single_le_sum (f := Xf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hr)
  have hE : Ef r ≤ ∑ r ∈ Finset.range P, Ef r :=
    Finset.single_le_sum (f := Ef) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hr)
  rcases hf r with ⟨R, β, L, h⟩ | h
  · exact Or.inl ⟨R, β, L, fun x hx hxr => h x (hX.trans hx) hxr⟩
  · refine Or.inr fun x hx hxr n hn => ?_
    exact (h x (hX.trans hx) hxr n hn).trans (Nat.mul_le_mul_right _ hE)

end FractranRunsGap
