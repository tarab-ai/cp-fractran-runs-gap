import FractranRunsGap.Reduced

/-!
# The sequence of fractions of the runs

On a fast class the fractions of the successive runs form a list that does not depend on `x`.
-/

namespace FractranRunsGap

open Classical Finset

variable {d m : ℕ} {G : Game d m} {Θ : ℕ}

/-- The fractions of the runs that start before time `n`, in order. -/
noncomputable def runSeq (G : Game d m) (v : Fin d → ℕ) : ℕ → List (Fin m)
  | 0 => []
  | n + 1 => runSeq G v n ++ if RunStart G v n then (choice G v n).toList else []

/-- The fractions of the symbolic steps, with repetitions of neighbours merged. -/
noncomputable def symSeq (G : Game d m) (Θ : ℕ) (S0 : Tmpl d) (dflt : Fin m) : ℕ → List (Fin m)
  | 0 => []
  | t + 1 => symSeq G Θ S0 dflt t ++
      if t = 0 ∨ (kind G Θ (traj G Θ S0 t)).idx dflt ≠ (kind G Θ (traj G Θ S0 (t - 1))).idx dflt
      then [(kind G Θ (traj G Θ S0 t)).idx dflt] else []

theorem len_pos {S : Tmpl d} {z : ℕ} (hz : bigZ Θ S ≤ z) {i : Fin m}
    (hk : kind G Θ S = .single i ∨ kind G Θ S = .long i) : 1 ≤ len G Θ S z := by
  rcases hk with hk | hk
  · unfold len; rw [hk]
  · obtain ⟨-, hw, -, hb, hg⟩ := kind_long hk
    obtain ⟨q0, hq0, hs0, hc0⟩ := sl_cst_eq (S := S) hb
    have hs1 := sl_pos hw hb hg
    have hz' : (2 * bsum S + Θ + 1 : ℤ) ≤ z := by unfold bigZ at hz; exact_mod_cast hz
    have hbs : (0 : ℤ) ≤ bsum S := by positivity
    have hcabs : |cst G S i| ≤ bsum S := by
      rw [hc0]
      refine le_trans ?_ (abs_beta_le S q0)
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast Int.natAbs_ediv_le_natAbs _ _
    have hca := abs_le.mp hcabs
    have hsz : (1 : ℤ) ≤ sl G S i := by exact_mod_cast hs1
    have : (0 : ℤ) ≤ z := by positivity
    have h1 : (1 : ℤ) ≤ (sl G S i : ℤ) * z + cst G S i := by nlinarith
    have h2 : 1 ≤ ((sl G S i : ℤ) * z + cst G S i).toNat := by omega
    unfold len; rw [hk]; exact h2

variable (hlow : G.LowestTerms) (hΘ : ∀ j p, G.b j p ≤ Θ)
include hlow hΘ

theorem block_choice' {S0 : Tmpl d} (hv0 : Valid S0) {z T : ℕ} (hF : Follows G Θ S0 z T)
    {t : ℕ} (ht : t < T) {i : Fin m}
    (hk : kind G Θ (traj G Θ S0 t) = .single i ∨ kind G Θ (traj G Θ S0 t) = .long i) :
    ∀ n, rt G Θ S0 z t ≤ n → n < rt G Θ S0 z (t + 1) →
      firstApp G (exec G (evalN S0 z) n) = some i := by
  intro n h1 h2
  have hs := sim_many hlow hΘ hv0 t (fun t' ht' => hF t' (by omega))
  have := (sim_step hlow hΘ (valid_traj hlow hv0 t) (hF t ht).1 hk).1 (n - rt G Θ S0 z t)
    (by rw [rt_succ] at h2; omega)
  rw [← hs, ← exec_add, Nat.add_sub_cancel' h1] at this
  exact this

theorem runSeq_rt {S0 : Tmpl d} (hv0 : Valid S0) (dflt : Fin m) {z : ℕ} :
    ∀ T, Follows G Θ S0 z T → runSeq G (evalN S0 z) (rt G Θ S0 z T) = symSeq G Θ S0 dflt T
  | 0, _ => rfl
  | T + 1, hF => by
    have ih := runSeq_rt hv0 dflt T (fun t ht => hF t (by omega))
    obtain ⟨hz, i, hk⟩ := hF T (by omega)
    have hidx : (kind G Θ (traj G Θ S0 T)).idx dflt = i := by
      rcases hk with hk | hk <;> rw [hk] <;> rfl
    have hlen := len_pos hz hk
    have hblk := block_choice' hlow hΘ hv0 hF (by omega : T < T + 1) hk
    set c := if T = 0 ∨ (kind G Θ (traj G Θ S0 T)).idx dflt ≠
        (kind G Θ (traj G Θ S0 (T - 1))).idx dflt
      then [(kind G Θ (traj G Θ S0 T)).idx dflt] else [] with hc
    -- inner induction along the block
    have inner : ∀ k, 1 ≤ k → k ≤ len G Θ (traj G Θ S0 T) z →
        runSeq G (evalN S0 z) (rt G Θ S0 z T + k) = symSeq G Θ S0 dflt T ++ c := by
      intro k
      induction k with
      | zero => intro h; omega
      | succ k ihk =>
        intro _ hk2
        have hn1 : rt G Θ S0 z T + k < rt G Θ S0 z (T + 1) := by rw [rt_succ]; omega
        have hch := hblk (rt G Θ S0 z T + k) (by omega) hn1
        have e : runSeq G (evalN S0 z) (rt G Θ S0 z T + k + 1) =
            runSeq G (evalN S0 z) (rt G Θ S0 z T + k) ++
              (if RunStart G (evalN S0 z) (rt G Θ S0 z T + k) then
                (choice G (evalN S0 z) (rt G Θ S0 z T + k)).toList else []) := rfl
        rw [show rt G Θ S0 z T + (k + 1) = rt G Θ S0 z T + k + 1 by omega, e]
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0
          simp only [Nat.add_zero] at hch ⊢
          rw [ih]
          congr 1
          by_cases hT : T = 0
          · subst hT
            have : RunStart G (evalN S0 z) (rt G Θ S0 z 0) := by
              unfold RunStart choice; rw [hch]; simp [rt]
            rw [if_pos this, hc, if_pos (Or.inl rfl), hidx]
            unfold choice; rw [hch]; rfl
          · -- previous real step lies in block T - 1
            obtain ⟨hzp, ip, hkp⟩ := hF (T - 1) (by omega)
            have hlenp := len_pos hzp hkp
            have hrtT : rt G Θ S0 z T = rt G Θ S0 z (T - 1) + len G Θ (traj G Θ S0 (T - 1)) z := by
              rw [← rt_succ, Nat.sub_add_cancel (by omega)]
            have hprev := block_choice' hlow hΘ hv0 hF (by omega : T - 1 < T + 1) hkp
              (rt G Θ S0 z T - 1) (by omega) (by rw [Nat.sub_add_cancel (by omega)]; omega)
            have hidxp : (kind G Θ (traj G Θ S0 (T - 1))).idx dflt = ip := by
              rcases hkp with hkp | hkp <;> rw [hkp] <;> rfl
            rw [hc, hidx, hidxp]
            by_cases hne : i ≠ ip
            · have : RunStart G (evalN S0 z) (rt G Θ S0 z T) := by
                unfold RunStart choice; rw [hch, hprev]
                refine ⟨by simp, Or.inr ?_⟩
                intro h; exact hne (Option.some.inj h)
              rw [if_pos this, if_pos (Or.inr hne)]
              unfold choice; rw [hch]; rfl
            · push Not at hne
              have : ¬ RunStart G (evalN S0 z) (rt G Θ S0 z T) := by
                unfold RunStart choice; rw [hch, hprev, hne]
                rintro ⟨-, h | h⟩
                · omega
                · exact h rfl
              rw [if_neg this, if_neg]
              push Not; exact ⟨hT, hne⟩
        · rw [ihk (by omega) (by omega)]
          have : ¬ RunStart G (evalN S0 z) (rt G Θ S0 z T + k) := by
            have hp := hblk (rt G Θ S0 z T + k - 1) (by omega) (by omega)
            unfold RunStart choice; rw [hch, hp]
            rintro ⟨-, h | h⟩
            · omega
            · exact h rfl
          rw [if_neg this, List.append_nil]
    rw [rt_succ, inner _ hlen le_rfl]
    rfl

end FractranRunsGap
