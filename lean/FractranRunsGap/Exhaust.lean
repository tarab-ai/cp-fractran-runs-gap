import FractranRunsGap.Segment
import FractranRunsGap.RunSeq

/-!
# The exhaustive clock

One step of the exhaustive clock takes the first fraction that applies and uses it as many
times as it applies.  When no run of a computation is cut short by an earlier fraction
(`NoCut`), the steps of the exhaustive clock are the runs of FRACTRAN's order.
-/

namespace FractranRunsGap

open Classical Finset

variable {d m : ℕ} (G : Game d m)

/-- Fraction `i` used `k` times. -/
def applyN (i : Fin m) (v : Fin d → ℕ) : ℕ → Fin d → ℕ
  | 0 => v
  | k + 1 => fun p => applyN i v k p - G.b i p + G.a i p

/-- One step of the exhaustive clock from `v`, with fraction `i`, to `v'`. -/
def ExStep (v : Fin d → ℕ) (i : Fin m) (v' : Fin d → ℕ) : Prop :=
  firstApp G v = some i ∧ ∃ k, 0 < k ∧ (∀ j < k, G.Applies i (applyN G i v j)) ∧
    ¬ G.Applies i (applyN G i v k) ∧ v' = applyN G i v k

/-- The exhaustive clock goes from `v` to `v'` using the fractions `L`, in order. -/
inductive ExRun : (Fin d → ℕ) → List (Fin m) → (Fin d → ℕ) → Prop
  | nil (v : Fin d → ℕ) : ExRun v [] v
  | cons {v v1 v' : Fin d → ℕ} {i : Fin m} {L : List (Fin m)} :
      ExStep G v i v1 → ExRun v1 L v' → ExRun v (i :: L) v'

variable {G}

/-- The exhaustive clock is deterministic. -/
theorem ExStep.det {v v1 v2 : Fin d → ℕ} {i j : Fin m} (h1 : ExStep G v i v1)
    (h2 : ExStep G v j v2) : i = j ∧ v1 = v2 := by
  obtain ⟨f1, k1, -, a1, n1, e1⟩ := h1
  obtain ⟨f2, k2, -, a2, n2, e2⟩ := h2
  have hij : i = j := by rw [f1] at f2; exact Option.some.inj f2
  subst hij
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy k1 k2 with h | h | h
  · exact absurd (a2 k1 h) n1
  · subst h; rw [e1, e2]
  · exact absurd (a1 k2 h) n2

theorem exec_eq_applyN {v : Fin d → ℕ} {i : Fin m} {k : ℕ}
    (h : ∀ j < k, choice G v j = some i) : ∀ j ≤ k, exec G v j = applyN G i v j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [exec_succ, ih (by omega), step_of_some G (by rw [← ih (by omega)]; exact h j (by omega))]
    rfl

theorem runSeq_const {v : Fin d → ℕ} {i : Fin m} :
    ∀ k, 0 < k → (∀ j < k, choice G v j = some i) → runSeq G v k = [i] := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : RunStart G v 0 := ⟨by rw [h 0 (by omega)]; simp, Or.inl rfl⟩
      simp [runSeq, this, h 0 (by omega)]
    · have hns : ¬ RunStart G v k := by
        rintro ⟨-, h0 | h1⟩
        · omega
        · exact h1 (by rw [h k (by omega), h (k - 1) (by omega)])
      simp only [runSeq, hns, if_false, List.append_nil]
      exact ih hk (fun j hj => h j (by omega))

theorem runStart_shift {v : Fin d → ℕ} {k n : ℕ} (hn : 0 < n) :
    RunStart G v (k + n) ↔ RunStart G (exec G v k) n := by
  unfold RunStart
  rw [choice_add, show k + n - 1 = k + (n - 1) by omega, choice_add]
  constructor
  · rintro ⟨a, b | b⟩
    · omega
    · exact ⟨a, Or.inr b⟩
  · rintro ⟨a, b | b⟩
    · omega
    · exact ⟨a, Or.inr b⟩

theorem runSeq_append {v : Fin d → ℕ} {k : ℕ} (h0 : RunStart G v k ↔ RunStart G (exec G v k) 0) :
    ∀ n, runSeq G v (k + n) = runSeq G v k ++ runSeq G (exec G v k) n := by
  intro n
  induction n with
  | zero => simp [runSeq]
  | succ n ih =>
    rw [← Nat.add_assoc, runSeq, ih, runSeq, List.append_assoc]
    congr 2
    have hs : RunStart G v (k + n) ↔ RunStart G (exec G v k) n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact h0
      · exact runStart_shift hn
    rw [choice_add]
    by_cases hr : RunStart G (exec G v k) n
    · rw [if_pos (hs.2 hr), if_pos hr]
    · rw [if_neg (fun h => hr (hs.1 h)), if_neg hr]

/-- If no run is cut short, the game does not halt on the way and halts at the end, then the
exhaustive clock goes through the same fractions, run by run, to the same end. -/
theorem exRun_of_nocut : ∀ (N : ℕ) (v : Fin d → ℕ), NoCut G v N →
    (∀ t < N, choice G v t ≠ none) → firstApp G (exec G v N) = none →
    ExRun G v (runSeq G v N) (exec G v N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro v hnc hlive hend
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ExRun.nil _
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (hlive 0 hN)
  have hex : ∃ k, 0 < k ∧ choice G v k ≠ some i := ⟨N, hN, by
    unfold choice; rw [hend]; simp⟩
  set k := Nat.find hex with hkdef
  have hk := Nat.find_spec hex
  have hmin : ∀ j, 0 < j → j < k → choice G v j = some i := by
    intro j hj hjk; by_contra hc; exact Nat.find_min hex hjk ⟨hj, hc⟩
  have hall : ∀ j < k, choice G v j = some i := by
    intro j hj; rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact hi
    · exact hmin j hj0 hj
  have hkN : k ≤ N := Nat.find_min' hex ⟨hN, by unfold choice; rw [hend]; simp⟩
  have hap := exec_eq_applyN hall
  -- the step
  have hstep : ExStep G v i (exec G v k) := by
    refine ⟨hi, k, hk.1, fun j hj => ?_, ?_, hap k le_rfl⟩
    · have := hall j hj
      unfold choice at this
      rw [hap j hj.le] at this
      exact ((firstApp_eq_some G).1 this).1
    · rw [← hap k le_rfl]
      rcases hnc (k - 1) (by omega) i (hall (k - 1) (by omega)) with h | h
      · rw [show k - 1 + 1 = k by omega] at h; exact absurd h hk.2
      · rwa [show k - 1 + 1 = k by omega] at h
  -- the rest
  have hrest := ih (N - k) (by omega) (exec G v k)
    (fun t ht j hj => by
      have := hnc (k + t) (by omega) j (by rw [choice_add]; exact hj)
      rwa [show k + t + 1 = k + (t + 1) by omega, choice_add, exec_add] at this)
    (fun t ht => by rw [← choice_add]; exact hlive _ (by omega))
    (by rw [← exec_add, Nat.add_sub_cancel' hkN]; exact hend)
  rw [← exec_add, Nat.add_sub_cancel' hkN] at hrest
  have h0 : RunStart G v k ↔ RunStart G (exec G v k) 0 := by
    unfold RunStart
    rw [← choice_add, Nat.add_zero]
    constructor
    · rintro ⟨a, -⟩; exact ⟨a, Or.inl rfl⟩
    · rintro ⟨a, -⟩
      refine ⟨a, Or.inr ?_⟩
      rw [hall (k - 1) (by omega)]; exact hk.2
  have hseq := runSeq_append h0 (N - k)
  rw [Nat.add_sub_cancel' hkN, runSeq_const k hk.1 hall] at hseq
  rw [hseq]
  exact ExRun.cons hstep hrest

theorem runSeq_length (v : Fin d → ℕ) : ∀ n, (runSeq G v n).length = runsUpTo G v n := by
  intro n
  induction n with
  | zero => simp [runSeq, runsUpTo]
  | succ n ih =>
    unfold runsUpTo
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [runSeq, List.length_append]
    rw [ih]
    unfold runsUpTo
    by_cases h : RunStart G v n
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp h.1
      rw [hi]; simp
    · rw [if_neg h, if_neg h]; simp

/-- A segment that ends where the game halts is also a run of the exhaustive clock, through the
same fractions, with as many steps as runs. -/
theorem Seg.exRun {v v' : Fin d → ℕ} {n r : ℕ} (h : Seg G v n r v')
    (hend : firstApp G v' = none) :
    ExRun G v (runSeq G v n) v' ∧ (runSeq G v n).length ≤ r := by
  have := exRun_of_nocut n v h.nocut h.live (by rw [h.exec_eq]; exact hend)
  rw [h.exec_eq] at this
  exact ⟨this, (runSeq_length v n).symm ▸ h.runs_le⟩

end FractranRunsGap
