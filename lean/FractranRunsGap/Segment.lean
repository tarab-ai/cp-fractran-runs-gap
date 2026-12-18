import FractranRunsGap.Simulate

/-!
# Segments of a computation

`Seg G v n r v'`: from `v`, `n` steps lead to `v'`, the game does not halt on the way, at most
`r` runs start, and every run that ends inside the segment ends because its fraction stops
applying (no earlier fraction cuts in).
-/

namespace FractranRunsGap

open Classical Finset

variable {d m : ℕ} (G : Game d m)

/-- Every change of fraction inside the first `n` steps happens because the old fraction no
longer applies. -/
def NoCut (v : Fin d → ℕ) (n : ℕ) : Prop :=
  ∀ t < n, ∀ i, choice G v t = some i →
    choice G v (t + 1) = some i ∨ ¬ G.Applies i (exec G v (t + 1))

structure Seg (v : Fin d → ℕ) (n r : ℕ) (v' : Fin d → ℕ) : Prop where
  exec_eq : exec G v n = v'
  runs_le : runsUpTo G v n ≤ r
  nocut : NoCut G v n
  live : ∀ t < n, choice G v t ≠ none

variable {G}

theorem choice_add (v : Fin d → ℕ) (n t : ℕ) :
    choice G v (n + t) = choice G (exec G v n) t := by
  unfold choice; rw [exec_add]

theorem runsUpTo_add (v : Fin d → ℕ) (n1 n2 : ℕ) :
    runsUpTo G v (n1 + n2) ≤ runsUpTo G v n1 + runsUpTo G (exec G v n1) n2 := by
  unfold runsUpTo
  rw [Finset.range_add, Finset.filter_union]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  rw [Finset.filter_map, Finset.card_map]
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_range, Function.comp_apply,
    addLeftEmbedding_apply] at ht ⊢
  refine ⟨ht.1, ?_⟩
  have h1 := ht.2
  unfold RunStart at h1 ⊢
  rw [choice_add] at h1
  refine ⟨h1.1, ?_⟩
  rcases h1.2 with h | h
  · left; omega
  · rcases Nat.eq_zero_or_pos t with h0 | h0
    · left; exact h0
    · right
      rw [show n1 + t - 1 = n1 + (t - 1) by omega, choice_add] at h
      exact h

theorem Seg.comp {v v1 v2 : Fin d → ℕ} {n1 n2 r1 r2 : ℕ} (h1 : Seg G v n1 r1 v1)
    (h2 : Seg G v1 n2 r2 v2) : Seg G v (n1 + n2) (r1 + r2) v2 := by
  have e1 := h1.exec_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [exec_add, e1, h2.exec_eq]
  · exact (runsUpTo_add v n1 n2).trans (by rw [e1]; exact Nat.add_le_add h1.runs_le h2.runs_le)
  · intro t ht i hi
    rcases Nat.lt_or_ge t n1 with h | h
    · exact h1.nocut t h i hi
    · have := h2.nocut (t - n1) (by omega) i (by rw [← e1, ← choice_add, Nat.add_sub_cancel' h]; exact hi)
      rw [← e1, ← choice_add, ← exec_add, show n1 + (t - n1 + 1) = t + 1 by omega] at this
      exact this
  · intro t ht
    rcases Nat.lt_or_ge t n1 with h | h
    · exact h1.live t h
    · have := h2.live (t - n1) (by omega)
      rwa [← e1, ← choice_add, Nat.add_sub_cancel' h] at this

theorem Seg.mono {v v' : Fin d → ℕ} {n r r' : ℕ} (h : Seg G v n r v') (hr : r ≤ r') :
    Seg G v n r' v' := ⟨h.exec_eq, h.runs_le.trans hr, h.nocut, h.live⟩

theorem Seg.cast {v v' : Fin d → ℕ} {n n' r r' : ℕ} (h : Seg G v n r v') (hn : n = n')
    (hr : r = r') : Seg G v n' r' v' := by subst hn hr; exact h

theorem Seg.refl (v : Fin d → ℕ) : Seg G v 0 0 v :=
  ⟨rfl, by simp [runsUpTo], fun t ht => absurd ht (Nat.not_lt_zero _),
    fun t ht => absurd ht (Nat.not_lt_zero _)⟩

/-- A run of one fraction along prescribed states, ending because the fraction stops applying. -/
theorem Seg.run (u : ℕ → Fin d → ℕ) (i : Fin m) (n : ℕ)
    (hfirst : ∀ t < n, firstApp G (u t) = some i)
    (hstep : ∀ t < n, ∀ p, u (t + 1) p = u t p - G.b i p + G.a i p)
    (hend : 0 < n → ¬ G.Applies i (u n)) : Seg G (u 0) n 1 (u n) := by
  have hex : ∀ t ≤ n, exec G (u 0) t = u t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [exec_succ, ih (by omega), step_of_some G (hfirst t (by omega))]
      funext p; rw [hstep t (by omega) p]
  have hch : ∀ t < n, choice G (u 0) t = some i := fun t ht => by
    unfold choice; rw [hex t ht.le]; exact hfirst t ht
  refine ⟨hex n le_rfl, ?_, ?_, fun t ht => by rw [hch t ht]; simp⟩
  · unfold runsUpTo
    apply (Finset.card_le_card (t := {0}) ?_).trans (by simp)
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    simp only [Finset.mem_singleton]
    by_contra h0
    unfold RunStart at ht
    rcases ht.2.2 with h | h
    · exact h0 h
    · rw [hch t ht.1, hch (t - 1) (by omega)] at h; exact h rfl
  · intro t ht j hj
    rw [hch t ht] at hj
    cases hj
    rcases Nat.lt_or_ge (t + 1) n with h | h
    · left; exact hch (t + 1) h
    · right
      rw [show t + 1 = n by omega, hex n le_rfl]
      exact hend (by omega)

end FractranRunsGap
