import FractranRunsGap.Basic

/-!
# Lemma 1: long runs go down the list

For any game (kept primes allowed), under FRACTRAN's order: if a run of fraction `i` is
followed by a fraction `j < i`, the run has length at most `Θ`, the largest denominator
exponent.
-/

namespace FractranRunsGap

variable {d m : ℕ} {G : Game d m} {N : ℕ}

/-- Along a run of `i`, a prime that `i` strictly increases has exponent at least the length
of the run so far. -/
theorem runLen_le_of_increasing (C : Computation G N) {i : Fin m} {p : Fin d}
    (hp : G.b i p < G.a i p) : ∀ s ≤ N, runLen C.c i s ≤ C.v s p := by
  intro s
  induction s with
  | zero => intro _; simp [runLen]
  | succ s ih =>
    intro hs
    have hsN : s < N := hs
    have ih' := ih (Nat.le_of_lt hsN)
    simp only [runLen]
    split_ifs with h
    · have := C.next s hsN p
      rw [h] at this
      omega
    · exact Nat.zero_le _

/-- **Lemma 1.** If step `t` uses a fraction earlier than `i`, then the run of `i` that ended
just before has length at most `Θ`. -/
theorem lemma1 (C : Computation G N) {Θ : ℕ} (hΘ : ∀ j p, G.b j p ≤ Θ) {i : Fin m} {t : ℕ}
    (ht : t < N) (hlt : C.c t < i) : runLen C.c i t ≤ Θ := by
  cases t with
  | zero => simp [runLen]
  | succ s =>
    simp only [runLen]
    split_ifs with hs
    · -- step `s` used `i`, step `s+1` uses `j = C.c (s+1) < i`
      have hsN : s < N := by omega
      have hnot : ¬ G.Applies (C.c (s + 1)) (C.v s) := by
        apply C.first s hsN; rw [hs]; exact hlt
      have hyes : G.Applies (C.c (s + 1)) (C.v (s + 1)) := C.applies (s + 1) ht
      simp only [Game.Applies, not_forall, not_le] at hnot
      obtain ⟨p, hp⟩ := hnot
      have h1 := hyes p
      have hnext := C.next s hsN p
      rw [hs] at hnext
      have hinc : G.b i p < G.a i p := by omega
      have hrun := runLen_le_of_increasing C hinc s (Nat.le_of_lt hsN)
      have := hΘ (C.c (s + 1)) p
      omega
    · exact Nat.zero_le _

end FractranRunsGap
