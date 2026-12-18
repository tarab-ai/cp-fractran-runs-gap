import FractranRunsGap.Exec

/-!
# The symbolic machine for large inputs

A template `S` stands for the state `S.α p * z + S.β p` (prime `p`), for a parameter `z`.
Coordinates with `α p = 0` are constants, the others are large.  The symbolic machine
makes one step of FRACTRAN (`single`), or a whole run of a fraction whose length grows
linearly in `z` (`long`), or stops (`halt`, `diverge`, `stuck`).
-/

namespace FractranRunsGap

open Classical Finset

structure Tmpl (d : ℕ) where
  α : Fin d → ℕ
  β : Fin d → ℤ

inductive Kind (m : ℕ) where
  | single (i : Fin m)
  | long (i : Fin m)
  | halt
  | diverge (i : Fin m)
  | stuck

variable {d m : ℕ} (G : Game d m) (Θ : ℕ)

/-- The change of the exponent of `p` made by fraction `i`. -/
def Game.δ (i : Fin m) (p : Fin d) : ℤ := (G.a i p : ℤ) - G.b i p

/-- Fraction `j` applies to the constant coordinates of `S`. -/
def SymApplies (S : Tmpl d) (j : Fin m) : Prop := ∀ p, S.α p = 0 → (G.b j p : ℤ) ≤ S.β p

noncomputable def firstSym (S : Tmpl d) : Option (Fin m) :=
  if h : ∃ i, SymApplies G S i then some (Fin.find (fun i => SymApplies G S i) h) else none

theorem firstSym_eq_some {S : Tmpl d} {i : Fin m} :
    firstSym G S = some i ↔ SymApplies G S i ∧ ∀ j < i, ¬ SymApplies G S j := by
  unfold firstSym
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

theorem firstSym_eq_none {S : Tmpl d} : firstSym G S = none ↔ ∀ i, ¬ SymApplies G S i := by
  unfold firstSym
  split_ifs with h
  · simp only [reduceCtorEq, false_iff, not_forall, not_not]; exact h
  · simp only [true_iff]; push Not at h; exact h

/-- Every prime of the denominator of `i` is large: in the game restricted to the constant
coordinates, `i` is a whole number. -/
def RedWhole (α : Fin d → ℕ) (i : Fin m) : Prop := ∀ p, α p = 0 → G.b i p = 0

/-- An earlier fraction becomes applicable along the line of `i` within `Θ` steps. -/
def CutIn (S : Tmpl d) (i : Fin m) : Prop :=
  ∃ j < i, ∀ p, S.α p = 0 → (G.b j p : ℤ) ≤ S.β p + Θ * G.δ i p

/-- Every denominator exponent of `i` divides the slope of its prime. -/
def Good (α : Fin d → ℕ) (i : Fin m) : Prop := ∀ q, G.b i q ≠ 0 → G.b i q ∣ α q

noncomputable def kind (S : Tmpl d) : Kind m :=
  match firstSym G S with
  | none => .halt
  | some i =>
    if ¬ RedWhole G S.α i ∨ CutIn G Θ S i then .single i
    else if ∀ p, G.b i p = 0 then .diverge i
    else if Good G S.α i then .long i else .stuck

/-- The primes of the denominator of `i`. -/
def supp (i : Fin m) : Finset (Fin d) := univ.filter (fun q => G.b i q ≠ 0)

/-- The run length of `i` is governed by the lexicographically least of these keys. -/
def key (S : Tmpl d) (i : Fin m) (q : Fin d) : ℕ ×ₗ ℤ :=
  toLex (S.α q / G.b i q, S.β q / (G.b i q : ℤ))

noncomputable def lmin (S : Tmpl d) (i : Fin m) : ℕ ×ₗ ℤ :=
  if h : (supp G i).Nonempty then (supp G i).inf' h (key G S i) else toLex (0, 0)

/-- Slope and offset of the length of a long run. -/
noncomputable def sl (S : Tmpl d) (i : Fin m) : ℕ := (ofLex (lmin G S i)).1
noncomputable def cst (S : Tmpl d) (i : Fin m) : ℤ := (ofLex (lmin G S i)).2

noncomputable def next (S : Tmpl d) : Tmpl d :=
  match kind G Θ S with
  | .single i => ⟨S.α, fun p => S.β p + G.δ i p⟩
  | .long i => ⟨fun p => S.α p + sl G S i * G.a i p - sl G S i * G.b i p,
      fun p => S.β p + cst G S i * G.δ i p⟩
  | _ => S

noncomputable def traj (S0 : Tmpl d) : ℕ → Tmpl d
  | 0 => S0
  | t + 1 => next G Θ (traj S0 t)

/-- Constant coordinates are non-negative. -/
def Valid (S : Tmpl d) : Prop := ∀ p, S.α p = 0 → 0 ≤ S.β p

/-! ### Basic facts about `kind` -/

variable {G Θ}

theorem kind_single {S : Tmpl d} {i : Fin m} (h : kind G Θ S = .single i) :
    firstSym G S = some i ∧ (¬ RedWhole G S.α i ∨ CutIn G Θ S i) := by
  unfold kind at h
  split at h
  · cases h
  · rename_i i' hi'
    split_ifs at h with h1 h2 h3
    · cases h; exact ⟨hi', h1⟩

theorem kind_long {S : Tmpl d} {i : Fin m} (h : kind G Θ S = .long i) :
    firstSym G S = some i ∧ RedWhole G S.α i ∧ ¬ CutIn G Θ S i ∧ (∃ q, G.b i q ≠ 0) ∧
      Good G S.α i := by
  unfold kind at h
  split at h
  · cases h
  · rename_i i' hi'
    split_ifs at h with h1 h2 h3
    cases h
    push Not at h1 h2
    exact ⟨hi', h1.1, h1.2, h2, h3⟩

theorem kind_diverge {S : Tmpl d} {i : Fin m} (h : kind G Θ S = .diverge i) :
    firstSym G S = some i ∧ RedWhole G S.α i ∧ ¬ CutIn G Θ S i ∧ (∀ q, G.b i q = 0) := by
  unfold kind at h
  split at h
  · cases h
  · rename_i i' hi'
    split_ifs at h with h1 h2
    cases h
    push Not at h1
    exact ⟨hi', h1.1, h1.2, h2⟩

theorem kind_halt {S : Tmpl d} (h : kind G Θ S = .halt) : firstSym G S = none := by
  unfold kind at h
  split at h
  · assumption
  · split_ifs at h

theorem kind_stuck {S : Tmpl d} (h : kind G Θ S = .stuck) :
    ∃ i, RedWhole G S.α i ∧ ¬ Good G S.α i := by
  unfold kind at h
  split at h
  · cases h
  · rename_i i' hi'
    split_ifs at h with h1 h2 h3
    push Not at h1
    exact ⟨i', h1.1, h3⟩

theorem next_single {S : Tmpl d} {i : Fin m} (h : kind G Θ S = .single i) :
    next G Θ S = ⟨S.α, fun p => S.β p + G.δ i p⟩ := by
  unfold next; rw [h]

theorem next_long {S : Tmpl d} {i : Fin m} (h : kind G Θ S = .long i) :
    next G Θ S = ⟨fun p => S.α p + sl G S i * G.a i p - sl G S i * G.b i p,
      fun p => S.β p + cst G S i * G.δ i p⟩ := by
  unfold next; rw [h]

theorem next_alpha_of_not_long {S : Tmpl d} (h : ∀ i, kind G Θ S ≠ .long i) :
    (next G Θ S).α = S.α := by
  unfold next
  split
  · rfl
  · rename_i i hi; exact absurd hi (h i)
  all_goals rfl


/-! ### Long steps -/

theorem lmin_le {S : Tmpl d} {i : Fin m} {q : Fin d} (hq : G.b i q ≠ 0) :
    lmin G S i ≤ key G S i q := by
  have hm : q ∈ supp G i := by simp [supp, hq]
  unfold lmin
  rw [dif_pos ⟨q, hm⟩]
  exact Finset.inf'_le _ hm

theorem lmin_eq {S : Tmpl d} {i : Fin m} (h : ∃ q, G.b i q ≠ 0) :
    ∃ q, G.b i q ≠ 0 ∧ lmin G S i = key G S i q := by
  obtain ⟨q0, hq0⟩ := h
  have hne : (supp G i).Nonempty := ⟨q0, by simp [supp, hq0]⟩
  obtain ⟨q, hq, he⟩ := Finset.exists_mem_eq_inf' hne (key G S i)
  refine ⟨q, by simpa [supp] using hq, ?_⟩
  unfold lmin; rw [dif_pos hne]; exact he

theorem sl_cst_eq {S : Tmpl d} {i : Fin m} (h : ∃ q, G.b i q ≠ 0) :
    ∃ q, G.b i q ≠ 0 ∧ sl G S i = S.α q / G.b i q ∧ cst G S i = S.β q / (G.b i q : ℤ) := by
  obtain ⟨q, hq, he⟩ := lmin_eq (S := S) h
  exact ⟨q, hq, by simp [sl, he, key], by simp [cst, he, key]⟩

theorem lex_le {s c s' : ℕ} {c' : ℤ} {x y : ℕ ×ₗ ℤ} (hx : ofLex x = (s, (c : ℤ)))
    (hy : ofLex y = (s', c')) (h : x ≤ y) : s < s' ∨ s = s' ∧ (c : ℤ) ≤ c' := by
  rw [Prod.Lex.le_iff, hx, hy] at h; exact h

theorem sl_le {S : Tmpl d} {i : Fin m} {q : Fin d} (hq : G.b i q ≠ 0) :
    sl G S i ≤ S.α q / G.b i q := by
  have h := lmin_le (S := S) hq
  rw [Prod.Lex.le_iff] at h
  simp only [key, ofLex_toLex] at h
  unfold sl; rcases h with h | h; · exact h.le
  · exact h.1.le

theorem cst_le {S : Tmpl d} {i : Fin m} {q : Fin d} (hq : G.b i q ≠ 0)
    (hs : sl G S i = S.α q / G.b i q) : cst G S i ≤ S.β q / (G.b i q : ℤ) := by
  have h := lmin_le (S := S) hq
  rw [Prod.Lex.le_iff] at h
  simp only [key, ofLex_toLex] at h
  unfold sl at hs; unfold cst
  rcases h with h | h
  · omega
  · exact h.2

theorem sl_mul_le {S : Tmpl d} {i : Fin m} (hg : Good G S.α i) {q : Fin d} :
    sl G S i * G.b i q ≤ S.α q := by
  by_cases hq : G.b i q = 0
  · simp [hq]
  · calc sl G S i * G.b i q ≤ S.α q / G.b i q * G.b i q := Nat.mul_le_mul_right _ (sl_le hq)
      _ = S.α q := Nat.div_mul_cancel (hg q hq)

theorem sl_pos {S : Tmpl d} {i : Fin m} (hw : RedWhole G S.α i) (hb : ∃ q, G.b i q ≠ 0)
    (hg : Good G S.α i) : 1 ≤ sl G S i := by
  obtain ⟨q, hq, hs, -⟩ := sl_cst_eq (S := S) hb
  rw [hs]
  have hα : S.α q ≠ 0 := fun h0 => hq (hw q h0)
  have hle : G.b i q ≤ S.α q := Nat.le_of_dvd (Nat.pos_of_ne_zero hα) (hg q hq)
  exact (Nat.one_le_div_iff (Nat.pos_of_ne_zero hq)).2 hle

theorem alpha_cast {S : Tmpl d} {i : Fin m} (hg : Good G S.α i) (p : Fin d) :
    ((S.α p + sl G S i * G.a i p - sl G S i * G.b i p : ℕ) : ℤ) = S.α p + sl G S i * G.δ i p := by
  have := sl_mul_le (S := S) hg (q := p)
  unfold Game.δ; push_cast [show sl G S i * G.b i p ≤ S.α p + sl G S i * G.a i p by omega]
  ring

variable (hlow : G.LowestTerms) (hΘ : ∀ j p, G.b j p ≤ Θ)
include hlow

theorem valid_next {S : Tmpl d} (hv : Valid S) : Valid (next G Θ S) := by
  rcases hk : kind G Θ S with i | i | _ | i | _
  · rw [next_single hk]
    have ha := ((firstSym_eq_some G).1 (kind_single hk).1).1
    intro p hp
    have := ha p hp
    simp only [Game.δ] at hp ⊢
    have : (0 : ℤ) ≤ G.a i p := by positivity
    linarith
  · obtain ⟨-, hw, -, hb, hg⟩ := kind_long hk
    have hs1 := sl_pos hw hb hg
    rw [next_long hk]
    intro p hp
    have hc := alpha_cast hg p
    simp only at hp ⊢
    rw [hp] at hc
    by_cases hbp : G.b i p = 0
    · have hαp : S.α p = 0 ∧ G.a i p = 0 := by
        simp only [hbp, mul_zero, Nat.sub_zero, Nat.add_eq_zero_iff, Nat.mul_eq_zero] at hp
        exact ⟨hp.1, hp.2.resolve_left (by omega)⟩
      simp only [Game.δ, hbp, hαp.2]
      simpa using hv p hαp.1
    · have hap : G.a i p = 0 := (hlow i p).resolve_left hbp
      simp only [Game.δ, hap] at hc ⊢
      have hαp : S.α p = sl G S i * G.b i p := by push_cast at hc; nlinarith
      have hs : sl G S i = S.α p / G.b i p := by
        rw [hαp, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hbp)]
      have hcl := cst_le hbp hs
      have hb0 : (0 : ℤ) < G.b i p := by exact_mod_cast Nat.pos_of_ne_zero hbp
      have hm := Int.ediv_mul_le (S.β p) hb0.ne'
      push_cast
      nlinarith
  all_goals (unfold next; rw [hk]; exact hv)

/-- After a long run of `i`, fraction `i` does not apply. -/
theorem not_apply_after_long {S : Tmpl d} {i : Fin m} (hk : kind G Θ S = .long i) :
    ¬ SymApplies G (next G Θ S) i := by
  obtain ⟨-, -, -, hb, hg⟩ := kind_long hk
  obtain ⟨q, hq, hs, hc⟩ := sl_cst_eq (S := S) hb
  have haq : G.a i q = 0 := (hlow i q).resolve_left hq
  rw [next_long hk]
  intro hap
  have hα : S.α q + sl G S i * G.a i q - sl G S i * G.b i q = 0 := by
    rw [haq, hs, Nat.div_mul_cancel (hg q hq)]; simp
  have h1 := hap q hα
  simp only [Game.δ, haq, hc] at h1
  have hb0 : (0 : ℤ) < G.b i q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hlt := Int.emod_lt_of_pos (S.β q) hb0
  rw [Int.emod_def] at hlt
  push_cast at h1
  nlinarith

omit hlow in
include hΘ in
/-- A long run of `j` cannot leave an earlier fraction applicable. -/
theorem not_apply_earlier_after_long {S : Tmpl d} (hv : Valid S) {i j : Fin m}
    (hk : kind G Θ S = .long j) (hij : i < j) : ¬ SymApplies G (next G Θ S) i := by
  obtain ⟨-, hw, hcut, -, -⟩ := kind_long hk
  have : ∃ p, S.α p = 0 ∧ S.β p + Θ * G.δ j p < G.b i p := by
    by_contra hc
    push Not at hc
    exact hcut ⟨i, hij, fun p hp => hc p hp⟩
  obtain ⟨p, hp0, hlt⟩ := this
  have hbj := hw p hp0
  have haj : G.a j p = 0 := by
    by_contra hne
    have h1 : (1 : ℤ) ≤ G.a j p := by exact_mod_cast Nat.pos_of_ne_zero hne
    have h2 := hv p hp0
    have h3 : (G.b i p : ℤ) ≤ Θ := by exact_mod_cast hΘ i p
    simp only [Game.δ, hbj] at hlt
    push_cast at hlt
    nlinarith
  rw [next_long hk]
  intro hap
  have h1 := hap p (by simp [hp0, haj, hbj])
  simp only [Game.δ, haj, hbj] at h1 hlt
  push_cast at h1 hlt
  linarith

end FractranRunsGap
