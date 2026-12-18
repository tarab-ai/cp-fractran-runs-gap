import FractranRunsGap.Exhaust

/-!
# Theorem 2(b): a one-tape Turing machine as a game with kept primes

The tape left of the head is the number `L` (nearest cell = lowest digit, base `g`), the tape
right of the head is `R`, the scanned symbol is part of the control state.  Each control
state has its own prime.  The game's fractions are listed block by block, one block of
`g + 1` fractions per control state.
-/

namespace FractranRunsGap.TM

open Classical

noncomputable section

inductive Reg | E | L | R | Z deriving DecidableEq

def Reg.code : Reg → Fin 4 | .E => 0 | .L => 1 | .R => 2 | .Z => 3

noncomputable instance : Fintype Reg :=
  Fintype.ofInjective Reg.code (by intro x y h; cases x <;> cases y <;> simp_all [Reg.code])

/-- A one-tape Turing machine with states `Λ`, symbols `Fin g` (`0` is the blank).
`δ q a = some (q', w, right)`: write `w`, move right if `right`, else left, go to `q'`;
`δ q a = none`: halt. -/
structure Machine (Λ : Type) (g : ℕ) where
  δ : Λ → Fin g → Option (Λ × Fin g × Bool)
  q0 : Λ

inductive Ctl (Λ : Type) (g : ℕ)
  | inp | inDivS | inDivT (r : Fin 2) | inPushS (r : Fin 2) | inPushS' (r : Fin 2)
  | startS | startT (r : Fin g)
  | tmS (q : Λ) (a : Fin g) | tmS' (q : Λ) (a : Fin g) | popS (q : Λ) (a : Fin g)
  | popT (q : Λ) (a : Fin g) (r : Fin g)
  | outS | outT (r : Fin g) | accS (r : Fin g) | accS' (r : Fin g) | clear
  deriving DecidableEq

variable {Λ : Type} {g : ℕ}

def Ctl.code : Ctl Λ g → Fin 16 × Option Λ × Option (Fin g) × Option (Fin g) × Option (Fin 2)
  | .inp => (0, none, none, none, none)
  | .inDivS => (1, none, none, none, none)
  | .inDivT r => (2, none, none, none, some r)
  | .inPushS r => (3, none, none, none, some r)
  | .inPushS' r => (4, none, none, none, some r)
  | .startS => (5, none, none, none, none)
  | .startT r => (6, none, some r, none, none)
  | .tmS q a => (7, some q, some a, none, none)
  | .tmS' q a => (8, some q, some a, none, none)
  | .popS q a => (9, some q, some a, none, none)
  | .popT q a r => (10, some q, some a, some r, none)
  | .outS => (11, none, none, none, none)
  | .outT r => (12, none, some r, none, none)
  | .accS r => (13, none, some r, none, none)
  | .accS' r => (14, none, some r, none, none)
  | .clear => (15, none, none, none, none)

theorem Ctl.code_inj : Function.Injective (Ctl.code (Λ := Λ) (g := g)) := by
  intro x y h; cases x <;> cases y <;> simp_all [Ctl.code]

noncomputable instance [Fintype Λ] [DecidableEq Λ] : Fintype (Ctl Λ g) :=
  Fintype.ofInjective _ Ctl.code_inj

/-- Primes: four registers and one prime per control state. -/
abbrev Pr (Λ : Type) (g : ℕ) := Reg ⊕ Ctl Λ g

/-- A fraction: denominator and numerator exponents. -/
abbrev Fr (Λ : Type) (g : ℕ) := (Pr Λ g → ℕ) × (Pr Λ g → ℕ)

def ind (s : Ctl Λ g) : Ctl Λ g → ℕ := fun s' => if s' = s then 1 else 0

def eR (X : Reg) (n : ℕ) : Reg → ℕ := fun Y => if Y = X then n else 0

/-- `s X^B → s X^A`: a loop that keeps the control prime `s`. -/
def loopF (s : Ctl Λ g) (B A : Reg → ℕ) : Fr Λ g := (Sum.elim B (ind s), Sum.elim A (ind s))
/-- `s X^B → t X^A`: leave `s` for `t`. -/
def exitF (s t : Ctl Λ g) (B A : Reg → ℕ) : Fr Λ g := (Sum.elim B (ind s), Sum.elim A (ind t))
/-- `s → 1`. -/
def finF (s : Ctl Λ g) : Fr Λ g := (Sum.elim 0 (ind s), 0)
/-- `s^2 → 1`, never applicable (a control exponent is at most `1`). -/
def dummyF (s : Ctl Λ g) : Fr Λ g := (Sum.elim 0 (fun s' => 2 * ind s s'), 0)

/-- `X ← base · X + c`, from `s` through `s'` to `t`. -/
def mulS (s s' : Ctl Λ g) (X : Reg) (base c : ℕ) (k : ℕ) : Fr Λ g :=
  if k = 0 then loopF s (eR X 1) (eR .Z base) else if k = 1 then exitF s s' 0 (eR .Z c)
  else dummyF s
def mulS' (s' t : Ctl Λ g) (X : Reg) (k : ℕ) : Fr Λ g :=
  if k = 0 then loopF s' (eR .Z 1) (eR X 1) else if k = 1 then exitF s' t 0 0 else dummyF s'

/-- `X ← ⌊X / base⌋`, then go to `T r` with `r = X mod base`. -/
def divS (S : Ctl Λ g) (X : Reg) (base : ℕ) (T : ℕ → Ctl Λ g) (k : ℕ) : Fr Λ g :=
  if k = 0 then loopF S (eR X base) (eR .Z 1)
  else if k ≤ base then exitF S (T (base - k)) (eR X (base - k)) 0 else dummyF S
def divT (Tr nxt : Ctl Λ g) (X : Reg) (k : ℕ) : Fr Λ g :=
  if k = 0 then loopF Tr (eR .Z 1) (eR X 1) else if k = 1 then exitF Tr nxt 0 0 else dummyF Tr

def fin2 (r : ℕ) : Fin 2 := ⟨r % 2, Nat.mod_lt _ (by norm_num)⟩
def fing (hg : 0 < g) (r : ℕ) : Fin g := ⟨r % g, Nat.mod_lt _ hg⟩

/-- The fractions of the game, block by block. -/
def tab (M : Machine Λ g) (hg : 0 < g) : Ctl Λ g → ℕ → Fr Λ g
  | .inp => fun k => if k = 0 then exitF .inp .inDivS (eR .E 1) (eR .E 1)
      else if k = 1 then exitF .inp .startS 0 0 else dummyF .inp
  | .inDivS => divS .inDivS .E 2 (fun r => .inDivT (fin2 r))
  | .inDivT r => divT (.inDivT r) (.inPushS r) .E
  | .inPushS r => mulS (.inPushS r) (.inPushS' r) .R g (r.val + 1)
  | .inPushS' r => mulS' (.inPushS' r) .inp .R
  | .startS => divS .startS .R g (fun r => .startT (fing hg r))
  | .startT r => divT (.startT r) (.tmS M.q0 r) .R
  | .tmS q a => match M.δ q a with
      | some (_, w, true) => mulS (.tmS q a) (.tmS' q a) .L g w.val
      | some (_, w, false) => mulS (.tmS q a) (.tmS' q a) .R g w.val
      | none => mulS (.tmS q a) (.tmS' q a) .R g a.val
  | .tmS' q a => match M.δ q a with
      | some (_, _, true) => mulS' (.tmS' q a) (.popS q a) .L
      | some (_, _, false) => mulS' (.tmS' q a) (.popS q a) .R
      | none => mulS' (.tmS' q a) .outS .R
  | .popS q a => match M.δ q a with
      | some (_, _, true) => divS (.popS q a) .R g (fun r => .popT q a (fing hg r))
      | some (_, _, false) => divS (.popS q a) .L g (fun r => .popT q a (fing hg r))
      | none => fun _ => dummyF (.popS q a)
  | .popT q a r => match M.δ q a with
      | some (q', _, true) => divT (.popT q a r) (.tmS q' r) .R
      | some (q', _, false) => divT (.popT q a r) (.tmS q' r) .L
      | none => fun _ => dummyF (.popT q a r)
  | .outS => divS .outS .R g (fun r => .outT (fing hg r))
  | .outT r => divT (.outT r) (if r.val = 1 ∨ r.val = 2 then .accS r else .clear) .R
  | .accS r => mulS (.accS r) (.accS' r) .E 2 (r.val - 1)
  | .accS' r => mulS' (.accS' r) .outS .E
  | .clear => fun k => if k = 0 then loopF .clear (eR .L 1) 0
      else if k = 1 then loopF .clear (eR .R 1) 0 else if k = 2 then finF .clear
      else dummyF .clear

/-- Every fraction of the block of `s` needs the prime of `s`. -/
theorem tab_ctrl (M : Machine Λ g) (hg : 0 < g) (s : Ctl Λ g) (k : ℕ) :
    1 ≤ (tab M hg s k).1 (Sum.inr s) := by
  have hl : ∀ (s' : Ctl Λ g) (B A : Reg → ℕ), 1 ≤ (loopF s' B A).1 (Sum.inr s') := by
    intro s' B A; simp [loopF, ind]
  have he : ∀ (s' t : Ctl Λ g) (B A : Reg → ℕ), 1 ≤ (exitF s' t B A).1 (Sum.inr s') := by
    intro s' t B A; simp [exitF, ind]
  have hd : ∀ (s' : Ctl Λ g), 1 ≤ (dummyF s').1 (Sum.inr s') := by
    intro s'; simp [dummyF, ind]
  have hf : ∀ (s' : Ctl Λ g), 1 ≤ (finF s').1 (Sum.inr s') := by
    intro s'; simp [finF, ind]
  have hmul : ∀ (s s' : Ctl Λ g) X base c k, 1 ≤ (mulS s s' X base c k).1 (Sum.inr s) := by
    intro s s' X base c k; unfold mulS; split_ifs
    · exact hl _ _ _
    · exact he _ _ _ _
    · exact hd _
  have hmul' : ∀ (s t : Ctl Λ g) X k, 1 ≤ (mulS' s t X k).1 (Sum.inr s) := by
    intro s t X k; unfold mulS'; split_ifs
    · exact hl _ _ _
    · exact he _ _ _ _
    · exact hd _
  have hdiv : ∀ (S : Ctl Λ g) X base T k, 1 ≤ (divS S X base T k).1 (Sum.inr S) := by
    intro S X base T k; unfold divS; split_ifs
    · exact hl _ _ _
    · exact he _ _ _ _
    · exact hd _
  have hdivT : ∀ (S t : Ctl Λ g) X k, 1 ≤ (divT S t X k).1 (Sum.inr S) := by
    intro S t X k; unfold divT; split_ifs
    · exact hl _ _ _
    · exact he _ _ _ _
    · exact hd _
  cases s with
  | inp => simp only [tab]; split_ifs
           · exact he _ _ _ _
           · exact he _ _ _ _
           · exact hd _
  | clear => simp only [tab]; split_ifs
             · exact hl _ _ _
             · exact hl _ _ _
             · exact hf _
             · exact hd _
  | tmS q a => rcases hδ : M.δ q a with _ | ⟨q', w, _ | _⟩ <;> simp only [tab, hδ] <;> first | exact hmul _ _ _ _ _ _
  | tmS' q a => rcases hδ : M.δ q a with _ | ⟨q', w, _ | _⟩ <;> simp only [tab, hδ] <;> first | exact hmul' _ _ _ _
  | popS q a => rcases hδ : M.δ q a with _ | ⟨q', w, _ | _⟩ <;> simp only [tab, hδ] <;> first | exact hdiv _ _ _ _ _ | exact hd _
  | popT q a r => rcases hδ : M.δ q a with _ | ⟨q', w, _ | _⟩ <;> simp only [tab, hδ] <;> first | exact hdivT _ _ _ _ | exact hd _
  | inDivS => exact hdiv _ _ _ _ _
  | inDivT r => exact hdivT _ _ _ _
  | inPushS r => exact hmul _ _ _ _ _ _
  | inPushS' r => exact hmul' _ _ _ _
  | startS => exact hdiv _ _ _ _ _
  | startT r => exact hdivT _ _ _ _
  | outS => exact hdiv _ _ _ _ _
  | outT r => exact hdivT _ _ _ _
  | accS r => exact hmul _ _ _ _ _ _
  | accS' r => exact hmul' _ _ _ _

/-! ### The game -/

variable [Fintype Λ] [DecidableEq Λ]

abbrev nC (Λ : Type) [Fintype Λ] [DecidableEq Λ] (g : ℕ) := Fintype.card (Ctl Λ g)
abbrev dP (Λ : Type) [Fintype Λ] [DecidableEq Λ] (g : ℕ) := Fintype.card (Pr Λ g)
abbrev mF (Λ : Type) [Fintype Λ] [DecidableEq Λ] (g : ℕ) := nC Λ g * (g + 1)

def cE : Ctl Λ g ≃ Fin (nC Λ g) := Fintype.equivFin _
def pE : Pr Λ g ≃ Fin (dP Λ g) := Fintype.equivFin _

def idx (s : Ctl Λ g) (k : ℕ) (hk : k < g + 1) : Fin (mF Λ g) :=
  ⟨(cE s : ℕ) * (g + 1) + k, by
    have := (cE s).isLt
    calc (cE s : ℕ) * (g + 1) + k < ((cE s : ℕ) + 1) * (g + 1) := by nlinarith
      _ ≤ nC Λ g * (g + 1) := Nat.mul_le_mul_right _ this⟩

def decS (j : Fin (mF Λ g)) : Ctl Λ g :=
  cE.symm ⟨j / (g + 1), (Nat.div_lt_iff_lt_mul (by omega)).2 j.isLt⟩
def decK (j : Fin (mF Λ g)) : ℕ := j % (g + 1)

theorem decS_idx (s : Ctl Λ g) (k : ℕ) (hk : k < g + 1) : decS (idx s k hk) = s := by
  unfold decS idx
  have : ((cE s : ℕ) * (g + 1) + k) / (g + 1) = cE s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
  simp only [this, Fin.eta, Equiv.symm_apply_apply]

theorem decK_idx (s : Ctl Λ g) (k : ℕ) (hk : k < g + 1) : decK (idx s k hk) = k := by
  unfold decK idx
  simp only
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

theorem decK_lt_of_lt {s : Ctl Λ g} {k : ℕ} {hk : k < g + 1} {j : Fin (mF Λ g)}
    (hj : j < idx s k hk) (hs : decS j = s) : decK j < k := by
  have h1 : (j : ℕ) / (g + 1) = cE s := by
    have := congrArg cE hs; unfold decS at this
    simp only [Equiv.apply_symm_apply] at this
    exact congrArg Fin.val this
  have h2 := Nat.div_add_mod (j : ℕ) (g + 1)
  have h3 : (j : ℕ) < (cE s : ℕ) * (g + 1) + k := hj
  unfold decK
  rw [h1] at h2
  nlinarith

def game (M : Machine Λ g) (hg : 0 < g) : Game (dP Λ g) (mF Λ g) :=
  ⟨fun j p => (tab M hg (decS j) (decK j)).1 (pE.symm p),
   fun j p => (tab M hg (decS j) (decK j)).2 (pE.symm p)⟩

/-- A vector over the named primes as a vector over `Fin d`. -/
def vec (w : Pr Λ g → ℕ) : Fin (dP Λ g) → ℕ := fun p => w (pE.symm p)

/-- Registers `ρ`, control state `s`. -/
def st (ρ : Reg → ℕ) (s : Ctl Λ g) : Pr Λ g → ℕ := Sum.elim ρ (ind s)
/-- Registers `ρ`, no control prime. -/
def stF (ρ : Reg → ℕ) : Pr Λ g → ℕ := Sum.elim ρ 0

def AppF (f : Fr Λ g) (w : Pr Λ g → ℕ) : Prop := ∀ p, f.1 p ≤ w p

theorem applies_iff (M : Machine Λ g) (hg : 0 < g) (j : Fin (mF Λ g)) (w : Pr Λ g → ℕ) :
    (game M hg).Applies j (vec w) ↔ AppF (tab M hg (decS j) (decK j)) w := by
  constructor
  · intro h p; have := h (pE p); simpa [game, vec] using this
  · intro h p; exact h (pE.symm p)

theorem first_st (M : Machine Λ g) (hg : 0 < g) (ρ : Reg → ℕ) (s : Ctl Λ g) (k : ℕ)
    (hk : k < g + 1) (happ : AppF (tab M hg s k) (st ρ s))
    (hprev : ∀ k' < k, ¬ AppF (tab M hg s k') (st ρ s)) :
    firstApp (game M hg) (vec (st ρ s)) = some (idx s k hk) := by
  rw [firstApp_eq_some, applies_iff, decS_idx, decK_idx]
  refine ⟨happ, fun j hj hap => ?_⟩
  rw [applies_iff] at hap
  by_cases hs : decS j = s
  · have := decK_lt_of_lt hj hs
    rw [hs] at hap
    exact hprev _ this hap
  · have h1 := tab_ctrl M hg (decS j) (decK j)
    have h2 := hap (Sum.inr (decS j))
    simp [st, ind, hs] at h2
    omega

theorem none_stF (M : Machine Λ g) (hg : 0 < g) (ρ : Reg → ℕ) :
    firstApp (game M hg) (vec (stF ρ)) = none := by
  rw [firstApp_eq_none]
  intro j hap
  rw [applies_iff] at hap
  have h1 := tab_ctrl M hg (decS j) (decK j)
  have h2 := hap (Sum.inr (decS j))
  simp [stF] at h2
  omega

/-- A run of one fraction of the block of `s`, through register states `ρ 0, …, ρ n`. -/
theorem seg_loop (M : Machine Λ g) (hg : 0 < g) (s : Ctl Λ g) (k : ℕ) (hk : k < g + 1)
    (ρ : ℕ → Reg → ℕ) (n : ℕ)
    (happ : ∀ t < n, AppF (tab M hg s k) (st (ρ t) s))
    (hprev : ∀ t < n, ∀ k' < k, ¬ AppF (tab M hg s k') (st (ρ t) s))
    (hstep : ∀ t < n, ∀ q, st (ρ (t + 1)) s q =
      st (ρ t) s q - (tab M hg s k).1 q + (tab M hg s k).2 q)
    (hend : 0 < n → ¬ AppF (tab M hg s k) (st (ρ n) s)) :
    Seg (game M hg) (vec (st (ρ 0) s)) n 1 (vec (st (ρ n) s)) := by
  apply Seg.run (fun t => vec (st (ρ t) s)) (idx s k hk) n
  · intro t ht; exact first_st M hg _ s k hk (happ t ht) (hprev t ht)
  · intro t ht p
    simp only [vec, game, decS_idx, decK_idx]
    exact hstep t ht _
  · intro hn hap
    rw [applies_iff, decS_idx, decK_idx] at hap
    exact hend hn hap

/-- One step of a fraction of the block of `s` that leaves `s` for `t`. -/
theorem seg_exit (M : Machine Λ g) (hg : 0 < g) (s : Ctl Λ g) (k : ℕ) (hk : k < g + 1)
    (ρ : Reg → ℕ) (w' : Pr Λ g → ℕ)
    (happ : AppF (tab M hg s k) (st ρ s))
    (hprev : ∀ k' < k, ¬ AppF (tab M hg s k') (st ρ s))
    (hstep : ∀ q, w' q = st ρ s q - (tab M hg s k).1 q + (tab M hg s k).2 q)
    (hoff : w' (Sum.inr s) = 0) :
    Seg (game M hg) (vec (st ρ s)) 1 1 (vec w') := by
  have := Seg.run (G := game M hg) (fun t => if t = 0 then vec (st ρ s) else vec w')
    (idx s k hk) 1 (fun t ht => by
      obtain rfl : t = 0 := by omega
      simp only [if_true]; exact first_st M hg ρ s k hk happ hprev)
    (fun t ht p => by
      obtain rfl : t = 0 := by omega
      simp only [if_true, Nat.zero_add, one_ne_zero, if_false, vec, game, decS_idx, decK_idx]
      exact hstep _)
    (fun _ hap => by
      simp only [one_ne_zero, if_false] at hap
      rw [applies_iff, decS_idx, decK_idx] at hap
      have h1 := tab_ctrl M hg s k
      have h2 := hap (Sum.inr s)
      rw [hoff] at h2; omega)
  simpa using this

/-! ### Generic loops and exits -/

theorem appF_loop_iff (s : Ctl Λ g) (B A ρ : Reg → ℕ) :
    AppF (loopF s B A) (st ρ s) ↔ ∀ Y, B Y ≤ ρ Y := by
  constructor
  · intro h Y; simpa [loopF, st] using h (Sum.inl Y)
  · intro h p; cases p with
    | inl Y => simpa [loopF, st] using h Y
    | inr c => simp [loopF, st]

theorem appF_exit_iff (s t : Ctl Λ g) (B A ρ : Reg → ℕ) :
    AppF (exitF s t B A) (st ρ s) ↔ ∀ Y, B Y ≤ ρ Y := by
  constructor
  · intro h Y; simpa [exitF, st] using h (Sum.inl Y)
  · intro h p; cases p with
    | inl Y => simpa [exitF, st] using h Y
    | inr c => simp [exitF, st]

theorem not_appF_dummy (s : Ctl Λ g) (ρ : Reg → ℕ) : ¬ AppF (dummyF s) (st ρ s) := by
  intro h; have := h (Sum.inr s); simp [dummyF, st, ind] at this

theorem eR_le_iff (X : Reg) (b : ℕ) (ρ : Reg → ℕ) : (∀ Y, eR X b Y ≤ ρ Y) ↔ b ≤ ρ X := by
  constructor
  · intro h; simpa [eR] using h X
  · intro h Y; unfold eR; split_ifs with hY
    · subst hY; exact h
    · exact Nat.zero_le _

theorem eR_zero (X : Reg) : eR X 0 = 0 := by funext Y; simp [eR]

/-- Registers `ρ` with `X := x`, `Y := y`. -/
def mv (ρ : Reg → ℕ) (X Y : Reg) (x y : ℕ) : Reg → ℕ :=
  Function.update (Function.update ρ X x) Y y

theorem mv_X {ρ : Reg → ℕ} {X Y : Reg} (h : X ≠ Y) (x y : ℕ) : mv ρ X Y x y X = x := by
  simp [mv, Function.update_apply, h]
theorem mv_Y (ρ : Reg → ℕ) (X Y : Reg) (x y : ℕ) : mv ρ X Y x y Y = y := by
  simp [mv]
theorem mv_o {ρ : Reg → ℕ} {X Y W : Reg} (hX : W ≠ X) (hY : W ≠ Y) (x y : ℕ) :
    mv ρ X Y x y W = ρ W := by
  simp [mv, Function.update_apply, hX, hY]
theorem mv_self (ρ : Reg → ℕ) (X Y : Reg) : mv ρ X Y (ρ X) (ρ Y) = ρ := by
  funext W; by_cases hY : W = Y
  · subst hY; simp [mv]
  · by_cases hX : W = X
    · subst hX; simp [mv, Function.update_apply, hY]
    · exact mv_o hX hY _ _

/-- A loop `s X^b → s Y^a` runs `⌊X/b⌋` times. -/
theorem seg_loopR (M : Machine Λ g) (hg : 0 < g) (s : Ctl Λ g) (k : ℕ) (hk : k < g + 1)
    (X Y : Reg) (b a : ℕ) (hXY : X ≠ Y) (hb : 0 < b)
    (hF : tab M hg s k = loopF s (eR X b) (eR Y a)) (ρ : Reg → ℕ)
    (hprev : ∀ t ≤ ρ X / b, ∀ k' < k,
      ¬ AppF (tab M hg s k') (st (mv ρ X Y (ρ X - b * t) (ρ Y + a * t)) s)) :
    Seg (game M hg) (vec (st ρ s)) (ρ X / b) 1
      (vec (st (mv ρ X Y (ρ X % b) (ρ Y + a * (ρ X / b))) s)) := by
  have hdm := Nat.div_add_mod (ρ X) b
  have := seg_loop M hg s k hk (fun t => mv ρ X Y (ρ X - b * t) (ρ Y + a * t)) (ρ X / b)
    (fun t ht => by
      rw [hF, appF_loop_iff, eR_le_iff, mv_X hXY]
      have : b * (t + 1) ≤ b * (ρ X / b) := Nat.mul_le_mul_left b ht
      rw [Nat.mul_succ] at this; omega)
    (fun t ht k' hk' => hprev t ht.le k' hk')
    (fun t ht q => by
      have : b * (t + 1) ≤ b * (ρ X / b) := Nat.mul_le_mul_left b ht
      rw [Nat.mul_succ] at this
      rw [hF]
      cases q with
      | inl W =>
        simp only [st, loopF, Sum.elim_inl, eR]
        by_cases hY : W = Y
        · subst hY; simp only [mv_Y, if_neg (Ne.symm hXY), if_true]; rw [Nat.mul_succ]; omega
        · by_cases hX : W = X
          · subst hX; simp only [mv_X hXY, if_true, if_neg hXY]; rw [Nat.mul_succ]; omega
          · simp only [mv_o hX hY, if_neg hX, if_neg hY]; omega
      | inr c => simp [st, loopF])
    (fun hn => by
      rw [hF, appF_loop_iff, eR_le_iff, mv_X hXY]
      have := Nat.mod_lt (ρ X) hb
      omega)
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_zero, mv_self] at this
  have e : ρ X - b * (ρ X / b) = ρ X % b := by omega
  rw [e] at this; exact this

/-- An exit `s X^B → t X^A`. -/
theorem seg_exitR (M : Machine Λ g) (hg : 0 < g) (s t : Ctl Λ g) (k : ℕ) (hk : k < g + 1)
    (B A : Reg → ℕ) (hst : s ≠ t) (hF : tab M hg s k = exitF s t B A) (ρ : Reg → ℕ)
    (hB : ∀ Y, B Y ≤ ρ Y) (hprev : ∀ k' < k, ¬ AppF (tab M hg s k') (st ρ s)) :
    Seg (game M hg) (vec (st ρ s)) 1 1 (vec (st (fun Y => ρ Y - B Y + A Y) t)) := by
  apply seg_exit M hg s k hk ρ _ (by rw [hF, appF_exit_iff]; exact hB) hprev
  · intro q; rw [hF]; cases q with
    | inl W => simp [st, exitF]
    | inr c => simp only [st, exitF, Sum.elim_inr, ind]; split_ifs <;> omega
  · simpa [st, ind] using hst

theorem reg_ext2 {X Y : Reg} (f f' : Reg → ℕ) (hX : f X = f' X) (hY : f Y = f' Y)
    (ho : ∀ W, W ≠ X → W ≠ Y → f W = f' W) : f = f' := by
  funext W
  by_cases h1 : W = X
  · subst h1; exact hX
  · by_cases h2 : W = Y
    · subst h2; exact hY
    · exact ho W h1 h2

/-! ### The two operations -/

/-- `X ← base · X + c`: four runs. -/
theorem op_mul (M : Machine Λ g) (hg : 0 < g) (s s' t : Ctl Λ g) (X : Reg) (base c : ℕ)
    (hX : X ≠ .Z) (hss : s ≠ s') (hst : s' ≠ t)
    (hs : tab M hg s = mulS s s' X base c) (hs' : tab M hg s' = mulS' s' t X)
    (ρ : Reg → ℕ) (hZ : ρ .Z = 0) :
    ∃ n, Seg (game M hg) (vec (st ρ s)) n 4
      (vec (st (Function.update ρ X (base * ρ X + c)) t)) := by
  have h0 : tab M hg s 0 = loopF s (eR X 1) (eR .Z base) := by rw [hs]; simp [mulS]
  have h1 : tab M hg s 1 = exitF s s' 0 (eR .Z c) := by rw [hs]; simp [mulS]
  have h0' : tab M hg s' 0 = loopF s' (eR .Z 1) (eR X 1) := by rw [hs']; simp [mulS']
  have h1' : tab M hg s' 1 = exitF s' t 0 0 := by rw [hs']; simp [mulS']
  have hk0 : 0 < g + 1 := by omega
  have hk1 : 1 < g + 1 := by omega
  have S1 := seg_loopR M hg s 0 hk0 X .Z 1 base hX one_pos h0 ρ
    (fun _ _ k' hk' => absurd hk' (Nat.not_lt_zero _))
  simp only [Nat.mod_one, Nat.div_one, hZ, Nat.zero_add] at S1
  set ρ1 := mv ρ X .Z 0 (base * ρ X) with hρ1
  have S2 := seg_exitR M hg s s' 1 hk1 0 (eR .Z c) hss h1 ρ1 (fun _ => Nat.zero_le _)
    (fun k' hk' => by
      obtain rfl : k' = 0 := by omega
      rw [h0, appF_loop_iff, eR_le_iff, hρ1, mv_X hX]; omega)
  set ρ2 := mv ρ X .Z 0 (base * ρ X + c) with hρ2
  have e2 : (fun Y => ρ1 Y - (0 : Reg → ℕ) Y + eR .Z c Y) = ρ2 := by
    apply reg_ext2 (X := X) (Y := .Z)
    · simp [hρ1, hρ2, mv_X hX, eR, hX]
    · simp [hρ1, hρ2, mv_Y, eR]
    · intro W h1 h2; simp [hρ1, hρ2, mv_o h1 h2, eR, h2]
  rw [e2] at S2
  have S3 := seg_loopR M hg s' 0 hk0 .Z X 1 1 (Ne.symm hX) one_pos h0' ρ2
    (fun _ _ k' hk' => absurd hk' (Nat.not_lt_zero _))
  simp only [Nat.mod_one, Nat.div_one, Nat.one_mul] at S3
  set ρ3 := mv ρ2 .Z X 0 (ρ2 X + ρ2 .Z) with hρ3
  have S4 := seg_exitR M hg s' t 1 hk1 0 0 hst h1' ρ3 (fun _ => Nat.zero_le _)
    (fun k' hk' => by
      obtain rfl : k' = 0 := by omega
      rw [h0', appF_loop_iff, eR_le_iff, hρ3, mv_X (Ne.symm hX)]; omega)
  have e4 : (fun Y => ρ3 Y - (0 : Reg → ℕ) Y + (0 : Reg → ℕ) Y) =
      Function.update ρ X (base * ρ X + c) := by
    apply reg_ext2 (X := X) (Y := .Z)
    · simp [hρ3, hρ2, mv_X hX, mv_Y, mv_X (Ne.symm hX)]
    · simp [hρ3, mv_X (Ne.symm hX), Function.update_apply, Ne.symm hX, hZ]
    · intro W h1 h2; simp [hρ3, hρ2, mv_o h2 h1, mv_o h1 h2, Function.update_apply, h1]
  rw [e4] at S4
  exact ⟨_, ((S1.comp S2).comp S3).comp S4⟩

/-- `X ← ⌊X / base⌋`, branching on `r = X mod base`: four runs. -/
theorem op_div (M : Machine Λ g) (hg : 0 < g) (S : Ctl Λ g) (X : Reg) (base : ℕ)
    (T : ℕ → Ctl Λ g) (nx : Ctl Λ g) (hX : X ≠ .Z) (hb : 0 < base) (hbg : base ≤ g)
    (hS : tab M hg S = divS S X base T) (ρ : Reg → ℕ) (hZ : ρ .Z = 0)
    (hT : tab M hg (T (ρ X % base)) = divT (T (ρ X % base)) nx X)
    (hST : S ≠ T (ρ X % base)) (hTn : T (ρ X % base) ≠ nx) :
    ∃ n, Seg (game M hg) (vec (st ρ S)) n 4
      (vec (st (Function.update ρ X (ρ X / base)) nx)) := by
  set r := ρ X % base with hr
  have hrb : r < base := Nat.mod_lt _ hb
  have h0 : tab M hg S 0 = loopF S (eR X base) (eR .Z 1) := by rw [hS]; simp [divS]
  have hk0 : 0 < g + 1 := by omega
  have hk1 : 1 < g + 1 := by omega
  have S1 := seg_loopR M hg S 0 hk0 X .Z base 1 hX hb h0 ρ
    (fun _ _ k' hk' => absurd hk' (Nat.not_lt_zero _))
  simp only [hZ, Nat.zero_add, Nat.one_mul] at S1
  rw [← hr] at S1
  set ρ1 := mv ρ X .Z r (ρ X / base) with hρ1
  have hE : tab M hg S (base - r) = exitF S (T r) (eR X r) 0 := by
    rw [hS]; unfold divS
    rw [if_neg (by omega), if_pos (by omega), show base - (base - r) = r by omega]
  have S2 := seg_exitR M hg S (T r) (base - r) (by omega) (eR X r) 0 hST hE ρ1
    (by rw [eR_le_iff, hρ1, mv_X hX])
    (fun k' hk' => by
      rw [hS]; unfold divS
      split_ifs with h1 h2
      · rw [appF_loop_iff, eR_le_iff, hρ1, mv_X hX]; omega
      · rw [appF_exit_iff, eR_le_iff, hρ1, mv_X hX]; omega
      · exact not_appF_dummy _ _)
  set ρ2 := mv ρ X .Z 0 (ρ X / base) with hρ2
  have e2 : (fun Y => ρ1 Y - eR X r Y + (0 : Reg → ℕ) Y) = ρ2 := by
    apply reg_ext2 (X := X) (Y := .Z)
    · simp [hρ1, hρ2, mv_X hX, eR]
    · simp [hρ1, hρ2, mv_Y, eR, Ne.symm hX]
    · intro W h1 h2; simp [hρ1, hρ2, mv_o h1 h2, eR, h1]
  rw [e2] at S2
  have h0' : tab M hg (T r) 0 = loopF (T r) (eR .Z 1) (eR X 1) := by rw [hT]; simp [divT]
  have h1' : tab M hg (T r) 1 = exitF (T r) nx 0 0 := by rw [hT]; simp [divT]
  have S3 := seg_loopR M hg (T r) 0 hk0 .Z X 1 1 (Ne.symm hX) one_pos h0' ρ2
    (fun _ _ k' hk' => absurd hk' (Nat.not_lt_zero _))
  simp only [Nat.mod_one, Nat.div_one, Nat.one_mul] at S3
  set ρ3 := mv ρ2 .Z X 0 (ρ2 X + ρ2 .Z) with hρ3
  have S4 := seg_exitR M hg (T r) nx 1 hk1 0 0 hTn h1' ρ3 (fun _ => Nat.zero_le _)
    (fun k' hk' => by
      obtain rfl : k' = 0 := by omega
      rw [h0', appF_loop_iff, eR_le_iff, hρ3, mv_X (Ne.symm hX)]; omega)
  have e4 : (fun Y => ρ3 Y - (0 : Reg → ℕ) Y + (0 : Reg → ℕ) Y) =
      Function.update ρ X (ρ X / base) := by
    apply reg_ext2 (X := X) (Y := .Z)
    · simp [hρ3, hρ2, mv_X hX, mv_Y, mv_X (Ne.symm hX)]
    · simp [hρ3, mv_X (Ne.symm hX), Function.update_apply, Ne.symm hX, hZ]
    · intro W h1 h2; simp [hρ3, hρ2, mv_o h2 h1, mv_o h1 h2, Function.update_apply, h1]
  rw [e4] at S4
  exact ⟨_, ((S1.comp S2).comp S3).comp S4⟩

/-! ### Tapes and configurations -/

/-- A tape half as a number in base `g`, nearest cell lowest. -/
def num (g : ℕ) : List (Fin g) → ℕ
  | [] => 0
  | d :: l => d.val + g * num g l

def blank (hg : 0 < g) : Fin g := ⟨0, hg⟩

theorem num_mod (hg : 0 < g) (l : List (Fin g)) : num g l % g = (l.headD (blank hg)).val := by
  cases l with
  | nil => simp [num, blank]
  | cons d l => simp [num, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]

theorem num_div (hg : 0 < g) (l : List (Fin g)) : num g l / g = num g l.tail := by
  cases l with
  | nil => simp [num]
  | cons d l =>
    simp only [num, List.tail_cons]
    rw [Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt d.isLt, Nat.zero_add]

structure Cfg (Λ : Type) (g : ℕ) where
  q : Λ
  l : List (Fin g)
  a : Fin g
  r : List (Fin g)

/-- One step of the machine; `none` if it halts. -/
def Machine.next (M : Machine Λ g) (hg : 0 < g) (c : Cfg Λ g) : Option (Cfg Λ g) :=
  match M.δ c.q c.a with
  | none => none
  | some (q', w, true) => some ⟨q', w :: c.l, c.r.headD (blank hg), c.r.tail⟩
  | some (q', w, false) => some ⟨q', c.l.tail, c.l.headD (blank hg), w :: c.r⟩

/-- `M` goes from `c` to `c'` in exactly `T` steps. -/
def Machine.Reach (M : Machine Λ g) (hg : 0 < g) : ℕ → Cfg Λ g → Cfg Λ g → Prop
  | 0, c, c' => c' = c
  | T + 1, c, c' => ∃ c1, M.next hg c = some c1 ∧ M.Reach hg T c1 c'

/-- Bit `b` is written as symbol `b + 1`. -/
def sym (hg3 : 3 ≤ g) (b : ℕ) : Fin g := ⟨b % 2 + 1, by omega⟩

/-- The input tape: the binary digits of `x`, most significant first. -/
def inTape (hg3 : 3 ≤ g) (x : ℕ) : List (Fin g) := ((Nat.digits 2 x).map (sym hg3)).reverse

def initCfg (M : Machine Λ g) (hg : 0 < g) (hg3 : 3 ≤ g) (x : ℕ) : Cfg Λ g :=
  ⟨M.q0, [], (inTape hg3 x).headD (blank hg), (inTape hg3 x).tail⟩

/-- Reading the output from the head rightwards: digits `1, 2` stand for bits `0, 1`.
Returns the value and the number of digits. -/
def readOut : List (Fin g) → ℕ → ℕ × ℕ
  | [], e => (e, 0)
  | d :: rest, e =>
    if d.val = 1 ∨ d.val = 2 then ((readOut rest (2 * e + (d.val - 1))).1,
      (readOut rest (2 * e + (d.val - 1))).2 + 1) else (e, 0)

/-- Registers: `E = e`, `L`, `R`, `Z = 0`. -/
def regs (e l r : ℕ) : Reg → ℕ
  | .E => e | .L => l | .R => r | .Z => 0

theorem regs_ext {e l r e' l' r' : ℕ} (h1 : e = e') (h2 : l = l') (h3 : r = r') :
    regs e l r = regs e' l' r' := by subst h1 h2 h3; rfl

theorem regs_E (e l r : ℕ) : regs e l r .E = e := rfl
theorem regs_L (e l r : ℕ) : regs e l r .L = l := rfl
theorem regs_R (e l r : ℕ) : regs e l r .R = r := rfl
theorem regs_Z (e l r : ℕ) : regs e l r .Z = 0 := rfl

theorem upd_regs_L (e l r v : ℕ) : Function.update (regs e l r) .L v = regs e v r := by
  funext W; cases W <;> simp [regs, Function.update_apply]
theorem upd_regs_R (e l r v : ℕ) : Function.update (regs e l r) .R v = regs e l v := by
  funext W; cases W <;> simp [regs, Function.update_apply]
theorem upd_regs_E (e l r v : ℕ) : Function.update (regs e l r) .E v = regs v l r := by
  funext W; cases W <;> simp [regs, Function.update_apply]

/-! ### Phases -/

section phases
variable (M : Machine Λ g) (hg : 0 < g)

theorem fing_mod (l : List (Fin g)) : fing hg (num g l % g) = l.headD (blank hg) := by
  apply Fin.ext; simp [fing, num_mod hg, Nat.mod_eq_of_lt (Fin.isLt _)]

/-- One machine step: eight runs. -/
theorem phase_step (e : ℕ) (c c1 : Cfg Λ g) (h : M.next hg c = some c1) :
    ∃ n, Seg (game M hg) (vec (st (regs e (num g c.l) (num g c.r)) (.tmS c.q c.a))) n 8
      (vec (st (regs e (num g c1.l) (num g c1.r)) (.tmS c1.q c1.a))) := by
  unfold Machine.next at h
  rcases hδ : M.δ c.q c.a with _ | ⟨q', w, _ | _⟩ <;> rw [hδ] at h
  · cases h
  · -- move left: push `w` on `R`, pop `L`
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨n1, S1⟩ := op_mul M hg (.tmS c.q c.a) (.tmS' c.q c.a) (.popS c.q c.a) .R g w.val
      (by decide) (by simp) (by simp) (by simp only [tab, hδ]) (by simp only [tab, hδ]) (regs e (num g c.l) (num g c.r)) rfl
    rw [upd_regs_R, regs_R] at S1
    obtain ⟨n2, S2⟩ := op_div M hg (.popS c.q c.a) .L g (fun r => .popT c.q c.a (fing hg r))
      (.tmS q' (c.l.headD (blank hg))) (by decide) hg le_rfl (by simp only [tab, hδ]) (regs e (num g c.l) (g * num g c.r + w.val)) rfl
      (by simp only [regs_L, tab, hδ, fing_mod]) (by simp) (by simp)
    simp only [regs_L, upd_regs_L, num_div hg] at S2
    refine ⟨_, (S1.comp (?_ : Seg _ _ n2 4 _)).cast rfl rfl⟩
    convert S2 using 4
    simp only [num]; ring
  · -- move right: push `w` on `L`, pop `R`
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨n1, S1⟩ := op_mul M hg (.tmS c.q c.a) (.tmS' c.q c.a) (.popS c.q c.a) .L g w.val
      (by decide) (by simp) (by simp) (by simp only [tab, hδ]) (by simp only [tab, hδ]) (regs e (num g c.l) (num g c.r)) rfl
    rw [upd_regs_L, regs_L] at S1
    obtain ⟨n2, S2⟩ := op_div M hg (.popS c.q c.a) .R g (fun r => .popT c.q c.a (fing hg r))
      (.tmS q' (c.r.headD (blank hg))) (by decide) hg le_rfl (by simp only [tab, hδ]) (regs e (g * num g c.l + w.val) (num g c.r)) rfl
      (by simp only [regs_R, tab, hδ, fing_mod]) (by simp) (by simp)
    simp only [regs_R, upd_regs_R, num_div hg] at S2
    refine ⟨_, (S1.comp (?_ : Seg _ _ n2 4 _)).cast rfl rfl⟩
    convert S2 using 4
    simp only [num]; ring

/-- `T` machine steps: `8T` runs. -/
theorem phase_tm (e : ℕ) : ∀ (T : ℕ) (c c' : Cfg Λ g), M.Reach hg T c c' →
    ∃ n, Seg (game M hg) (vec (st (regs e (num g c.l) (num g c.r)) (.tmS c.q c.a))) n (8 * T)
      (vec (st (regs e (num g c'.l) (num g c'.r)) (.tmS c'.q c'.a))) := by
  intro T
  induction T with
  | zero => intro c c' h; simp only [Machine.Reach] at h; subst h; exact ⟨0, Seg.refl _⟩
  | succ T ih =>
    intro c c' h
    obtain ⟨c1, h1, h2⟩ := h
    obtain ⟨n1, S1⟩ := phase_step M hg e c c1 h1
    obtain ⟨n2, S2⟩ := ih c1 c' h2
    exact ⟨_, (S1.comp S2).cast rfl (by ring)⟩

/-- On halting, the scanned symbol goes back on `R`: four runs. -/
theorem phase_halt (e L : ℕ) (c : Cfg Λ g) (h : M.δ c.q c.a = none) :
    ∃ n, Seg (game M hg) (vec (st (regs e L (num g c.r)) (.tmS c.q c.a))) n 4
      (vec (st (regs e L (num g (c.a :: c.r))) .outS)) := by
  obtain ⟨n, S⟩ := op_mul M hg (.tmS c.q c.a) (.tmS' c.q c.a) .outS .R g c.a.val
    (by decide) (by simp) (by simp) (by simp only [tab, h]) (by simp only [tab, h])
    (regs e L (num g c.r)) rfl
  rw [upd_regs_R, regs_R] at S
  refine ⟨n, ?_⟩; convert S using 4; simp only [num]; ring

theorem stF_regs (y : ℕ) : stF (regs y 0 0) = (stF (eR .E y) : Pr Λ g → ℕ) := by
  congr 1; funext W; cases W <;> simp [regs, eR]

/-- Clearing the tape: three runs, then the game halts. -/
theorem phase_clear (hg2 : 2 ≤ g) (e L R : ℕ) :
    ∃ n, Seg (game M hg) (vec (st (regs e L R) .clear)) n 3 (vec (stF (regs e 0 0))) := by
  have hk0 : 0 < g + 1 := by omega
  have h0 : tab M hg .clear 0 = loopF .clear (eR .L 1) (eR .Z 0) := by simp [tab, eR_zero]
  have h1 : tab M hg .clear 1 = loopF .clear (eR .R 1) (eR .Z 0) := by simp [tab, eR_zero]
  have h2 : tab M hg .clear 2 = finF .clear := by simp [tab]
  have S1 := seg_loopR M hg .clear 0 hk0 .L .Z 1 0 (by decide) one_pos h0 (regs e L R)
    (fun _ _ k' hk' => absurd hk' (Nat.not_lt_zero _))
  have e1 : mv (regs e L R) .L .Z (regs e L R .L % 1) (regs e L R .Z + 0 * (regs e L R .L / 1))
      = regs e 0 R := by funext W; cases W <;> simp [mv, regs, Nat.mod_one]
  rw [e1] at S1
  have S2 := seg_loopR M hg .clear 1 (by omega) .R .Z 1 0 (by decide) one_pos h1 (regs e 0 R)
    (fun t _ k' hk' => by
      obtain rfl : k' = 0 := by omega
      rw [h0, appF_loop_iff, eR_le_iff]; simp [mv, regs, Function.update_apply])
  have e2 : mv (regs e 0 R) .R .Z (regs e 0 R .R % 1) (regs e 0 R .Z + 0 * (regs e 0 R .R / 1))
      = regs e 0 0 := by funext W; cases W <;> simp [mv, regs, Nat.mod_one]
  rw [e2] at S2
  have S3 := seg_exit M hg .clear 2 (by omega) (regs e 0 0) (stF (regs e 0 0))
    (by rw [h2]; intro p; cases p <;> simp [finF, st])
    (fun k' hk' => by
      rcases (show k' = 0 ∨ k' = 1 by omega) with rfl | rfl
      · rw [h0, appF_loop_iff, eR_le_iff]; simp [regs]
      · rw [h1, appF_loop_iff, eR_le_iff]; simp [regs])
    (fun q => by rw [h2]; cases q <;> simp [st, stF, finF])
    (by simp [stF])
  exact ⟨_, ((S1.comp S2).comp S3).cast rfl rfl⟩

/-- Reading the output: `8` runs a digit, `7` to finish. -/
theorem phase_out (hg2 : 2 ≤ g) : ∀ (rr : List (Fin g)) (e L : ℕ),
    ∃ n, Seg (game M hg) (vec (st (regs e L (num g rr)) .outS)) n (8 * (readOut rr e).2 + 7)
      (vec (stF (regs (readOut rr e).1 0 0))) := by
  intro rr
  induction rr with
  | nil =>
    intro e L
    obtain ⟨n1, S1⟩ := op_div M hg .outS .R g (fun r => .outT (fing hg r)) .clear (by decide) hg
      le_rfl (by simp only [tab]) (regs e L (num g [])) rfl
      (by simp [tab, regs, num, fing, Nat.zero_mod]) (by simp) (by simp)
    simp only [upd_regs_R, regs_R, num, Nat.zero_div] at S1
    obtain ⟨n2, S2⟩ := phase_clear M hg hg2 e L 0
    exact ⟨_, (S1.comp S2).cast rfl (by simp [readOut])⟩
  | cons d rest ih =>
    intro e L
    have hfd : fing hg (num g (d :: rest) % g) = d := by
      rw [fing_mod]; rfl
    by_cases hd : d.val = 1 ∨ d.val = 2
    · obtain ⟨n1, S1⟩ := op_div M hg .outS .R g (fun r => .outT (fing hg r)) (.accS d)
        (by decide) hg le_rfl (by simp only [tab]) (regs e L (num g (d :: rest))) rfl
        (by simp only [regs_R, hfd, tab, hd, if_true]) (by simp) (by simp)
      simp only [upd_regs_R, regs_R, num_div hg, List.tail_cons] at S1
      obtain ⟨n2, S2⟩ := op_mul M hg (.accS d) (.accS' d) .outS .E 2 (d.val - 1) (by decide)
        (by simp) (by simp) (by simp only [tab]) (by simp only [tab]) (regs e L (num g rest)) rfl
      simp only [upd_regs_E, regs_E] at S2
      obtain ⟨n3, S3⟩ := ih (2 * e + (d.val - 1)) L
      have hr : readOut (d :: rest) e = ((readOut rest (2 * e + (d.val - 1))).1,
          (readOut rest (2 * e + (d.val - 1))).2 + 1) := by simp [readOut, hd]
      rw [hr]
      exact ⟨_, ((S1.comp S2).comp S3).cast rfl (by ring)⟩
    · obtain ⟨n1, S1⟩ := op_div M hg .outS .R g (fun r => .outT (fing hg r)) .clear
        (by decide) hg le_rfl (by simp only [tab]) (regs e L (num g (d :: rest))) rfl
        (by simp only [regs_R, hfd, tab, hd, if_false]) (by simp) (by simp)
      simp only [upd_regs_R, regs_R, num_div hg, List.tail_cons] at S1
      obtain ⟨n2, S2⟩ := phase_clear M hg hg2 e L (num g rest)
      have hr : readOut (d :: rest) e = (e, 0) := by simp [readOut, hd]
      rw [hr]
      exact ⟨_, (S1.comp S2).cast rfl rfl⟩

theorem inTape_succ (hg3 : 3 ≤ g) {e : ℕ} (he : 0 < e) :
    inTape hg3 e = inTape hg3 (e / 2) ++ [sym hg3 (e % 2)] := by
  unfold inTape; rw [Nat.digits_def' (by norm_num) he]; simp

/-- Reading the input: `9` runs a bit, then `1`. -/
theorem phase_in (hg3 : 3 ≤ g) : ∀ (e : ℕ) (rr : List (Fin g)),
    ∃ n, Seg (game M hg) (vec (st (regs e 0 (num g rr)) .inp)) n
      (9 * (Nat.digits 2 e).length + 1)
      (vec (st (regs 0 0 (num g (inTape hg3 e ++ rr))) .startS)) := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro rr
  have hk0 : 0 < g + 1 := by omega
  have h0 : tab M hg .inp 0 = exitF .inp .inDivS (eR .E 1) (eR .E 1) := by simp [tab]
  have h1 : tab M hg .inp 1 = exitF .inp .startS 0 0 := by simp [tab]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have S := seg_exitR M hg .inp .startS 1 (by omega) 0 0 (by simp) h1 (regs 0 0 (num g rr))
      (fun _ => Nat.zero_le _) (fun k' hk' => by
        obtain rfl : k' = 0 := by omega
        rw [h0, appF_exit_iff, eR_le_iff]; simp [regs])
    have e1 : (fun Y => regs 0 0 (num g rr) Y - (0 : Reg → ℕ) Y + (0 : Reg → ℕ) Y)
        = regs 0 0 (num g (inTape hg3 0 ++ rr)) := by
      funext W; simp [inTape]
    rw [e1] at S
    exact ⟨_, S.cast rfl (by simp)⟩
  · have S1 := seg_exitR M hg .inp .inDivS 0 hk0 (eR .E 1) (eR .E 1) (by simp) h0
      (regs e 0 (num g rr)) (by rw [eR_le_iff]; simp [regs]; omega)
      (fun k' hk' => absurd hk' (Nat.not_lt_zero _))
    have e1 : (fun Y => regs e 0 (num g rr) Y - eR .E 1 Y + eR .E 1 Y) = regs e 0 (num g rr) := by
      funext W; cases W <;> simp [regs, eR]; omega
    rw [e1] at S1
    obtain ⟨n2, S2⟩ := op_div M hg .inDivS .E 2 (fun r => .inDivT (fin2 r)) (.inPushS (fin2 (e % 2)))
      (by decide) (by norm_num) (by omega) (by simp only [tab]) (regs e 0 (num g rr)) rfl
      (by simp only [regs_E, tab]) (by simp) (by simp)
    rw [upd_regs_E, regs_E] at S2
    obtain ⟨n3, S3⟩ := op_mul M hg (.inPushS (fin2 (e % 2))) (.inPushS' (fin2 (e % 2))) .inp .R g
      ((fin2 (e % 2)).val + 1) (by decide) (by simp) (by simp) (by simp only [tab])
      (by simp only [tab]) (regs (e / 2) 0 (num g rr)) rfl
    rw [upd_regs_R, regs_R] at S3
    have hpush : g * num g rr + ((fin2 (e % 2)).val + 1) = num g (sym hg3 (e % 2) :: rr) := by
      simp [num, sym, fin2]; ring
    rw [hpush] at S3
    obtain ⟨n4, S4⟩ := ih (e / 2) (Nat.div_lt_self he (by norm_num)) (sym hg3 (e % 2) :: rr)
    rw [show inTape hg3 (e / 2) ++ sym hg3 (e % 2) :: rr = inTape hg3 e ++ rr by
      rw [inTape_succ hg3 he]; simp] at S4
    refine ⟨_, (((S1.comp S2).comp S3).comp S4).cast rfl ?_⟩
    rw [Nat.digits_def' (by norm_num) he]; simp; ring

/-- Moving the first input symbol into the control state: four runs. -/
theorem phase_start (tp : List (Fin g)) :
    ∃ n, Seg (game M hg) (vec (st (regs 0 0 (num g tp)) .startS)) n 4
      (vec (st (regs 0 0 (num g tp.tail)) (.tmS M.q0 (tp.headD (blank hg))))) := by
  obtain ⟨n, S⟩ := op_div M hg .startS .R g (fun r => .startT (fing hg r))
    (.tmS M.q0 (tp.headD (blank hg))) (by decide) hg le_rfl (by simp only [tab])
    (regs 0 0 (num g tp)) rfl (by simp only [regs_R, tab, fing_mod]) (by simp) (by simp)
  rw [upd_regs_R, regs_R, num_div hg] at S
  exact ⟨n, S⟩

end phases

/-- **Theorem 2(b).** If the machine, started on the binary digits of `x` (most significant
digit at the head), halts after `T` steps, then the game, started at `2^x` times the prime of
`inp`, halts at `2^y` with `y` the output, within `8T + 9n + 8m + 16` runs, where `n` is the
number of binary digits of `x` and `m` that of the output; no run is cut short by an earlier
fraction. -/
theorem tm_game (M : Machine Λ g) (hg : 0 < g) (hg3 : 3 ≤ g) (x T : ℕ) (c : Cfg Λ g)
    (hreach : M.Reach hg T (initCfg M hg hg3 x) c) (hhalt : M.δ c.q c.a = none) :
    ∃ N, Seg (game M hg) (vec (st (eR .E x) .inp)) N
      (8 * T + 9 * (Nat.digits 2 x).length + 8 * (readOut (c.a :: c.r) 0).2 + 16)
      (vec (stF (eR .E (readOut (c.a :: c.r) 0).1))) ∧
    firstApp (game M hg) (vec (stF (eR .E (readOut (c.a :: c.r) 0).1))) = none := by
  have e0 : eR .E x = regs x 0 (num g ([] : List (Fin g))) := by
    funext W; cases W <;> simp [eR, regs, num]
  obtain ⟨n1, S1⟩ := phase_in M hg hg3 x []
  rw [List.append_nil] at S1
  obtain ⟨n2, S2⟩ := phase_start M hg (inTape hg3 x)
  obtain ⟨n3, S3⟩ := phase_tm M hg 0 T _ c hreach
  obtain ⟨n4, S4⟩ := phase_halt M hg 0 (num g c.l) c hhalt
  obtain ⟨n5, S5⟩ := phase_out M hg (by omega) (c.a :: c.r) 0 (num g c.l)
  rw [stF_regs] at S5
  simp only [initCfg, num] at S3
  rw [e0]
  exact ⟨_, ((((S1.comp S2).comp S3).comp S4).comp S5).cast rfl (by ring), none_stF M hg _⟩

/-- **Theorem 2(b), both clocks.** The runs of FRACTRAN's order and the steps of the
exhaustive clock are the same sequence of fractions, of length at most `8T + 9n + 8m + 16`,
ending at `2^y`. -/
theorem tm_game_clocks (M : Machine Λ g) (hg : 0 < g) (hg3 : 3 ≤ g) (x T : ℕ) (c : Cfg Λ g)
    (hreach : M.Reach hg T (initCfg M hg hg3 x) c) (hhalt : M.δ c.q c.a = none) :
    ∃ N, exec (game M hg) (vec (st (eR .E x) .inp)) N = vec (stF (eR .E (readOut (c.a :: c.r) 0).1))
      ∧ firstApp (game M hg) (vec (stF (eR .E (readOut (c.a :: c.r) 0).1))) = none
      ∧ runsUpTo (game M hg) (vec (st (eR .E x) .inp)) N ≤
          8 * T + 9 * (Nat.digits 2 x).length + 8 * (readOut (c.a :: c.r) 0).2 + 16
      ∧ ExRun (game M hg) (vec (st (eR .E x) .inp)) (runSeq (game M hg) (vec (st (eR .E x) .inp)) N)
          (vec (stF (eR .E (readOut (c.a :: c.r) 0).1))) := by
  obtain ⟨N, S, hn⟩ := tm_game M hg hg3 x T c hreach hhalt
  exact ⟨N, S.exec_eq, hn, S.runs_le, (S.exRun hn).1⟩

end

end FractranRunsGap.TM
