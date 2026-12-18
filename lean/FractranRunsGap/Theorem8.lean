import FractranRunsGap.LTCompile

/-!
# Theorem 8: a Turing machine as a lowest-terms game under the exhaustive clock

The register program below has the operations of Theorem 2(b), one loop per control state.
Compiled by `LTCompile`, it gives a game in lowest terms that, under the exhaustive clock,
goes from `2^x · P_tst` to `2^y` in at most `(4T + 6n + 4m + 9)(log₂ V + 5)` steps, where `V`
bounds the register contents (`V = g^(S+1)` for a machine using `S` cells).
-/

namespace FractranRunsGap.T8

open Classical TM LT

noncomputable section

variable {Λ : Type} {g : ℕ}

inductive K8 (Λ : Type) (g : ℕ)
  | tst | tY | inDivS | inDivT (r : Fin 2) | inPushS (r : Fin 2) | inPushS' (r : Fin 2)
  | startS | startT (r : Fin g)
  | tmS (q : Λ) (a : Fin g) | tmS' (q : Λ) (a : Fin g) | popS (q : Λ) (a : Fin g)
  | popT (q : Λ) (a : Fin g) (r : Fin g)
  | outS | outT (r : Fin g) | accS (r : Fin g) | accS' (r : Fin g) | clrL | clrR
  deriving DecidableEq

def K8.code : K8 Λ g → Fin 18 × Option Λ × Option (Fin g) × Option (Fin g) × Option (Fin 2)
  | .tst => (0, none, none, none, none)
  | .tY => (1, none, none, none, none)
  | .inDivS => (2, none, none, none, none)
  | .inDivT r => (3, none, none, none, some r)
  | .inPushS r => (4, none, none, none, some r)
  | .inPushS' r => (5, none, none, none, some r)
  | .startS => (6, none, none, none, none)
  | .startT r => (7, none, some r, none, none)
  | .tmS q a => (8, some q, some a, none, none)
  | .tmS' q a => (9, some q, some a, none, none)
  | .popS q a => (10, some q, some a, none, none)
  | .popT q a r => (11, some q, some a, some r, none)
  | .outS => (12, none, none, none, none)
  | .outT r => (13, none, some r, none, none)
  | .accS r => (14, none, some r, none, none)
  | .accS' r => (15, none, some r, none, none)
  | .clrL => (16, none, none, none, none)
  | .clrR => (17, none, none, none, none)

instance [Fintype Λ] [DecidableEq Λ] : Fintype (K8 Λ g) :=
  Fintype.ofInjective K8.code (by intro x y h; cases x <;> cases y <;> simp_all [K8.code])

variable (M : Machine Λ g) (hg : 0 < g)

/-- Does the machine move right in `(q, a)`? -/
def rt (q : Λ) (a : Fin g) : Bool := match M.δ q a with | some (_, _, b) => b | none => false
/-- The symbol written in `(q, a)` (on halting: the scanned symbol, pushed back). -/
def wr (q : Λ) (a : Fin g) : ℕ := match M.δ q a with | some (_, w, _) => w.val | none => a.val
def pushR (q : Λ) (a : Fin g) : Reg := if rt M q a then .L else .R
def popR (q : Λ) (a : Fin g) : Reg := if rt M q a then .R else .L

/-- The register program. -/
def prog : Prog (K8 Λ g) where
  src := fun
    | .tst => .E | .tY => .Z | .inDivS => .E | .inDivT _ => .Z | .inPushS _ => .R
    | .inPushS' _ => .Z | .startS => .R | .startT _ => .Z | .tmS q a => pushR M q a
    | .tmS' _ _ => .Z | .popS q a => popR M q a | .popT _ _ _ => .Z | .outS => .R
    | .outT _ => .Z | .accS _ => .E | .accS' _ => .Z | .clrL => .L | .clrR => .R
  dst := fun
    | .tst => .Z | .tY => .E | .inDivS => .Z | .inDivT _ => .E | .inPushS _ => .Z
    | .inPushS' _ => .R | .startS => .Z | .startT _ => .R | .tmS _ _ => .Z
    | .tmS' q a => pushR M q a | .popS _ _ => .Z | .popT q a _ => popR M q a | .outS => .Z
    | .outT _ => .R | .accS _ => .Z | .accS' _ => .E | .clrL => .Z | .clrR => .Z
  p := fun
    | .inDivS => 2 | .startS => g | .popS _ _ => g | .outS => g | _ => 1
  q := fun
    | .inPushS _ => g | .tmS _ _ => g | .accS _ => 2 | .clrL => 0 | .clrR => 0 | _ => 1
  ex := fun s j => match s with
    | .tst => if j = 0 then ⟨.Z, 1, some .tY, 0⟩ else ⟨.E, 0, some .startS, 0⟩
    | .tY => ⟨.E, 0, some .inDivS, eR .E 1⟩
    | .inDivS => ⟨.E, 1 - j, some (.inDivT (fin2 (1 - j))), 0⟩
    | .inDivT r => ⟨.E, 0, some (.inPushS r), 0⟩
    | .inPushS r => ⟨.E, 0, some (.inPushS' r), eR .Z (r.val + 1)⟩
    | .inPushS' _ => ⟨.E, 0, some .tst, 0⟩
    | .startS => ⟨.R, g - 1 - j, some (.startT (fing hg (g - 1 - j))), 0⟩
    | .startT r => ⟨.E, 0, some (.tmS M.q0 r), 0⟩
    | .tmS q a => ⟨.E, 0, some (.tmS' q a), eR .Z (wr M q a)⟩
    | .tmS' q a => ⟨.E, 0, some (if M.δ q a = none then .outS else .popS q a), 0⟩
    | .popS q a => ⟨popR M q a, g - 1 - j, some (.popT q a (fing hg (g - 1 - j))), 0⟩
    | .popT q a r => ⟨.E, 0, (match M.δ q a with
        | some (q', _, _) => some (.tmS q' r) | none => none), 0⟩
    | .outS => ⟨.R, g - 1 - j, some (.outT (fing hg (g - 1 - j))), 0⟩
    | .outT r => ⟨.E, 0, some (if r.val = 1 ∨ r.val = 2 then .accS r else .clrL), 0⟩
    | .accS r => ⟨.E, 0, some (.accS' r), eR .Z (r.val - 1)⟩
    | .accS' _ => ⟨.E, 0, some .outS, 0⟩
    | .clrL => ⟨.E, 0, some .clrR, 0⟩
    | .clrR => ⟨.E, 0, none, 0⟩
  nE := g
  W := g + 1

theorem pushR_ne (q : Λ) (a : Fin g) : pushR M q a ≠ .Z := by unfold pushR; split_ifs <;> decide
theorem popR_ne (q : Λ) (a : Fin g) : popR M q a ≠ .Z := by unfold popR; split_ifs <;> decide

theorem wf (hg3 : 3 ≤ g) : WF (prog M hg) where
  two := by simp [prog]; omega
  nE_le := by simp [prog]
  sd := by
    intro s; cases s <;> simp [prog] <;>
      first | decide | exact pushR_ne M _ _ | exact popR_ne M _ _ |
        exact (pushR_ne M _ _).symm | exact (popR_ne M _ _).symm
  p_pos := by intro s; cases s <;> simp [prog] <;> omega
  A_src := by
    intro s j _; cases s <;> simp [prog, eR] <;> (try split_ifs) <;> (try simp_all [pushR_ne])
  A_X := by
    intro s j _ h; cases s <;> simp [prog, eR] at h ⊢ <;> (try split_ifs at h ⊢) <;> (try simp_all)

/-! ### The phases, at the level of registers -/

section phases
variable [Fintype Λ] [DecidableEq Λ]

local notation "P" => prog M hg

theorem num_le_cons (hg : 0 < g) (d : Fin g) (l : List (Fin g)) : num g l ≤ num g (d :: l) := by
  simp only [num]; nlinarith

theorem num_le_append (hg : 0 < g) (l1 l2 : List (Fin g)) : num g l2 ≤ num g (l1 ++ l2) := by
  induction l1 with
  | nil => simp
  | cons d l ih => simp only [List.cons_append]; exact ih.trans (num_le_cons hg d _)

theorem readOut_ge : ∀ (rr : List (Fin g)) (e : ℕ), e ≤ (readOut rr e).1 := by
  intro rr; induction rr with
  | nil => intro e; simp [readOut]
  | cons d rest ih =>
    intro e; unfold readOut; split_ifs
    · exact (show e ≤ 2 * e + (d.val - 1) by omega).trans (ih _)
    · exact le_rfl

/-- Testing `E > 0` (two visits when it is). -/
theorem chain_test_pos (V e R : ℕ) (he : 0 < e) (hV : e ≤ V) :
    Chain P V (some .tst) (regs e 0 R) 2 (some .inDivS) (regs e 0 R) := by
  have v1 : Visit P .tst (regs e 0 R) (Function.update (regs 0 0 R) .Z (e - 1)) (some .tY) := by
    refine ⟨0, by simp [prog]; omega, ?_, fun j' hj' => absurd hj' (Nat.not_lt_zero _), ?_, rfl⟩
    · simp [prog, lp_eq, mv, regs, Function.update_apply]; omega
    · funext Y; cases Y <;> simp [prog, lp_eq, mv, regs, Function.update_apply, eR]
  have v2 : Visit P .tY (Function.update (regs 0 0 R) .Z (e - 1)) (regs e 0 R) (some .inDivS) := by
    refine ⟨0, by simp [prog]; omega, by simp [prog], fun j' hj' => absurd hj' (Nat.not_lt_zero _),
      ?_, rfl⟩
    funext Y; cases Y <;> simp [prog, lp_eq, mv, regs, Function.update_apply, eR]; omega
  exact Chain.cons v1 (by simp [prog, regs]; exact hV)
    (Chain.cons v2 (by simp [prog, Function.update_apply]; omega) (Chain.nil _ _))

theorem chain_test_zero (hg2 : 2 ≤ g) (V R : ℕ) :
    Chain P V (some .tst) (regs 0 0 R) 1 (some .startS) (regs 0 0 R) := by
  have v1 : Visit P .tst (regs 0 0 R) (regs 0 0 R) (some .startS) := by
    refine ⟨1, by simp [prog]; omega, by simp [prog], ?_, ?_, by simp [prog]⟩
    · intro j' hj'; obtain rfl : j' = 0 := by omega
      simp [prog, lp_eq, mv, regs, Function.update_apply]
    · funext Y; cases Y <;> simp [prog, lp_eq, mv, regs, Function.update_apply, eR]
  exact Chain.cons v1 (by simp [prog, regs]) (Chain.nil _ _)

/-- Reading the input: six visits a bit, one more to finish. -/
theorem chain_in (hg3 : 3 ≤ g) (V : ℕ) : ∀ (e : ℕ) (rr : List (Fin g)), e ≤ V →
    num g (inTape hg3 e ++ rr) ≤ V →
    Chain P V (some .tst) (regs e 0 (num g rr)) (6 * (Nat.digits 2 e).length + 1) (some .startS)
      (regs 0 0 (num g (inTape hg3 e ++ rr))) := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro rr he hR
  rcases Nat.eq_zero_or_pos e with rfl | hpos
  · simpa [inTape] using chain_test_zero M hg (by omega) V (num g rr)
  have c1 := chain_test_pos M hg V e (num g rr) hpos he
  have c2 := chain_div P V .inDivS (fun r => .inDivT (fin2 r)) (.inPushS (fin2 (e % 2))) .E 2
    (by decide) (by norm_num) (by simp [prog]; omega) rfl rfl rfl rfl
    (fun j hj => by simp [prog] <;> omega) (regs e 0 (num g rr)) rfl rfl rfl rfl rfl rfl
    (by simp [prog, regs]) rfl (by simp [prog]; omega) (by simp [regs]; omega)
  rw [upd_regs_E, regs_E] at c2
  have hsplit : inTape hg3 e ++ rr = inTape hg3 (e / 2) ++ sym hg3 (e % 2) :: rr := by
    rw [inTape_succ hg3 hpos]; simp
  have hpush : g * num g rr + ((fin2 (e % 2)).val + 1) = num g (sym hg3 (e % 2) :: rr) := by
    simp [num, sym, fin2]; ring
  have hR' : num g (sym hg3 (e % 2) :: rr) ≤ V := by
    rw [hsplit] at hR; exact (num_le_append hg _ _).trans hR
  have c3 := chain_mul P V (.inPushS (fin2 (e % 2))) (.inPushS' (fin2 (e % 2))) (some .tst) .R g
    ((fin2 (e % 2)).val + 1) (by decide) (by simp [prog]; omega) rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl (regs (e / 2) 0 (num g rr)) rfl
    (by simp only [regs_R]; exact (num_le_cons hg _ _).trans hR')
    (by simp only [regs_R]; rw [hpush]; exact hR')
  rw [upd_regs_R, regs_R, hpush] at c3
  have c4 := ih (e / 2) (Nat.div_lt_self hpos (by norm_num)) (sym hg3 (e % 2) :: rr)
    (by omega) (by rw [← hsplit]; exact hR)
  rw [← hsplit] at c4
  have := Chain.append P c1 (Chain.append P c2 (Chain.append P c3 c4))
  rw [Nat.digits_def' (by norm_num) hpos]
  simp only [List.length_cons]
  rw [show 6 * ((Nat.digits 2 (e / 2)).length + 1) + 1 =
    2 + (2 + (2 + (6 * (Nat.digits 2 (e / 2)).length + 1))) by ring]
  exact this

theorem chain_start (V : ℕ) (tp : List (Fin g)) (hV : num g tp / g ≤ V) (hg2 : 1 ≤ g) :
    Chain P V (some .startS) (regs 0 0 (num g tp)) 2 (some (.tmS M.q0 (tp.headD (blank hg))))
      (regs 0 0 (num g tp.tail)) := by
  have c := chain_div P V .startS (fun r => .startT (fing hg r)) (.tmS M.q0 (tp.headD (blank hg)))
    .R g (by decide) hg (by simp [prog]) rfl rfl rfl rfl
    (fun j hj => by simp [prog]) (regs 0 0 (num g tp)) rfl rfl rfl rfl rfl rfl
    (by simp [prog, regs_R, fing_mod]) rfl (by simp [prog]; omega) (by simpa [regs] using hV)
  rwa [upd_regs_R, regs_R, num_div hg] at c

/-- One machine step: four visits. -/
theorem chain_step (V e : ℕ) (c c1 : Cfg Λ g) (h : M.next hg c = some c1)
    (hb : num g c.l ≤ V ∧ num g c.r ≤ V) (hb1 : num g c1.l ≤ V ∧ num g c1.r ≤ V) :
    Chain P V (some (.tmS c.q c.a)) (regs e (num g c.l) (num g c.r)) 4 (some (.tmS c1.q c1.a))
      (regs e (num g c1.l) (num g c1.r)) := by
  unfold Machine.next at h
  rcases hδ : M.δ c.q c.a with _ | ⟨q', w, _ | _⟩ <;> rw [hδ] at h
  · cases h
  · -- left: push on `R`, pop `L`
    simp only [Option.some.injEq] at h; subst h
    have hp : pushR M c.q c.a = .R := by simp [pushR, rt, hδ]
    have hq : popR M c.q c.a = .L := by simp [popR, rt, hδ]
    have hw : wr M c.q c.a = w.val := by simp [wr, hδ]
    have c1 := chain_mul P V (.tmS c.q c.a) (.tmS' c.q c.a) (some (.popS c.q c.a)) .R g w.val
      (by decide) (by simp [prog]; omega) (by simp [prog, hp]) rfl rfl rfl rfl rfl
      (by simp [prog, hw]) rfl (by simp [prog, hp]) rfl rfl rfl (by simp [prog, hδ]) rfl
      (regs e (num g c.l) (num g c.r)) rfl (by simpa [regs] using hb.2)
      (by simp only [regs_R]; have := hb1.2; simp only [num] at this; linarith)
    rw [upd_regs_R, regs_R] at c1
    have c2 := chain_div P V (.popS c.q c.a) (fun r => .popT c.q c.a (fing hg r))
      (.tmS q' (c.l.headD (blank hg))) .L g (by decide) hg (by simp [prog])
      (by simp [prog, hq]) rfl rfl rfl (fun j hj => by simp [prog, hq])
      (regs e (num g c.l) (g * num g c.r + w.val)) rfl rfl (by simp [prog, hq]) rfl rfl rfl
      (by simp [prog, hδ, regs_L, fing_mod]) rfl (by simp [prog]; omega)
      (by simp only [regs_L]; exact (Nat.div_le_self _ _).trans hb.1)
    rw [upd_regs_L, regs_L, num_div hg] at c2
    have := Chain.append P c1 c2
    convert this using 3; simp only [num]; ring
  · -- right: push on `L`, pop `R`
    simp only [Option.some.injEq] at h; subst h
    have hp : pushR M c.q c.a = .L := by simp [pushR, rt, hδ]
    have hq : popR M c.q c.a = .R := by simp [popR, rt, hδ]
    have hw : wr M c.q c.a = w.val := by simp [wr, hδ]
    have c1 := chain_mul P V (.tmS c.q c.a) (.tmS' c.q c.a) (some (.popS c.q c.a)) .L g w.val
      (by decide) (by simp [prog]; omega) (by simp [prog, hp]) rfl rfl rfl rfl rfl
      (by simp [prog, hw]) rfl (by simp [prog, hp]) rfl rfl rfl (by simp [prog, hδ]) rfl
      (regs e (num g c.l) (num g c.r)) rfl (by simpa [regs] using hb.1)
      (by simp only [regs_L]; have := hb1.1; simp only [num] at this; linarith)
    rw [upd_regs_L, regs_L] at c1
    have c2 := chain_div P V (.popS c.q c.a) (fun r => .popT c.q c.a (fing hg r))
      (.tmS q' (c.r.headD (blank hg))) .R g (by decide) hg (by simp [prog])
      (by simp [prog, hq]) rfl rfl rfl (fun j hj => by simp [prog, hq])
      (regs e (g * num g c.l + w.val) (num g c.r)) rfl rfl (by simp [prog, hq]) rfl rfl rfl
      (by simp [prog, hδ, regs_R, fing_mod]) rfl (by simp [prog]; omega)
      (by simp only [regs_R]; exact (Nat.div_le_self _ _).trans hb.2)
    rw [upd_regs_R, regs_R, num_div hg] at c2
    have := Chain.append P c1 c2
    convert this using 3; simp only [num]; ring

/-- `T` machine steps: `4T` visits. -/
theorem chain_tm (V e : ℕ) : ∀ (T : ℕ) (c c' : Cfg Λ g), M.Reach hg T c c' →
    (∀ T' ≤ T, ∀ c'', M.Reach hg T' c c'' → num g c''.l ≤ V ∧ num g c''.r ≤ V) →
    Chain P V (some (.tmS c.q c.a)) (regs e (num g c.l) (num g c.r)) (4 * T)
      (some (.tmS c'.q c'.a)) (regs e (num g c'.l) (num g c'.r)) := by
  intro T
  induction T with
  | zero => intro c c' h _; simp only [Machine.Reach] at h; subst h; exact Chain.nil _ _
  | succ T ih =>
    intro c c' h hB
    obtain ⟨c1, h1, h2⟩ := h
    have s1 := chain_step M hg V e c c1 h1 (hB 0 (by omega) c rfl)
      (hB 1 (by omega) c1 ⟨c1, h1, rfl⟩)
    have s2 := ih c1 c' h2 (fun T' hT' c'' hr => hB (T' + 1) (by omega) c'' ⟨c1, h1, hr⟩)
    have := Chain.append P s1 s2
    rwa [show 4 + 4 * T = 4 * (T + 1) by ring] at this

/-- On halting, the scanned symbol goes back on `R`: two visits. -/
theorem chain_halt (V e L : ℕ) (c : Cfg Λ g) (h : M.δ c.q c.a = none)
    (hb : num g (c.a :: c.r) ≤ V) (hg2 : 1 ≤ g) :
    Chain P V (some (.tmS c.q c.a)) (regs e L (num g c.r)) 2 (some .outS)
      (regs e L (num g (c.a :: c.r))) := by
  have hp : pushR M c.q c.a = .R := by simp [pushR, rt, h]
  have hw : wr M c.q c.a = c.a.val := by simp [wr, h]
  have c1 := chain_mul P V (.tmS c.q c.a) (.tmS' c.q c.a) (some .outS) .R g c.a.val
    (by decide) (by simp [prog]; omega) (by simp [prog, hp]) rfl rfl rfl rfl rfl
    (by simp [prog, hw]) rfl (by simp [prog, hp]) rfl rfl rfl (by simp [prog, h]) rfl
    (regs e L (num g c.r)) rfl (by simp only [regs_R]; exact (num_le_cons hg _ _).trans hb)
    (by simp only [regs_R]; simp only [num] at hb; linarith)
  rw [upd_regs_R, regs_R] at c1
  convert c1 using 3; simp only [num]; ring

/-- Clearing the tape: two visits, then the game halts. -/
theorem chain_clear (V e L R : ℕ) (hL : L ≤ V) (hR : R ≤ V) (hg2 : 1 ≤ g) :
    Chain P V (some .clrL) (regs e L R) 2 none (regs e 0 0) := by
  have v1 : Visit P .clrL (regs e L R) (regs e 0 R) (some .clrR) := by
    refine ⟨0, by simp [prog]; omega, by simp [prog], fun j' hj' => absurd hj' (Nat.not_lt_zero _),
      ?_, rfl⟩
    funext Y; cases Y <;> simp [prog, lp_eq, mv, regs, Function.update_apply, eR]
  have v2 : Visit P .clrR (regs e 0 R) (regs e 0 0) none := by
    refine ⟨0, by simp [prog]; omega, by simp [prog], fun j' hj' => absurd hj' (Nat.not_lt_zero _),
      ?_, rfl⟩
    funext Y; cases Y <;> simp [prog, lp_eq, mv, regs, Function.update_apply, eR]
  exact Chain.cons v1 (by simpa [prog, regs] using hL)
    (Chain.cons v2 (by simpa [prog, regs] using hR) (Chain.nil _ _))

/-- Reading the output: four visits a digit, four to finish. -/
theorem chain_out (hg3 : 3 ≤ g) (V : ℕ) : ∀ (rr : List (Fin g)) (e L : ℕ),
    num g rr ≤ V → (readOut rr e).1 ≤ V → L ≤ V →
    Chain P V (some .outS) (regs e L (num g rr)) (4 * (readOut rr e).2 + 4) none
      (regs (readOut rr e).1 0 0) := by
  intro rr
  induction rr with
  | nil =>
    intro e L _ hy hL
    have c1 := chain_div P V .outS (fun r => .outT (fing hg r)) .clrL .R g (by decide) hg
      (by simp [prog]) rfl rfl rfl rfl (fun j hj => by simp [prog]) (regs e L (num g []))
      rfl rfl rfl rfl rfl rfl (by simp [prog, regs, num, fing]) rfl (by simp [prog]; omega)
      (by simp [regs, num])
    simp only [upd_regs_R, regs_R, num, Nat.zero_div] at c1
    have c2 := chain_clear M hg V e L 0 hL (Nat.zero_le _) (by omega)
    have := Chain.append P c1 c2
    simp only [readOut, num]
    exact this
  | cons d rest ih =>
    intro e L hR hy hL
    have hfd : fing hg (num g (d :: rest) % g) = d := by rw [fing_mod]; rfl
    have hrest : num g rest ≤ V := (num_le_cons hg _ _).trans hR
    by_cases hd : d.val = 1 ∨ d.val = 2
    · have hr : readOut (d :: rest) e = ((readOut rest (2 * e + (d.val - 1))).1,
          (readOut rest (2 * e + (d.val - 1))).2 + 1) := by simp [readOut, hd]
      rw [hr] at hy ⊢
      have c1 := chain_div P V .outS (fun r => .outT (fing hg r)) (.accS d) .R g (by decide) hg
        (by simp [prog]) rfl rfl rfl rfl (fun j hj => by simp [prog])
        (regs e L (num g (d :: rest))) rfl rfl rfl rfl rfl rfl
        (by simp [prog, regs_R, hfd, hd]) rfl (by simp [prog]; omega)
        (by simp only [regs_R, num_div hg, List.tail_cons]; exact hrest)
      rw [upd_regs_R, regs_R, num_div hg, List.tail_cons] at c1
      have hy' := readOut_ge rest (2 * e + (d.val - 1))
      have c2 := chain_mul P V (.accS d) (.accS' d) (some .outS) .E 2 (d.val - 1) (by decide)
        (by simp [prog]; omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (regs e L (num g rest)) rfl (by simp only [regs_E]; omega) (by simp only [regs_E]; omega)
      rw [upd_regs_E, regs_E] at c2
      have c3 := ih (2 * e + (d.val - 1)) L hrest hy hL
      have := Chain.append P c1 (Chain.append P c2 c3)
      rw [show 4 * ((readOut rest (2 * e + (d.val - 1))).2 + 1) + 4 =
        2 + (2 + (4 * (readOut rest (2 * e + (d.val - 1))).2 + 4)) by ring]
      exact this
    · have hr : readOut (d :: rest) e = (e, 0) := by simp [readOut, hd]
      rw [hr] at hy ⊢
      have c1 := chain_div P V .outS (fun r => .outT (fing hg r)) .clrL .R g (by decide) hg
        (by simp [prog]) rfl rfl rfl rfl (fun j hj => by simp [prog])
        (regs e L (num g (d :: rest))) rfl rfl rfl rfl rfl rfl
        (by simp [prog, regs_R, hfd, hd]) rfl (by simp [prog]; omega)
        (by simp only [regs_R, num_div hg, List.tail_cons]; exact hrest)
      rw [upd_regs_R, regs_R, num_div hg, List.tail_cons] at c1
      have c2 := chain_clear M hg V e L (num g rest) hL hrest (by omega)
      simp only [Nat.mul_zero, Nat.zero_add]
      exact Chain.append P c1 c2

end phases

theorem regs_eR (x : ℕ) : regs x 0 0 = eR .E x := by
  funext W; cases W <;> simp [regs, eR]

/-- **Theorem 8.** The compiled game is in lowest terms.  Under the exhaustive clock it goes from
`2^x · P_tst` to `2^y`, where it halts, in at most `(4T + 6n + 4m + 9)(log₂ V + 5)` steps,
where `T` is the machine's running time, `n` and `m` the numbers of binary digits of input and
output, and `V` bounds the tape halves (as numbers in base `g`), the input and the output. -/
theorem theorem8 [Fintype Λ] [DecidableEq Λ] (M : Machine Λ g) (hg : 0 < g) (hg3 : 3 ≤ g)
    (x T : ℕ) (c : Cfg Λ g) (hreach : M.Reach hg T (initCfg M hg hg3 x) c)
    (hhalt : M.δ c.q c.a = none) (V : ℕ) (hx : x ≤ V) (hin : num g (inTape hg3 x) ≤ V)
    (hB : ∀ T' ≤ T, ∀ c', M.Reach hg T' (initCfg M hg hg3 x) c' →
      num g c'.l ≤ V ∧ num g c'.r ≤ V)
    (hh : num g (c.a :: c.r) ≤ V) (hy : (readOut (c.a :: c.r) 0).1 ≤ V) :
    (game (prog M hg)).LowestTerms ∧
    ∃ L, ExRun (game (prog M hg)) (vec (endV (some .tst) (eR .E x))) L
        (vec (endV none (eR .E (readOut (c.a :: c.r) 0).1))) ∧
      L.length ≤ (4 * T + 6 * (Nat.digits 2 x).length + 4 * (readOut (c.a :: c.r) 0).2 + 9) *
        (Nat.log 2 V + 5) ∧
      firstApp (game (prog M hg)) (vec (endV none (eR .E (readOut (c.a :: c.r) 0).1))) = none := by
  refine ⟨lowestTerms _ (wf M hg hg3), ?_⟩
  have c1 := chain_in M hg hg3 V x [] hx (by simpa using hin)
  simp only [List.append_nil, num] at c1
  have c2 := chain_start M hg V (inTape hg3 x) ((Nat.div_le_self _ _).trans hin) (by omega)
  have c3 := chain_tm M hg V 0 T (initCfg M hg hg3 x) c hreach hB
  simp only [initCfg, num] at c3
  have hcl := (hB T le_rfl c hreach).1
  have c4 := chain_halt M hg V 0 (num g c.l) c hhalt hh (by omega)
  have c5 := chain_out M hg hg3 V (c.a :: c.r) 0 (num g c.l) hh hy hcl
  have ch := Chain.append _ c1 (Chain.append _ c2 (Chain.append _ c3 (Chain.append _ c4 c5)))
  obtain ⟨L, hL, hlen⟩ := Chain.run _ (wf M hg hg3) ch
  rw [regs_eR, regs_eR] at hL
  refine ⟨L, hL, hlen.trans (Nat.mul_le_mul_right _ (by omega)), halted _ _⟩

theorem num_lt (hg : 0 < g) : ∀ l : List (Fin g), num g l < g ^ l.length := by
  intro l; induction l with
  | nil => simp [num]
  | cons d l ih =>
    simp only [num, List.length_cons, pow_succ]
    have := d.isLt
    nlinarith

theorem readOut_lt : ∀ (rr : List (Fin g)) (e : ℕ),
    (readOut rr e).1 < (e + 1) * 2 ^ (readOut rr e).2 := by
  intro rr; induction rr with
  | nil => intro e; simp [readOut]
  | cons d rest ih =>
    intro e; unfold readOut; split_ifs with hd
    · have := ih (2 * e + (d.val - 1))
      simp only [pow_succ]
      calc _ < (2 * e + (d.val - 1) + 1) * 2 ^ (readOut rest (2 * e + (d.val - 1))).2 := this
        _ ≤ (2 * e + 2) * 2 ^ (readOut rest (2 * e + (d.val - 1))).2 :=
            Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    · simp

theorem length_inTape (hg3 : 3 ≤ g) (x : ℕ) : (inTape hg3 x).length = (Nat.digits 2 x).length := by
  simp [inTape]

/-- **Theorem 8, with space `S`.** If every tape half on the run has at most `S` cells and the
input and output have at most `S` binary digits, the number of exhaustive steps is at most
`(4T + 6n + 4m + 9)((S + 1)(log₂ g + 1) + 5)`, i.e. `O((T + n + m) S log g)`. -/
theorem theorem8_space [Fintype Λ] [DecidableEq Λ] (M : Machine Λ g) (hg : 0 < g) (hg3 : 3 ≤ g)
    (x T S : ℕ) (c : Cfg Λ g) (hreach : M.Reach hg T (initCfg M hg hg3 x) c)
    (hhalt : M.δ c.q c.a = none)
    (hS : ∀ T' ≤ T, ∀ c', M.Reach hg T' (initCfg M hg hg3 x) c' →
      c'.l.length ≤ S ∧ c'.r.length ≤ S)
    (hn : (Nat.digits 2 x).length ≤ S) (hm : (readOut (c.a :: c.r) 0).2 ≤ S) :
    (game (prog M hg)).LowestTerms ∧
    ∃ L, ExRun (game (prog M hg)) (vec (endV (some .tst) (eR .E x))) L
        (vec (endV none (eR .E (readOut (c.a :: c.r) 0).1))) ∧
      L.length ≤ (4 * T + 6 * (Nat.digits 2 x).length + 4 * (readOut (c.a :: c.r) 0).2 + 9) *
        ((S + 1) * (Nat.log 2 g + 1) + 5) ∧
      firstApp (game (prog M hg)) (vec (endV none (eR .E (readOut (c.a :: c.r) 0).1))) = none := by
  have hg1 : 1 ≤ g := by omega
  have mono : ∀ k, k ≤ S + 1 → g ^ k ≤ g ^ (S + 1) := fun k hk => Nat.pow_le_pow_right hg hk
  have two_le : ∀ k, 2 ^ k ≤ g ^ k := fun k => Nat.pow_le_pow_left (by omega) k
  have hx : x ≤ g ^ (S + 1) := by
    have := Nat.lt_base_pow_length_digits (b := 2) (m := x) (by norm_num)
    have := two_le (Nat.digits 2 x).length
    have := mono _ (by omega : (Nat.digits 2 x).length ≤ S + 1)
    omega
  have hin : num g (inTape hg3 x) ≤ g ^ (S + 1) := by
    have := num_lt hg (inTape hg3 x); rw [length_inTape] at this
    have := mono _ (by omega : (Nat.digits 2 x).length ≤ S + 1); omega
  have hB : ∀ T' ≤ T, ∀ c', M.Reach hg T' (initCfg M hg hg3 x) c' →
      num g c'.l ≤ g ^ (S + 1) ∧ num g c'.r ≤ g ^ (S + 1) := by
    intro T' hT' c' hr
    obtain ⟨h1, h2⟩ := hS T' hT' c' hr
    have := num_lt hg c'.l; have := num_lt hg c'.r
    have := mono _ (by omega : c'.l.length ≤ S + 1); have := mono _ (by omega : c'.r.length ≤ S + 1)
    omega
  have hh : num g (c.a :: c.r) ≤ g ^ (S + 1) := by
    have := num_lt hg (c.a :: c.r)
    have := (hS T le_rfl c hreach).2
    have := mono _ (by simp; omega : (c.a :: c.r).length ≤ S + 1); omega
  have hy : (readOut (c.a :: c.r) 0).1 ≤ g ^ (S + 1) := by
    have := readOut_lt (c.a :: c.r) 0
    have := two_le (readOut (c.a :: c.r) 0).2
    have := mono _ (by omega : (readOut (c.a :: c.r) 0).2 ≤ S + 1)
    omega
  obtain ⟨hlow, L, hL, hlen, hhalt'⟩ :=
    theorem8 M hg hg3 x T c hreach hhalt (g ^ (S + 1)) hx hin hB hh hy
  refine ⟨hlow, L, hL, hlen.trans (Nat.mul_le_mul_left _ ?_), hhalt'⟩
  have hlog : Nat.log 2 (g ^ (S + 1)) < (S + 1) * (Nat.log 2 g + 1) := by
    apply Nat.log_lt_of_lt_pow (by positivity)
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) g
    calc g ^ (S + 1) < (2 ^ (Nat.log 2 g + 1)) ^ (S + 1) :=
          Nat.pow_lt_pow_left this (by omega)
      _ = 2 ^ ((S + 1) * (Nat.log 2 g + 1)) := by rw [← pow_mul, Nat.mul_comm]
  omega

end

end FractranRunsGap.T8
