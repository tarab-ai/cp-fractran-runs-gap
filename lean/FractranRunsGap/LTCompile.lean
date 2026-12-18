import FractranRunsGap.Theorem2a
import FractranRunsGap.TMGame

/-!
# Theorem 8, part 1: from a register program to a lowest-terms game under the exhaustive clock

A *register program* has control states `s`.  A visit to `s` first runs one loop
`src^p → dst^q` while possible, then takes the first exit `X^r → t` (with extra numerator
`A`) that applies.  It is compiled into a game in lowest terms whose primes are the registers
and, for each state, two marker primes `M_s, M'_s`, a one-off prime `Q_s` and a pending prime
`P_s`.  The loop becomes `M_s src^p → M'_s² dst^q`, `M'_s src^p → M_s² dst^q`, so that under
the exhaustive clock the number of transfers doubles at each step.  The fractions are listed
as: all loops, all exits `Q_s X^r → P_t A`, all marker deletions `M_s → 1`, `M'_s → 1`, all
pending rules `P_s → Q_s M_s`.
-/

namespace FractranRunsGap.LT

open Classical TM

noncomputable section

variable {K : Type} [Fintype K] [DecidableEq K]

inductive Pm (K : Type) | reg (X : Reg) | mk (s : K) | mk' (s : K) | qq (s : K) | pp (s : K) | dead
  deriving DecidableEq

def Pm.code : Pm K → Fin 6 × Option K × Option Reg
  | .reg X => (0, none, some X) | .mk s => (1, some s, none) | .mk' s => (2, some s, none)
  | .qq s => (3, some s, none) | .pp s => (4, some s, none) | .dead => (5, none, none)

instance : Fintype (Pm K) :=
  Fintype.ofInjective Pm.code (by intro x y h; cases x <;> cases y <;> simp_all [Pm.code])

/-- A vector over the primes, given by its parts. -/
def cv (ρ : Reg → ℕ) (a b qv pv : K → ℕ) (dd : ℕ) : Pm K → ℕ
  | .reg X => ρ X | .mk s => a s | .mk' s => b s | .qq s => qv s | .pp s => pv s | .dead => dd

def δ (s : K) (n : ℕ) : K → ℕ := fun s' => if s' = s then n else 0
def δo (t : Option K) : K → ℕ := fun s' => if t = some s' then 1 else 0

theorem cv_le_iff {B ρ : Reg → ℕ} {aB bB qB pB a b qv pv : K → ℕ} {dB dd : ℕ} :
    (∀ x, cv B aB bB qB pB dB x ≤ cv ρ a b qv pv dd x) ↔
      (∀ X, B X ≤ ρ X) ∧ (∀ s, aB s ≤ a s) ∧ (∀ s, bB s ≤ b s) ∧ (∀ s, qB s ≤ qv s) ∧
        (∀ s, pB s ≤ pv s) ∧ dB ≤ dd := by
  constructor
  · intro h
    exact ⟨fun X => h (.reg X), fun s => h (.mk s), fun s => h (.mk' s), fun s => h (.qq s),
      fun s => h (.pp s), h .dead⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ x
    cases x with
    | reg X => exact h1 X
    | mk s => exact h2 s
    | mk' s => exact h3 s
    | qq s => exact h4 s
    | pp s => exact h5 s
    | dead => exact h6

theorem cv_step (ρ B A : Reg → ℕ) (a b qv pv aB bB qB pB aA bA qA pA : K → ℕ) (dd dB dA : ℕ) :
    (fun x => cv ρ a b qv pv dd x - cv B aB bB qB pB dB x + cv A aA bA qA pA dA x) =
      cv (fun X => ρ X - B X + A X) (fun s => a s - aB s + aA s) (fun s => b s - bB s + bA s)
        (fun s => qv s - qB s + qA s) (fun s => pv s - pB s + pA s) (dd - dB + dA) := by
  funext x; cases x <;> rfl

theorem δ_le_iff (s : K) (n : ℕ) (f : K → ℕ) : (∀ s', δ s n s' ≤ f s') ↔ n ≤ f s := by
  constructor
  · intro h; simpa [δ] using h s
  · intro h s'; unfold δ; split_ifs with h'
    · subst h'; exact h
    · exact Nat.zero_le _

theorem zero_le_fun (f : K → ℕ) : ∀ s, (0 : K → ℕ) s ≤ f s := fun _ => Nat.zero_le _
theorem zero_le_reg (f : Reg → ℕ) : ∀ s, (0 : Reg → ℕ) s ≤ f s := fun _ => Nat.zero_le _

structure Exit (K : Type) where
  X : Reg
  r : ℕ
  t : Option K
  A : Reg → ℕ

/-- A register program: one loop and `nE` exits per state; `W` fraction slots per state. -/
structure Prog (K : Type) where
  src : K → Reg
  dst : K → Reg
  p : K → ℕ
  q : K → ℕ
  ex : K → ℕ → Exit K
  nE : ℕ
  W : ℕ

/-- The fraction in group `gr` (loops, exits, deletions, pending), state `s`, slot `j`. -/
def frac (P : Prog K) (gr : ℕ) (s : K) (j : ℕ) : (Pm K → ℕ) × (Pm K → ℕ) :=
  let dead := (cv 0 0 0 0 0 1, cv 0 0 0 0 0 0)
  if gr = 0 then
    if j = 0 then (cv (eR (P.src s) (P.p s)) (δ s 1) 0 0 0 0, cv (eR (P.dst s) (P.q s)) 0 (δ s 2) 0 0 0)
    else if j = 1 then
      (cv (eR (P.src s) (P.p s)) 0 (δ s 1) 0 0 0, cv (eR (P.dst s) (P.q s)) (δ s 2) 0 0 0 0)
    else dead
  else if gr = 1 then
    if j < P.nE then
      (cv (eR (P.ex s j).X (P.ex s j).r) 0 0 (δ s 1) 0 0, cv (P.ex s j).A 0 0 0 (δo (P.ex s j).t) 0)
    else dead
  else if gr = 2 then
    if j = 0 then (cv 0 (δ s 1) 0 0 0 0, cv 0 0 0 0 0 0)
    else if j = 1 then (cv 0 0 (δ s 1) 0 0 0, cv 0 0 0 0 0 0) else dead
  else if j = 0 then (cv 0 0 0 0 (δ s 1) 0, cv 0 (δ s 1) 0 (δ s 1) 0 0) else dead

abbrev nK (K : Type) [Fintype K] := Fintype.card K
abbrev dP (K : Type) [Fintype K] [DecidableEq K] := Fintype.card (Pm K)

def kE : K ≃ Fin (nK K) := Fintype.equivFin _
def pE : Pm K ≃ Fin (dP K) := Fintype.equivFin _

variable (P : Prog K)

abbrev mF := 4 * nK K * P.W

/-- Index of the fraction `(gr, s, j)`. -/
def idx (gr : ℕ) (s : K) (j : ℕ) (hg : gr < 4) (hj : j < P.W) : Fin (mF P) :=
  ⟨(gr * nK K + kE s) * P.W + j, by
    have h1 := (kE s).isLt
    have h2 : gr * nK K + kE s + 1 ≤ 4 * nK K := by nlinarith
    calc (gr * nK K + kE s) * P.W + j < (gr * nK K + kE s + 1) * P.W := by nlinarith
      _ ≤ 4 * nK K * P.W := Nat.mul_le_mul_right _ h2⟩

def jD (i : Fin (mF P)) : ℕ := i % P.W
def sD (i : Fin (mF P)) : K :=
  kE.symm ⟨(i / P.W) % nK K, Nat.mod_lt _ (by
    have := i.isLt; rcases Nat.eq_zero_or_pos (nK K) with h | h
    · simp [mF, h] at this
    · exact h)⟩
def gD (i : Fin (mF P)) : ℕ := (i / P.W) / nK K

theorem decode (gr : ℕ) (s : K) (j : ℕ) (hg : gr < 4) (hj : j < P.W) :
    gD P (idx P gr s j hg hj) = gr ∧ sD P (idx P gr s j hg hj) = s ∧ jD P (idx P gr s j hg hj) = j := by
  have hW : 0 < P.W := by omega
  have hks := (kE s).isLt
  have e1 : ((gr * nK K + kE s) * P.W + j) / P.W = gr * nK K + kE s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hj, Nat.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · unfold gD idx; simp only; rw [e1, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hks, Nat.zero_add]
  · unfold sD idx; simp only
    have : (gr * nK K + (kE s : ℕ)) % nK K = kE s := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hks]
    simp only [e1, this, Fin.eta, Equiv.symm_apply_apply]
  · unfold jD idx; simp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem gD_lt (i : Fin (mF P)) : gD P i < 4 := by
  unfold gD
  have hi := i.isLt
  rcases Nat.eq_zero_or_pos (nK K) with h | h
  · simp [mF, h] at hi
  rcases Nat.eq_zero_or_pos P.W with hw | hw
  · simp [mF, hw] at hi
  rw [Nat.div_div_eq_div_mul]
  apply Nat.div_lt_of_lt_mul
  calc (i : ℕ) < 4 * nK K * P.W := hi
    _ = P.W * nK K * 4 := by ring

theorem jD_lt (i : Fin (mF P)) : jD P i < P.W := by
  unfold jD; apply Nat.mod_lt
  rcases Nat.eq_zero_or_pos P.W with hw | hw
  · have := i.isLt; simp [mF, hw] at this
  · exact hw

theorem idx_decode (i : Fin (mF P)) : idx P (gD P i) (sD P i) (jD P i) (gD_lt P i) (jD_lt P i) = i := by
  apply Fin.ext
  unfold idx gD sD jD; simp only [Equiv.apply_symm_apply]
  have h1 := Nat.div_add_mod (i : ℕ) P.W
  have h2 := Nat.div_add_mod ((i : ℕ) / P.W) (nK K)
  nlinarith

theorem lex_lt {a b J j W : ℕ} (hJ : J < W) (hj : j < W) (h : a * W + J < b * W + j) :
    a < b ∨ (a = b ∧ J < j) := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact Or.inl h1
  · subst h1; right; exact ⟨rfl, by omega⟩
  · exfalso
    have : (b + 1) * W ≤ a * W := Nat.mul_le_mul_right _ h1
    nlinarith

theorem lex_eq {a b J j W : ℕ} (hJ : J < W) (hj : j < W) (h : a * W + J = b * W + j) :
    a = b ∧ J = j := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exfalso; have : (a + 1) * W ≤ b * W := Nat.mul_le_mul_right _ h1; nlinarith
  · subst h1; exact ⟨rfl, by omega⟩
  · exfalso; have : (b + 1) * W ≤ a * W := Nat.mul_le_mul_right _ h1; nlinarith

/-- Fractions listed before `(gr, s, j)` come earlier in the lexicographic order. -/
theorem lt_idx {gr : ℕ} {s : K} {j : ℕ} {hg : gr < 4} {hj : j < P.W} {i : Fin (mF P)}
    (h : i < idx P gr s j hg hj) :
    gD P i < gr ∨ (gD P i = gr ∧ ((kE (sD P i) : ℕ) < kE s ∨ (sD P i = s ∧ jD P i < j))) := by
  have e := idx_decode P i
  rw [← e] at h
  have h' : ((gD P i * nK K + kE (sD P i)) * P.W + jD P i : ℕ) < (gr * nK K + kE s) * P.W + j := h
  have hk1 := (kE (sD P i)).isLt
  have hk2 := (kE s).isLt
  rcases lex_lt (jD_lt P i) hj h' with h1 | ⟨h1, h2⟩
  · rcases lex_lt (a := gD P i) (b := gr) hk1 hk2 h1 with h3 | ⟨h3, h4⟩
    · exact Or.inl h3
    · exact Or.inr ⟨h3, Or.inl h4⟩
  · obtain ⟨h3, h4⟩ := lex_eq (a := gD P i) (b := gr) hk1 hk2 h1
    right; refine ⟨h3, Or.inr ⟨?_, h2⟩⟩
    have : kE (sD P i) = kE s := Fin.ext h4
    exact kE.injective this

def game : Game (dP K) (mF P) :=
  ⟨fun i x => (frac P (gD P i) (sD P i) (jD P i)).1 (pE.symm x),
   fun i x => (frac P (gD P i) (sD P i) (jD P i)).2 (pE.symm x)⟩

def vec (w : Pm K → ℕ) : Fin (dP K) → ℕ := fun x => w (pE.symm x)

def AppP (f : (Pm K → ℕ) × (Pm K → ℕ)) (w : Pm K → ℕ) : Prop := ∀ x, f.1 x ≤ w x

theorem applies_iff (i : Fin (mF P)) (w : Pm K → ℕ) :
    (game P).Applies i (vec w) ↔ AppP (frac P (gD P i) (sD P i) (jD P i)) w := by
  constructor
  · intro h x; have := h (pE x); simpa [game, vec] using this
  · intro h x; exact h (pE.symm x)

/-- The first fraction that applies, from the lexicographic order. -/
theorem first_of {gr : ℕ} {s : K} {j : ℕ} (hg : gr < 4) (hj : j < P.W) (w : Pm K → ℕ)
    (happ : AppP (frac P gr s j) w)
    (hprev : ∀ gr' s' j', gr' < 4 → j' < P.W →
      (gr' < gr ∨ (gr' = gr ∧ ((kE s' : ℕ) < kE s ∨ (s' = s ∧ j' < j)))) →
      ¬ AppP (frac P gr' s' j') w) :
    firstApp (game P) (vec w) = some (idx P gr s j hg hj) := by
  obtain ⟨d1, d2, d3⟩ := decode P gr s j hg hj
  rw [firstApp_eq_some, applies_iff, d1, d2, d3]
  refine ⟨happ, fun i hi hai => ?_⟩
  rw [applies_iff] at hai
  exact hprev _ _ _ (gD_lt P i) (jD_lt P i) (lt_idx P hi) hai

theorem no_first (w : Pm K → ℕ)
    (hno : ∀ gr s j, gr < 4 → j < P.W → ¬ AppP (frac P gr s j) w) :
    firstApp (game P) (vec w) = none := by
  rw [firstApp_eq_none]
  intro i hi; rw [applies_iff] at hi
  exact hno _ _ _ (gD_lt P i) (jD_lt P i) hi

/-- An exhaustive step along prescribed states. -/
theorem exStep_path {d m : ℕ} (G : Game d m) (u : ℕ → Fin d → ℕ) (i : Fin m) (k : ℕ) (hk : 0 < k)
    (hfirst : firstApp G (u 0) = some i) (happ : ∀ j < k, G.Applies i (u j))
    (hstep : ∀ j < k, ∀ p, u (j + 1) p = u j p - G.b i p + G.a i p)
    (hfail : ¬ G.Applies i (u k)) : ExStep G (u 0) i (u k) := by
  have hap : ∀ j ≤ k, applyN G i (u 0) j = u j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; funext p; simp only [applyN]; rw [ih (by omega), hstep j (by omega)]
  refine ⟨hfirst, k, hk, fun j hj => ?_, ?_, (hap k le_rfl).symm⟩
  · rw [hap j hj.le]; exact happ j hj
  · rw [hap k le_rfl]; exact hfail

/-! ### Which fractions apply -/

theorem δ_self (s : K) (n : ℕ) : δ s n s = n := by simp [δ]
theorem δ_ne {s s' : K} (h : s' ≠ s) (n : ℕ) : δ s n s' = 0 := by simp [δ, h]
theorem δ_zero (s : K) : δ s 0 = 0 := by funext s'; simp [δ]
theorem δo_none : (δo (none : Option K)) = 0 := by funext s'; simp [δo]
theorem δo_some (s : K) : δo (some s) = δ s 1 := by funext s'; simp [δo, δ, eq_comm]

theorem app_frac (gr : ℕ) (s : K) (j : ℕ) (hg : gr < 4) (ρ : Reg → ℕ) (a b qv pv : K → ℕ) :
    AppP (frac P gr s j) (cv ρ a b qv pv 0) ↔
      (gr = 0 ∧ j = 0 ∧ 1 ≤ a s ∧ P.p s ≤ ρ (P.src s)) ∨
      (gr = 0 ∧ j = 1 ∧ 1 ≤ b s ∧ P.p s ≤ ρ (P.src s)) ∨
      (gr = 1 ∧ j < P.nE ∧ 1 ≤ qv s ∧ (P.ex s j).r ≤ ρ (P.ex s j).X) ∨
      (gr = 2 ∧ j = 0 ∧ 1 ≤ a s) ∨ (gr = 2 ∧ j = 1 ∧ 1 ≤ b s) ∨ (gr = 3 ∧ j = 0 ∧ 1 ≤ pv s) := by
  unfold AppP frac
  have hdead : ¬ (∀ x, (cv 0 0 0 0 0 1 : Pm K → ℕ) x ≤ cv ρ a b qv pv 0 x) := by
    intro h; have := h .dead; simp [cv] at this
  rcases (show gr = 0 ∨ gr = 1 ∨ gr = 2 ∨ gr = 3 by omega) with rfl | rfl | rfl | rfl
  · simp only [if_true]
    split_ifs with h1 h2
    · subst h1; simp only [cv_le_iff, δ_le_iff, eR_le_iff]
      simp [zero_le_fun, zero_le_reg, and_comm]
    · subst h2; simp only [cv_le_iff, δ_le_iff, eR_le_iff]
      simp [zero_le_fun, zero_le_reg, and_comm]
    · simp only; constructor
      · intro h; exact absurd h hdead
      · intro h; exfalso; simp only [true_and, false_and, or_false, false_or] at h; omega
  · simp only [show (1 : ℕ) ≠ 0 by decide, if_false, if_true]
    split_ifs with h1
    · simp only [cv_le_iff, δ_le_iff, eR_le_iff]
      simp [zero_le_fun, h1, and_comm]
    · simp only; constructor
      · intro h; exact absurd h hdead
      · intro h; exfalso; simp only [true_and, false_and, or_false, false_or] at h; omega
  · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, if_false, if_true]
    split_ifs with h1 h2
    · subst h1; simp only [cv_le_iff, δ_le_iff]; simp [zero_le_fun, zero_le_reg]
    · subst h2; simp only [cv_le_iff, δ_le_iff]; simp [zero_le_fun, zero_le_reg]
    · simp only; constructor
      · intro h; exact absurd h hdead
      · intro h; exfalso; simp only [true_and, false_and, or_false, false_or] at h; omega
  · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, if_false]
    split_ifs with h1
    · subst h1; simp only [cv_le_iff, δ_le_iff]; simp [zero_le_fun, zero_le_reg]
    · simp only; constructor
      · intro h; exact absurd h hdead
      · intro h; exfalso; simp only [true_and, false_and, or_false, false_or] at h; omega

/-! ### Exhaustive steps of the compiled game -/

theorem exStep_frac {gr : ℕ} {s : K} {j : ℕ} (hg : gr < 4) (hj : j < P.W) (u : ℕ → Pm K → ℕ)
    (k : ℕ) (hk : 0 < k) (hfirst : firstApp (game P) (vec (u 0)) = some (idx P gr s j hg hj))
    (happ : ∀ j' < k, AppP (frac P gr s j) (u j'))
    (hstep : ∀ j' < k, u (j' + 1) = fun x => u j' x - (frac P gr s j).1 x + (frac P gr s j).2 x)
    (hfail : ¬ AppP (frac P gr s j) (u k)) :
    ExStep (game P) (vec (u 0)) (idx P gr s j hg hj) (vec (u k)) := by
  obtain ⟨d1, d2, d3⟩ := decode P gr s j hg hj
  apply exStep_path (game P) (fun t => vec (u t)) _ k hk hfirst
  · intro t ht; rw [applies_iff, d1, d2, d3]; exact happ t ht
  · intro t ht x; simp only [vec, game, d1, d2, d3]; rw [hstep t ht]
  · rw [applies_iff, d1, d2, d3]; exact hfail

theorem ExRun.append {d m : ℕ} {G : Game d m} {v v1 v2 : Fin d → ℕ} {L1 L2 : List (Fin m)}
    (h1 : ExRun G v L1 v1) (h2 : ExRun G v1 L2 v2) : ExRun G v (L1 ++ L2) v2 := by
  induction h1 with
  | nil => exact h2
  | cons hs _ ih => exact ExRun.cons hs (ih h2)

theorem ExRun.single {d m : ℕ} {G : Game d m} {v v1 : Fin d → ℕ} {i : Fin m}
    (h : ExStep G v i v1) : ExRun G v [i] v1 := ExRun.cons h (ExRun.nil _)

/-- Program conditions: loops move between different registers, take at least one unit, and
exits do not refill the loop's source; an exit that takes `X` does not give `X` back. -/
structure WF : Prop where
  two : 2 ≤ P.W
  nE_le : P.nE ≤ P.W
  sd : ∀ s, P.src s ≠ P.dst s
  p_pos : ∀ s, 1 ≤ P.p s
  A_src : ∀ s j, j < P.nE → (P.ex s j).A (P.src s) = 0
  A_X : ∀ s j, j < P.nE → 0 < (P.ex s j).r → (P.ex s j).A (P.ex s j).X = 0

theorem lowestTerms (hw : WF P) : (game P).LowestTerms := by
  intro i x
  simp only [game]
  generalize pE.symm x = y
  have hg := gD_lt P i
  generalize gD P i = gr at hg ⊢
  generalize sD P i = s
  generalize jD P i = j
  unfold frac
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> cases y <;> simp [cv, δ, δo, eR] <;> (try split_ifs) <;> (try simp_all)
  all_goals first
    | (rename_i X
       by_cases hX : X = P.src s
       · right; intro hd; exact absurd (hX.symm.trans hd) (hw.sd s)
       · left; intro h; exact absurd h hX)
    | (rename_i X
       by_cases hX : X = (P.ex s j).X
       · by_cases hr : (P.ex s j).r = 0
         · left; intro _; exact hr
         · right; rw [hX]; exact hw.A_X s j ‹_› (Nat.pos_of_ne_zero hr)
       · left; intro h; exact absurd h hX)

/-! ### The phases of a visit -/

def pendV (s : K) (ρ : Reg → ℕ) : Pm K → ℕ := cv ρ 0 0 0 (δ s 1) 0
def loopV (s : K) (ρ : Reg → ℕ) (a b : ℕ) : Pm K → ℕ := cv ρ (δ s a) (δ s b) (δ s 1) 0 0
def exV (s : K) (t : Option K) (ρ : Reg → ℕ) (a b : ℕ) : Pm K → ℕ :=
  cv ρ (δ s a) (δ s b) 0 (δo t) 0
def endV (t : Option K) (ρ : Reg → ℕ) : Pm K → ℕ := cv ρ 0 0 0 (δo t) 0

theorem ne_of_kE_lt {s s' : K} (h : (kE s' : ℕ) < kE s) : s' ≠ s := by
  rintro rfl; omega

/-- At a vector whose control primes all belong to `s` (pending primes aside), a fraction of
another state applies only if it is that state's pending rule. -/
theorem other_app {s s' : K} (hs : s' ≠ s) {gr j : ℕ} (hg : gr < 4) (ρ : Reg → ℕ) (a b c : ℕ)
    (pv : K → ℕ) (h : AppP (frac P gr s' j) (cv ρ (δ s a) (δ s b) (δ s c) pv 0)) :
    gr = 3 ∧ j = 0 ∧ 1 ≤ pv s' := by
  rw [app_frac P gr s' j hg] at h
  simp only [δ_ne hs] at h
  omega

theorem mv_src_dst (hw : WF P) (s : K) (ρ : Reg → ℕ) (x y : ℕ) :
    mv ρ (P.src s) (P.dst s) x y (P.src s) = x := mv_X (hw.sd s) x y

/-- Pending rule: `P_s → Q_s M_s`. -/
theorem step_pend (s : K) (ρ : Reg → ℕ) (hW : 0 < P.W) :
    ExStep (game P) (vec (pendV s ρ)) (idx P 3 s 0 (by norm_num) hW) (vec (loopV s ρ 1 0)) := by
  have := exStep_frac P (by norm_num : 3 < 4) hW
    (fun t => if t = 0 then pendV s ρ else loopV s ρ 1 0) 1 one_pos
    (by
      simp only [if_true]
      apply first_of
      · unfold pendV; rw [app_frac P 3 s 0 (by norm_num)]; simp [δ]
      · intro gr' s' j' hg' _ hlt
        unfold pendV
        rw [show (0 : K → ℕ) = δ s 0 from (δ_zero s).symm]
        rcases hlt with h | ⟨rfl, h | ⟨rfl, h⟩⟩
        · rw [app_frac P gr' s' j' hg']; simp [δ]; omega
        · intro ha; have := other_app P (ne_of_kE_lt h) hg' ρ 0 0 0 _ ha; simp [δ, ne_of_kE_lt h] at this
        · omega)
    (fun t ht => by
      obtain rfl : t = 0 := by omega
      simp only [if_true]; unfold pendV; rw [app_frac P 3 s 0 (by norm_num)]; simp [δ])
    (fun t ht => by
      obtain rfl : t = 0 := by omega
      simp only [if_true, Nat.zero_add, one_ne_zero, if_false]
      unfold pendV loopV frac
      simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, if_false, if_true]
      rw [cv_step]
      congr 1 <;> funext x <;> simp [δ] <;> split_ifs <;> simp)
    (by
      simp only [one_ne_zero, if_false]; unfold loopV
      rw [app_frac P 3 s 0 (by norm_num)]; simp)
  simpa using this

/-- Registers after `j` transfers of the loop of `s`. -/
def tr (s : K) (ρ : Reg → ℕ) (j : ℕ) : Reg → ℕ :=
  mv ρ (P.src s) (P.dst s) (ρ (P.src s) - P.p s * j) (ρ (P.dst s) + P.q s * j)

theorem tr_zero (s : K) (ρ : Reg → ℕ) : tr P s ρ 0 = ρ := by
  simp [tr, mv_self]

theorem tr_src (hw : WF P) (s : K) (ρ : Reg → ℕ) (j : ℕ) :
    tr P s ρ j (P.src s) = ρ (P.src s) - P.p s * j := mv_X (hw.sd s) _ _

theorem tr_step (hw : WF P) (s : K) (ρ : Reg → ℕ) (j : ℕ)
    (hj : P.p s * (j + 1) ≤ ρ (P.src s)) :
    tr P s ρ (j + 1) = fun Y => tr P s ρ j Y - eR (P.src s) (P.p s) Y + eR (P.dst s) (P.q s) Y := by
  funext Y
  have hsd := hw.sd s
  rw [Nat.mul_succ] at hj
  by_cases h1 : Y = P.src s
  · subst h1; simp only [tr, mv_X hsd, eR, if_true, if_neg hsd]; rw [Nat.mul_succ]; omega
  · by_cases h2 : Y = P.dst s
    · subst h2; simp only [tr, mv_Y, eR, if_true, if_neg (Ne.symm hsd)]; rw [Nat.mul_succ]; omega
    · simp only [tr, mv_o h1 h2, eR, if_neg h1, if_neg h2]; omega

theorem tr_tr (hw : WF P) (s : K) (ρ : Reg → ℕ) (j j' : ℕ)
    (hj : P.p s * j ≤ ρ (P.src s)) : tr P s (tr P s ρ j) j' = tr P s ρ (j + j') := by
  have hsd := hw.sd s
  funext Y
  by_cases h1 : Y = P.src s
  · subst h1; simp only [tr, mv_X hsd]; rw [Nat.mul_add]; omega
  · by_cases h2 : Y = P.dst s
    · subst h2; simp only [tr, mv_Y, mv_X hsd]; rw [Nat.mul_add]; omega
    · simp only [tr, mv_o h1 h2]

/-- Registers after the whole loop of `s`. -/
def lp (s : K) (ρ : Reg → ℕ) : Reg → ℕ := tr P s ρ (ρ (P.src s) / P.p s)

theorem lp_src (hw : WF P) (s : K) (ρ : Reg → ℕ) : lp P s ρ (P.src s) = ρ (P.src s) % P.p s := by
  unfold lp; rw [tr_src P hw]
  have := Nat.div_add_mod (ρ (P.src s)) (P.p s); omega

theorem lp_tr (hw : WF P) (s : K) (ρ : Reg → ℕ) (j : ℕ) (hj : j ≤ ρ (P.src s) / P.p s) :
    lp P s (tr P s ρ j) = lp P s ρ := by
  have hp := hw.p_pos s
  have hle : P.p s * j ≤ ρ (P.src s) :=
    (Nat.mul_le_mul_left _ hj).trans (Nat.mul_div_le _ _)
  unfold lp
  rw [tr_tr P hw s ρ j _ hle, tr_src P hw]
  congr 1
  have e : ρ (P.src s) = (ρ (P.src s) - P.p s * j) + P.p s * j := by omega
  conv_rhs => rw [e]
  rw [Nat.add_mul_div_left _ _ (by omega)]; omega

/-- First loop fraction `M_s src^p → M'_s² dst^q`, used `k = min(a, ⌊src/p⌋)` times. -/
theorem step_loop0 (hw : WF P) (s : K) (ρ : Reg → ℕ) (a b : ℕ) (ha : 1 ≤ a)
    (hn : P.p s ≤ ρ (P.src s)) :
    ExStep (game P) (vec (loopV s ρ a b)) (idx P 0 s 0 (by norm_num) (by have := hw.two; omega))
      (vec (loopV s (tr P s ρ (min a (ρ (P.src s) / P.p s))) (a - min a (ρ (P.src s) / P.p s))
        (b + 2 * min a (ρ (P.src s) / P.p s)))) := by
  have hp := hw.p_pos s
  obtain ⟨n, hn_def⟩ : ∃ n, ρ (P.src s) / P.p s = n := ⟨_, rfl⟩
  rw [hn_def]
  obtain ⟨k, hk⟩ : ∃ k, min a n = k := ⟨_, rfl⟩
  rw [hk]
  have hk1 : k ≤ a := hk ▸ min_le_left _ _
  have hk2 : k ≤ n := hk ▸ min_le_right _ _
  have hk3 : k = a ∨ k = n := hk ▸ min_choice _ _
  have hn1 : 1 ≤ n := hn_def ▸ (Nat.le_div_iff_mul_le hp).2 (by omega)
  have hlt : ρ (P.src s) < P.p s * n + P.p s := by
    have := Nat.lt_mul_div_succ (ρ (P.src s)) hp; rw [hn_def, Nat.mul_succ] at this; exact this
  have hpk : ∀ j, j ≤ n → P.p s * j ≤ ρ (P.src s) := fun j hj =>
    (Nat.mul_le_mul_left _ hj).trans (hn_def ▸ Nat.mul_div_le _ _)
  have := exStep_frac P (gr := 0) (s := s) (j := 0) (by norm_num : 0 < 4) (by have := hw.two; omega)
    (fun j => loopV s (tr P s ρ j) (a - j) (b + 2 * j)) k (by omega)
    (by
      simp only [tr_zero, Nat.sub_zero, Nat.mul_zero, Nat.add_zero]
      apply first_of
      · unfold loopV; rw [app_frac P 0 s 0 (by norm_num)]; simp [δ]; omega
      · intro gr' s' j' hg' _ hlt
        rcases hlt with h | ⟨rfl, h | ⟨rfl, h⟩⟩
        · omega
        · intro ha'; have := other_app P (ne_of_kE_lt h) hg' ρ a b 1 0 ha'; simp at this
        · omega)
    (fun j hj => by
      unfold loopV; rw [app_frac P 0 s 0 (by norm_num), tr_src P hw]
      have := hpk (j + 1) (by omega); rw [Nat.mul_succ] at this
      left; simp [δ]; omega)
    (fun j hj => by
      have := hpk (j + 1) (by omega)
      unfold loopV frac; simp only [if_true]
      rw [cv_step, tr_step P hw s ρ j this]
      congr 1 <;> funext x <;> simp [δ] <;> split_ifs <;> omega)
    (by
      unfold loopV; rw [app_frac P 0 s 0 (by norm_num), tr_src P hw]
      simp [δ]
      rcases hk3 with h | h
      · subst h; omega
      · subst h; omega)
  simpa [tr_zero] using this

/-- Second loop fraction `M'_s src^p → M_s² dst^q`, when no `M_s` is left. -/
theorem step_loop1 (hw : WF P) (s : K) (ρ : Reg → ℕ) (b : ℕ) (hb : 1 ≤ b)
    (hn : P.p s ≤ ρ (P.src s)) :
    ExStep (game P) (vec (loopV s ρ 0 b)) (idx P 0 s 1 (by norm_num) (by have := hw.two; omega))
      (vec (loopV s (tr P s ρ (min b (ρ (P.src s) / P.p s))) (2 * min b (ρ (P.src s) / P.p s))
        (b - min b (ρ (P.src s) / P.p s)))) := by
  have hp := hw.p_pos s
  obtain ⟨n, hn_def⟩ : ∃ n, ρ (P.src s) / P.p s = n := ⟨_, rfl⟩
  rw [hn_def]
  obtain ⟨k, hk⟩ : ∃ k, min b n = k := ⟨_, rfl⟩
  rw [hk]
  have hk1 : k ≤ b := hk ▸ min_le_left _ _
  have hk2 : k ≤ n := hk ▸ min_le_right _ _
  have hk3 : k = b ∨ k = n := hk ▸ min_choice _ _
  have hn1 : 1 ≤ n := hn_def ▸ (Nat.le_div_iff_mul_le hp).2 (by omega)
  have hlt : ρ (P.src s) < P.p s * n + P.p s := by
    have := Nat.lt_mul_div_succ (ρ (P.src s)) hp; rw [hn_def, Nat.mul_succ] at this; exact this
  have hpk : ∀ j, j ≤ n → P.p s * j ≤ ρ (P.src s) := fun j hj =>
    (Nat.mul_le_mul_left _ hj).trans (hn_def ▸ Nat.mul_div_le _ _)
  have := exStep_frac P (gr := 0) (s := s) (j := 1) (by norm_num : 0 < 4) (by have := hw.two; omega)
    (fun j => loopV s (tr P s ρ j) (2 * j) (b - j)) k (by omega)
    (by
      simp only [tr_zero, Nat.sub_zero, Nat.mul_zero]
      apply first_of
      · unfold loopV; rw [app_frac P 0 s 1 (by norm_num)]; simp [δ]; omega
      · intro gr' s' j' hg' _ hlt
        rcases hlt with h | ⟨rfl, h | ⟨rfl, h⟩⟩
        · omega
        · intro ha'; have := other_app P (ne_of_kE_lt h) hg' ρ 0 b 1 0 ha'; simp at this
        · obtain rfl : j' = 0 := by omega
          unfold loopV; rw [app_frac P 0 s' 0 (by norm_num)]; simp [δ])
    (fun j hj => by
      unfold loopV; rw [app_frac P 0 s 1 (by norm_num), tr_src P hw]
      have := hpk (j + 1) (by omega); rw [Nat.mul_succ] at this
      right; left; simp [δ]; omega)
    (fun j hj => by
      have := hpk (j + 1) (by omega)
      unfold loopV frac; simp only [if_true, one_ne_zero, if_false]
      rw [cv_step, tr_step P hw s ρ j this]
      congr 1 <;> funext x <;> simp [δ] <;> split_ifs <;> omega)
    (by
      unfold loopV; rw [app_frac P 0 s 1 (by norm_num), tr_src P hw]
      simp [δ]
      rcases hk3 with h | h
      · subst h; omega
      · subst h; omega)
  simpa [tr_zero] using this

theorem tr_div (hw : WF P) (s : K) (ρ : Reg → ℕ) (j : ℕ) (hj : j ≤ ρ (P.src s) / P.p s) :
    tr P s ρ j (P.src s) / P.p s = ρ (P.src s) / P.p s - j := by
  have hp := hw.p_pos s
  have hle : P.p s * j ≤ ρ (P.src s) :=
    (Nat.mul_le_mul_left _ hj).trans (Nat.mul_div_le _ _)
  rw [tr_src P hw]
  have e : ρ (P.src s) = (ρ (P.src s) - P.p s * j) + P.p s * j := by omega
  have : ρ (P.src s) / P.p s = (ρ (P.src s) - P.p s * j) / P.p s + j := by
    conv_lhs => rw [e]
    rw [Nat.add_mul_div_left _ _ (by omega)]
  omega

theorem lp_of_zero (s : K) (ρ : Reg → ℕ) (h : ρ (P.src s) / P.p s = 0) : lp P s ρ = ρ := by
  unfold lp; rw [h, tr_zero]

theorem pow_arith (a n J : ℕ) (h : n ≤ a * (2 ^ (J + 1) - 1)) (ha : a < n) :
    n - a ≤ 2 * a * (2 ^ J - 1) := by
  have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have e1 : a * (2 ^ (J + 1) - 1) = 2 * (a * 2 ^ J) - a := by
    rw [pow_succ, Nat.mul_sub_one, Nat.mul_comm (2 ^ J) 2, ← Nat.mul_assoc, Nat.mul_comm a 2,
      Nat.mul_assoc]
  have e2 : 2 * a * (2 ^ J - 1) = 2 * (a * 2 ^ J) - 2 * a := by
    rw [Nat.mul_sub_one, Nat.mul_assoc]
  have : a ≤ a * 2 ^ J := Nat.le_mul_of_pos_right _ h1
  omega

/-- The doubling loop: with `a ≥ 1` markers of one kind, the loop of `s` finishes within `J`
exhaustive steps when `⌊src/p⌋ ≤ a (2^J - 1)`. -/
theorem loop_run (hw : WF P) (s : K) : ∀ (J : ℕ) (sw : Bool) (a : ℕ) (ρ : Reg → ℕ), 1 ≤ a →
    ρ (P.src s) / P.p s ≤ a * (2 ^ J - 1) →
    ∃ L a' b', ExRun (game P) (vec (if sw then loopV s ρ 0 a else loopV s ρ a 0)) L
      (vec (loopV s (lp P s ρ) a' b')) ∧ L.length ≤ J := by
  intro J
  induction J with
  | zero =>
    intro sw a ρ ha hn
    simp only [pow_zero, Nat.sub_self, Nat.mul_zero, Nat.le_zero] at hn
    rw [lp_of_zero P s ρ hn]
    cases sw
    · exact ⟨[], a, 0, ExRun.nil _, le_rfl⟩
    · exact ⟨[], 0, a, ExRun.nil _, le_rfl⟩
  | succ J ih =>
    intro sw a ρ ha hn
    have hp := hw.p_pos s
    rcases Nat.eq_zero_or_pos (ρ (P.src s) / P.p s) with h0 | h0
    · rw [lp_of_zero P s ρ h0]
      cases sw
      · exact ⟨[], a, 0, ExRun.nil _, Nat.zero_le _⟩
      · exact ⟨[], 0, a, ExRun.nil _, Nat.zero_le _⟩
    have hsrc : P.p s ≤ ρ (P.src s) := by
      have := Nat.mul_div_le (ρ (P.src s)) (P.p s)
      have := Nat.mul_le_mul_left (P.p s) h0
      omega
    cases sw
    · simp only [Bool.false_eq_true, if_false]
      have st := step_loop0 P hw s ρ a 0 ha hsrc
      rcases le_or_gt (ρ (P.src s) / P.p s) a with hle | hgt
      · rw [min_eq_right hle, show tr P s ρ (ρ (P.src s) / P.p s) = lp P s ρ from rfl] at st
        exact ⟨_, _, _, ExRun.single st, by simp⟩
      · rw [min_eq_left hgt.le] at st
        simp only [Nat.sub_self, Nat.zero_add] at st
        obtain ⟨L, a', b', hL, hlen⟩ := ih true (2 * a) (tr P s ρ a) (by omega)
          (by rw [tr_div P hw s ρ a hgt.le]; exact pow_arith _ _ _ hn hgt)
        rw [lp_tr P hw s ρ a hgt.le] at hL
        exact ⟨_ :: L, a', b', ExRun.cons st (by simpa using hL), by simp; omega⟩
    · simp only [if_true]
      have st := step_loop1 P hw s ρ a ha hsrc
      rcases le_or_gt (ρ (P.src s) / P.p s) a with hle | hgt
      · rw [min_eq_right hle, show tr P s ρ (ρ (P.src s) / P.p s) = lp P s ρ from rfl] at st
        exact ⟨_, _, _, ExRun.single st, by simp⟩
      · rw [min_eq_left hgt.le] at st
        simp only [Nat.sub_self] at st
        obtain ⟨L, a', b', hL, hlen⟩ := ih false (2 * a) (tr P s ρ a) (by omega)
          (by rw [tr_div P hw s ρ a hgt.le]; exact pow_arith _ _ _ hn hgt)
        rw [lp_tr P hw s ρ a hgt.le] at hL
        exact ⟨_ :: L, a', b', ExRun.cons st (by simpa using hL), by simp; omega⟩

/-- An exit `Q_s X^r → P_t A`, once the loop is over. -/
theorem step_exit (hw : WF P) (s : K) (ρ : Reg → ℕ) (a b : ℕ) (hsrc : ρ (P.src s) < P.p s)
    (j : ℕ) (hj : j < P.nE) (happ : (P.ex s j).r ≤ ρ (P.ex s j).X)
    (hprev : ∀ j' < j, ¬ (P.ex s j').r ≤ ρ (P.ex s j').X) :
    ExStep (game P) (vec (loopV s ρ a b)) (idx P 1 s j (by norm_num) (by have := hw.nE_le; omega))
      (vec (exV s (P.ex s j).t (fun Y => ρ Y - eR (P.ex s j).X (P.ex s j).r Y + (P.ex s j).A Y) a b)) := by
  have := exStep_frac P (gr := 1) (s := s) (j := j) (by norm_num) (by have := hw.nE_le; omega)
    (fun t => if t = 0 then loopV s ρ a b else
      exV s (P.ex s j).t (fun Y => ρ Y - eR (P.ex s j).X (P.ex s j).r Y + (P.ex s j).A Y) a b)
    1 one_pos
    (by
      simp only [if_true]
      apply first_of
      · unfold loopV; rw [app_frac P 1 s j (by norm_num)]; simp [δ]; omega
      · intro gr' s' j' hg' hj' hlt
        rcases hlt with h | ⟨rfl, h | ⟨rfl, h⟩⟩
        · unfold loopV; rw [app_frac P gr' s' j' hg']
          by_cases hs : s' = s
          · subst hs; simp [δ]; omega
          · simp [δ, hs]
        · intro ha'; have := other_app P (ne_of_kE_lt h) hg' ρ a b 1 0 ha'; simp at this
        · unfold loopV; rw [app_frac P 1 s' j' (by norm_num)]; simp [δ]
          intro _; have := hprev j' h; omega)
    (fun t ht => by
      obtain rfl : t = 0 := by omega
      simp only [if_true]; unfold loopV; rw [app_frac P 1 s j (by norm_num)]; simp [δ]; omega)
    (fun t ht => by
      obtain rfl : t = 0 := by omega
      simp only [if_true, Nat.zero_add, one_ne_zero, if_false]
      unfold loopV exV frac
      simp only [one_ne_zero, if_false, if_true, hj]
      rw [cv_step]
      congr 1 <;> funext x <;> simp [δ, δo] <;> split_ifs <;> simp)
    (by
      simp only [one_ne_zero, if_false]; unfold exV
      rw [show (0 : K → ℕ) = δ s 0 from (δ_zero s).symm, app_frac P 1 s j (by norm_num)]
      simp [δ])
  simpa using this

/-- Deleting the left-over markers: at most two steps. -/
theorem dels (hw : WF P) (s : K) (t : Option K) (ρ : Reg → ℕ) (hsrc : ρ (P.src s) < P.p s)
    (a b : ℕ) : ∃ L, ExRun (game P) (vec (exV s t ρ a b)) L (vec (endV t ρ)) ∧ L.length ≤ 2 := by
  have hW := hw.two
  -- deleting `M'_s`
  have delB : ∀ b, ∃ L, ExRun (game P) (vec (exV s t ρ 0 b)) L (vec (endV t ρ)) ∧ L.length ≤ 1 := by
    intro b
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · refine ⟨[], ?_, Nat.zero_le _⟩
      have : exV s t ρ 0 0 = endV t ρ := by unfold exV endV; rw [δ_zero]
      rw [this]; exact ExRun.nil _
    have := exStep_frac P (gr := 2) (s := s) (j := 1) (by norm_num) (by omega)
      (fun j => exV s t ρ 0 (b - j)) b hb
      (by
        simp only [Nat.sub_zero]
        apply first_of
        · unfold exV; rw [app_frac P 2 s 1 (by norm_num)]; simp [δ]; omega
        · intro gr' s' j' hg' hj' hlt
          unfold exV
          rw [show (0 : K → ℕ) = δ s 0 from (δ_zero s).symm, app_frac P gr' s' j' hg']
          by_cases hs : s' = s
          · subst hs; simp [δ]; omega
          · simp [δ, hs]; rcases hlt with h | ⟨rfl, h | ⟨rfl, h⟩⟩ <;> omega)
      (fun j hj => by
        unfold exV; rw [show (0 : K → ℕ) = δ s 0 from (δ_zero s).symm, app_frac P 2 s 1 (by norm_num)]
        simp [δ]; omega)
      (fun j hj => by
        unfold exV frac
        simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, one_ne_zero, if_false,
          if_true]
        rw [cv_step]
        congr 1 <;> funext x <;> simp [δ] <;> split_ifs <;> omega)
      (by
        unfold exV; rw [show (0 : K → ℕ) = δ s 0 from (δ_zero s).symm, app_frac P 2 s 1 (by norm_num)]
        simp [δ])
    simp only [Nat.sub_zero, Nat.sub_self] at this
    have e : exV s t ρ 0 0 = endV t ρ := by unfold exV endV; rw [δ_zero]
    rw [e] at this
    exact ⟨_, ExRun.single this, le_rfl⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain ⟨L, hL, hl⟩ := delB b; exact ⟨L, hL, by omega⟩
  have := exStep_frac P (gr := 2) (s := s) (j := 0) (by norm_num) (by omega)
    (fun j => exV s t ρ (a - j) b) a ha
    (by
      simp only [Nat.sub_zero]
      apply first_of
      · unfold exV; rw [app_frac P 2 s 0 (by norm_num)]; simp [δ]; omega
      · intro gr' s' j' hg' hj' hlt
        unfold exV
        rw [show (0 : K → ℕ) = δ s 0 from (δ_zero s).symm, app_frac P gr' s' j' hg']
        by_cases hs : s' = s
        · subst hs; simp [δ]; omega
        · simp [δ, hs]; rcases hlt with h | ⟨rfl, h | ⟨rfl, h⟩⟩ <;> omega)
    (fun j hj => by
      unfold exV; rw [show (0 : K → ℕ) = δ s 0 from (δ_zero s).symm, app_frac P 2 s 0 (by norm_num)]
      simp [δ]; omega)
    (fun j hj => by
      unfold exV frac
      simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, if_false, if_true]
      rw [cv_step]
      congr 1 <;> funext x <;> simp [δ] <;> split_ifs <;> omega)
    (by
      unfold exV; rw [show (0 : K → ℕ) = δ s 0 from (δ_zero s).symm, app_frac P 2 s 0 (by norm_num)]
      simp [δ])
  simp only [Nat.sub_zero, Nat.sub_self] at this
  obtain ⟨L, hL, hl⟩ := delB b
  exact ⟨_ :: L, ExRun.cons this hL, by simp; omega⟩

/-- One visit of a state: its loop, then its first exit that applies. -/
def Visit (s : K) (ρ ρ' : Reg → ℕ) (t : Option K) : Prop :=
  ∃ j < P.nE, (P.ex s j).r ≤ lp P s ρ (P.ex s j).X ∧
    (∀ j' < j, ¬ (P.ex s j').r ≤ lp P s ρ (P.ex s j').X) ∧
    ρ' = (fun Y => lp P s ρ Y - eR (P.ex s j).X (P.ex s j).r Y + (P.ex s j).A Y) ∧
    t = (P.ex s j).t

theorem endV_some (s : K) (ρ : Reg → ℕ) : endV (some s) ρ = pendV s ρ := by
  unfold endV pendV; rw [δo_some]

/-- **A visit costs at most `log₂ V + 5` exhaustive steps** when the loop makes at most `V`
transfers. -/
theorem visit_run (hw : WF P) {s : K} {ρ ρ' : Reg → ℕ} {t : Option K} (h : Visit P s ρ ρ' t)
    {V : ℕ} (hV : ρ (P.src s) / P.p s ≤ V) :
    ∃ L, ExRun (game P) (vec (endV (some s) ρ)) L (vec (endV t ρ')) ∧
      L.length ≤ Nat.log 2 V + 5 := by
  obtain ⟨j, hj, happ, hprev, rfl, rfl⟩ := h
  have hp := hw.p_pos s
  have s1 := step_pend P s ρ (by have := hw.two; omega)
  obtain ⟨L2, a', b', h2, hl2⟩ := loop_run P hw s (Nat.log 2 V + 1) false 1 ρ le_rfl (by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) V
    omega)
  simp only [Bool.false_eq_true, if_false] at h2
  have hsrc : lp P s ρ (P.src s) < P.p s := by rw [lp_src P hw]; exact Nat.mod_lt _ (by omega)
  have s3 := step_exit P hw s (lp P s ρ) a' b' hsrc j hj happ hprev
  have hsrc' : (fun Y => lp P s ρ Y - eR (P.ex s j).X (P.ex s j).r Y + (P.ex s j).A Y) (P.src s)
      < P.p s := by
    simp only [hw.A_src s j hj]; omega
  obtain ⟨L4, h4, hl4⟩ := dels P hw s (P.ex s j).t
    (fun Y => lp P s ρ Y - eR (P.ex s j).X (P.ex s j).r Y + (P.ex s j).A Y) hsrc' a' b'
  rw [endV_some]
  refine ⟨_ :: (L2 ++ (_ :: L4)), ExRun.cons s1 (ExRun.append h2 (ExRun.cons s3 h4)), ?_⟩
  simp; omega

theorem halted (ρ : Reg → ℕ) : firstApp (game P) (vec (endV none ρ)) = none := by
  apply no_first
  intro gr s j hg _
  unfold endV; rw [δo_none, app_frac P gr s j hg]; simp

/-- A chain of `N` visits, each loop making at most `V` transfers. -/
inductive Chain (V : ℕ) : Option K → (Reg → ℕ) → ℕ → Option K → (Reg → ℕ) → Prop
  | nil (t : Option K) (ρ : Reg → ℕ) : Chain V t ρ 0 t ρ
  | cons {s : K} {ρ ρ1 ρ' : Reg → ℕ} {t1 t : Option K} {N : ℕ} :
      Visit P s ρ ρ1 t1 → ρ (P.src s) / P.p s ≤ V → Chain V t1 ρ1 N t ρ' →
      Chain V (some s) ρ (N + 1) t ρ'

theorem Chain.append {V : ℕ} {t0 t1 t2 : Option K} {ρ0 ρ1 ρ2 : Reg → ℕ} {N1 N2 : ℕ}
    (h1 : Chain P V t0 ρ0 N1 t1 ρ1) (h2 : Chain P V t1 ρ1 N2 t2 ρ2) :
    Chain P V t0 ρ0 (N1 + N2) t2 ρ2 := by
  induction h1 with
  | nil => simpa using h2
  | cons hv hb _ ih => rw [Nat.add_right_comm]; exact Chain.cons hv hb (ih h2)

theorem Chain.run (hw : WF P) {V : ℕ} {t t' : Option K} {ρ ρ' : Reg → ℕ} {N : ℕ}
    (h : Chain P V t ρ N t' ρ') :
    ∃ L, ExRun (game P) (vec (endV t ρ)) L (vec (endV t' ρ')) ∧
      L.length ≤ N * (Nat.log 2 V + 5) := by
  induction h with
  | nil => exact ⟨[], ExRun.nil _, by simp⟩
  | cons hv hb _ ih =>
    obtain ⟨L1, h1, hl1⟩ := visit_run P hw hv hb
    obtain ⟨L2, h2, hl2⟩ := ih
    exact ⟨L1 ++ L2, ExRun.append h1 h2, by simp; rw [Nat.succ_mul]; omega⟩

/-! ### Visits and operations at the level of registers -/

theorem lp_eq (s : K) (ρ : Reg → ℕ) :
    lp P s ρ = mv ρ (P.src s) (P.dst s) (ρ (P.src s) - P.p s * (ρ (P.src s) / P.p s))
      (ρ (P.dst s) + P.q s * (ρ (P.src s) / P.p s)) := rfl

/-- A visit whose first exit always applies. -/
theorem visit0 (s : K) (h0 : 0 < P.nE) (hr : (P.ex s 0).r = 0) (ρ : Reg → ℕ) :
    Visit P s ρ (fun Y => lp P s ρ Y + (P.ex s 0).A Y) (P.ex s 0).t := by
  refine ⟨0, h0, by rw [hr]; exact Nat.zero_le _, fun j' hj' => absurd hj' (Nat.not_lt_zero _),
    ?_, rfl⟩
  funext Y; simp [hr, eR_zero]

/-- `X ← base·X + c` in two visits. -/
theorem chain_mul (V : ℕ) (s s' : K) (t : Option K) (X : Reg) (base c : ℕ) (hX : X ≠ .Z)
    (h0 : 0 < P.nE)
    (h1 : P.src s = X) (h2 : P.dst s = .Z) (h3 : P.p s = 1) (h4 : P.q s = base)
    (h5 : (P.ex s 0).r = 0) (h6 : (P.ex s 0).t = some s') (h7 : (P.ex s 0).A = eR .Z c)
    (g1 : P.src s' = .Z) (g2 : P.dst s' = X) (g3 : P.p s' = 1) (g4 : P.q s' = 1)
    (g5 : (P.ex s' 0).r = 0) (g6 : (P.ex s' 0).t = t) (g7 : (P.ex s' 0).A = 0)
    (ρ : Reg → ℕ) (hZ : ρ .Z = 0) (hV1 : ρ X ≤ V) (hV2 : base * ρ X + c ≤ V) :
    Chain P V (some s) ρ 2 t (Function.update ρ X (base * ρ X + c)) := by
  have v1 := visit0 P s h0 h5 ρ
  rw [h6, h7] at v1
  set ρ1 := fun Y => lp P s ρ Y + eR .Z c Y with hρ1
  have v2 := visit0 P s' h0 g5 ρ1
  rw [g6, g7] at v2
  have e : (fun Y => lp P s' ρ1 Y + (0 : Reg → ℕ) Y) = Function.update ρ X (base * ρ X + c) := by
    funext Y
    simp only [hρ1, lp_eq, h1, h2, h3, h4, g1, g2, g3, g4, Nat.div_one, Nat.one_mul, Pi.zero_apply,
      Nat.add_zero]
    by_cases hY : Y = X
    · subst hY; simp [mv, Function.update_apply, eR, hX, hZ]
    · by_cases hZ' : Y = .Z
      · subst hZ'; simp [mv, Function.update_apply, eR, Ne.symm hX, hZ]
      · simp [mv, Function.update_apply, eR, hY, hZ']
  rw [e] at v2
  refine Chain.cons v1 (by rw [h1, h3, Nat.div_one]; exact hV1) (Chain.cons v2 ?_ (Chain.nil _ _))
  simp only [hρ1, lp_eq, h1, h2, h3, h4, g1, g3, Nat.div_one, Nat.one_mul]
  simp [mv, Function.update_apply, eR, Ne.symm hX, hZ]; omega

/-- `X ← ⌊X / base⌋`, branching on the remainder, in two visits. -/
theorem chain_div (V : ℕ) (S : K) (T : ℕ → K) (nx : K) (X : Reg) (base : ℕ) (hX : X ≠ .Z)
    (hb : 0 < base) (hnE : base ≤ P.nE)
    (h1 : P.src S = X) (h2 : P.dst S = .Z) (h3 : P.p S = base) (h4 : P.q S = 1)
    (h5 : ∀ j < base, (P.ex S j).X = X ∧ (P.ex S j).r = base - 1 - j ∧
      (P.ex S j).t = some (T (base - 1 - j)) ∧ (P.ex S j).A = 0)
    (ρ : Reg → ℕ) (hZ : ρ .Z = 0)
    (g1 : P.src (T (ρ X % base)) = .Z) (g2 : P.dst (T (ρ X % base)) = X)
    (g3 : P.p (T (ρ X % base)) = 1) (g4 : P.q (T (ρ X % base)) = 1)
    (g5 : (P.ex (T (ρ X % base)) 0).r = 0) (g6 : (P.ex (T (ρ X % base)) 0).t = some nx)
    (g7 : (P.ex (T (ρ X % base)) 0).A = 0) (h0 : 0 < P.nE)
    (hV : ρ X / base ≤ V) :
    Chain P V (some S) ρ 2 (some nx) (Function.update ρ X (ρ X / base)) := by
  set r := ρ X % base with hr
  have hrb : r < base := Nat.mod_lt _ hb
  have hlpX : lp P S ρ X = r := by
    rw [lp_eq, h1, h3, mv_X (by rw [h2]; exact hX)]
    have := Nat.div_add_mod (ρ X) base; omega
  have hlpZ : lp P S ρ .Z = ρ X / base := by
    rw [lp_eq, h1, h2, h3, h4, mv_Y, hZ]; simp
  have v1 : Visit P S ρ (Function.update (Function.update ρ X 0) .Z (ρ X / base)) (some (T r)) := by
    obtain ⟨e1, e2, e3, e4⟩ := h5 (base - 1 - r) (by omega)
    refine ⟨base - 1 - r, by omega, ?_, ?_, ?_, ?_⟩
    · rw [e1, e2, hlpX]; omega
    · intro j' hj'
      obtain ⟨f1, f2, -, -⟩ := h5 j' (by omega)
      rw [f1, f2, hlpX]; omega
    · funext Y
      rw [e1, e2, e4, show base - 1 - (base - 1 - r) = r by omega]
      by_cases hY : Y = X
      · subst hY; simp [Function.update_apply, eR, hX, hlpX]
      · by_cases hZ' : Y = .Z
        · subst hZ'; simp [Function.update_apply, eR, Ne.symm hX, hlpZ]
        · rw [lp_eq, h1, h2]; simp [mv, Function.update_apply, eR, hY, hZ']
    · rw [e3, show base - 1 - (base - 1 - r) = r by omega]
  set ρ1 := Function.update (Function.update ρ X 0) .Z (ρ X / base) with hρ1
  have v2 := visit0 P (T r) h0 g5 ρ1
  rw [g6, g7] at v2
  have e : (fun Y => lp P (T r) ρ1 Y + (0 : Reg → ℕ) Y) = Function.update ρ X (ρ X / base) := by
    funext Y
    simp only [lp_eq, g1, g2, g3, g4, Nat.div_one, Nat.one_mul, Pi.zero_apply, Nat.add_zero]
    by_cases hY : Y = X
    · subst hY; simp [hρ1, mv, Function.update_apply, hX]
    · by_cases hZ' : Y = .Z
      · subst hZ'; simp [hρ1, mv, Function.update_apply, Ne.symm hX, hZ]
      · simp [hρ1, mv, Function.update_apply, hY, hZ']
  rw [e] at v2
  refine Chain.cons v1 (by rw [h1, h3]; exact hV) (Chain.cons v2 ?_ (Chain.nil _ _))
  rw [g1, g3, Nat.div_one, hρ1]; simp [Function.update_apply, Ne.symm hX]; exact hV

end

end FractranRunsGap.LT
