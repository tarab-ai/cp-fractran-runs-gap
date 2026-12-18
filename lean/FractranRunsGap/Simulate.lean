import FractranRunsGap.Count

/-!
# The real game follows the symbolic machine for large `z`
-/

namespace FractranRunsGap

open Classical Finset

variable {d m : ℕ} {G : Game d m} {Θ : ℕ}

/-- The state that a template stands for at parameter `z`. -/
def evalN (S : Tmpl d) (z : ℕ) : Fin d → ℕ := fun p => ((S.α p : ℤ) * z + S.β p).toNat

/-- Size of the offsets. -/
def bsum (S : Tmpl d) : ℕ := ∑ p, (S.β p).natAbs

/-- How large `z` must be for one symbolic step to be exact. -/
def bigZ (Θ : ℕ) (S : Tmpl d) : ℕ := 2 * bsum S + Θ + 1

/-- Number of real steps made by one symbolic step. -/
noncomputable def len (G : Game d m) (Θ : ℕ) (S : Tmpl d) (z : ℕ) : ℕ :=
  match kind G Θ S with
  | .single _ => 1
  | .long i => ((sl G S i : ℤ) * z + cst G S i).toNat
  | _ => 0

theorem abs_beta_le (S : Tmpl d) (p : Fin d) : |S.β p| ≤ (bsum S : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Finset.single_le_sum (f := fun q => (S.β q).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ p)

theorem exec_add (G : Game d m) (v : Fin d → ℕ) (n : ℕ) :
    ∀ k, exec G v (n + k) = exec G (exec G v n) k
  | 0 => rfl
  | k + 1 => by rw [← Nat.add_assoc, exec_succ, exec_succ, exec_add G v n k]

theorem eval_cast {S : Tmpl d} (hv : Valid S) {z : ℕ} (hz : bigZ Θ S ≤ z) (p : Fin d) :
    (evalN S z p : ℤ) = S.α p * z + S.β p ∧ (S.α p ≠ 0 → (Θ : ℤ) ≤ S.α p * z + S.β p) := by
  have hb := abs_beta_le S p
  have hz' : (2 * bsum S + Θ + 1 : ℤ) ≤ z := by unfold bigZ at hz; exact_mod_cast hz
  have hlow := (abs_le.mp hb).1
  have hbs : (0 : ℤ) ≤ bsum S := by positivity
  have key : S.α p ≠ 0 → (Θ : ℤ) ≤ S.α p * z + S.β p := by
    intro h
    have h1 : (1 : ℤ) ≤ S.α p := by exact_mod_cast Nat.pos_of_ne_zero h
    have hz0 : (0 : ℤ) ≤ z := by positivity
    nlinarith
  refine ⟨?_, key⟩
  unfold evalN
  apply Int.toNat_of_nonneg
  by_cases h : S.α p = 0
  · simp [h, hv p h]
  · have := key h; have : (0 : ℤ) ≤ Θ := by positivity
    linarith

theorem real_to_sym {S : Tmpl d} (hv : Valid S) {z : ℕ} {j : Fin m}
    (h : G.Applies j (evalN S z)) : SymApplies G S j := by
  intro p hp
  have := h p
  unfold evalN at this
  simp only [hp, Nat.cast_zero, zero_mul, zero_add] at this
  have h2 : ((S.β p).toNat : ℤ) = S.β p := Int.toNat_of_nonneg (hv p hp)
  rw [← h2]; exact_mod_cast this

theorem sym_to_real (hΘ : ∀ j p, G.b j p ≤ Θ) {S : Tmpl d} (hv : Valid S) {z : ℕ}
    (hz : bigZ Θ S ≤ z) {j : Fin m} (h : SymApplies G S j) : G.Applies j (evalN S z) := by
  intro p
  have ⟨hc, hl⟩ := eval_cast hv hz p
  suffices (G.b j p : ℤ) ≤ evalN S z p by exact_mod_cast this
  rw [hc]
  by_cases hp : S.α p = 0
  · have := h p hp; simp [hp]; exact this
  · have := hl hp; have : (G.b j p : ℤ) ≤ Θ := by exact_mod_cast hΘ j p
    linarith

theorem firstApp_none_of_sym {S : Tmpl d} (hv : Valid S) {z : ℕ} (h : firstSym G S = none) :
    firstApp G (evalN S z) = none := by
  rw [firstApp_eq_none]
  intro i hi
  exact (firstSym_eq_none G).1 h i (real_to_sym hv hi)

theorem firstApp_eval (hΘ : ∀ j p, G.b j p ≤ Θ) {S : Tmpl d} (hv : Valid S) {z : ℕ}
    (hz : bigZ Θ S ≤ z) {i : Fin m} (h : firstSym G S = some i) :
    firstApp G (evalN S z) = some i := by
  rw [firstApp_eq_some]
  obtain ⟨h1, h2⟩ := (firstSym_eq_some G).1 h
  exact ⟨sym_to_real hΘ hv hz h1, fun j hj hr => h2 j hj (real_to_sym hv hr)⟩

/-- Along the line of a fraction whose denominator lives on large primes, an earlier
fraction that ever applies to the constant coordinates does so after `Θ` steps. -/
theorem upward (hΘ : ∀ j p, G.b j p ≤ Θ) {S : Tmpl d} (hv : Valid S) {i j : Fin m}
    (hw : RedWhole G S.α i) (t : ℕ) (p : Fin d) (hp : S.α p = 0)
    (h : (G.b j p : ℤ) ≤ S.β p + t * G.δ i p) : (G.b j p : ℤ) ≤ S.β p + Θ * G.δ i p := by
  have hb := hw p hp
  simp only [Game.δ, hb, Nat.cast_zero, sub_zero] at h ⊢
  by_cases ha : G.a i p = 0
  · simp only [ha, Nat.cast_zero, mul_zero] at h ⊢; exact h
  · have h1 : (1 : ℤ) ≤ G.a i p := by exact_mod_cast Nat.pos_of_ne_zero ha
    have h2 := hv p hp
    have h3 : (G.b j p : ℤ) ≤ Θ := by exact_mod_cast hΘ j p
    have h4 : (0 : ℤ) ≤ Θ := by positivity
    nlinarith

/-- A run of `i` along its line, for `k` steps. -/
theorem run_lemma (hlow : G.LowestTerms) (hΘ : ∀ j p, G.b j p ≤ Θ) {S : Tmpl d} (hv : Valid S)
    {z : ℕ} (hz : bigZ Θ S ≤ z) {i : Fin m} (hf : firstSym G S = some i)
    (hw : RedWhole G S.α i) (hc : ¬ CutIn G Θ S i) (k : ℕ)
    (hk : ∀ q, G.b i q ≠ 0 → (k : ℤ) * G.b i q ≤ S.α q * z + S.β q) :
    ∀ t ≤ k, (∀ p, (exec G (evalN S z) t p : ℤ) = S.α p * z + S.β p + t * G.δ i p) ∧
      (t < k → firstApp G (exec G (evalN S z) t) = some i) := by
  have hsi := ((firstSym_eq_some G).1 hf)
  -- the choice at a state on the line
  have hchoice : ∀ t < k, (∀ p, (exec G (evalN S z) t p : ℤ) = S.α p * z + S.β p + t * G.δ i p) →
      firstApp G (exec G (evalN S z) t) = some i := by
    intro t ht hform
    rw [firstApp_eq_some]
    constructor
    · intro p
      suffices (G.b i p : ℤ) ≤ exec G (evalN S z) t p by exact_mod_cast this
      rw [hform p]
      by_cases hb : G.b i p = 0
      · rw [hb]
        have := (eval_cast hv hz p).1
        have h0 : (0 : ℤ) ≤ evalN S z p := by positivity
        simp only [Game.δ, hb, Nat.cast_zero, sub_zero]
        have : (0 : ℤ) ≤ (t : ℤ) * G.a i p := by positivity
        linarith
      · have ha := (hlow i p).resolve_left hb
        have := hk p hb
        simp only [Game.δ, ha, Nat.cast_zero, zero_sub]
        have htk : ((t : ℤ) + 1) ≤ k := by exact_mod_cast ht
        have hb0 : (0 : ℤ) ≤ G.b i p := by positivity
        nlinarith
    · intro j hj hr
      apply hc
      refine ⟨j, hj, fun p hp => ?_⟩
      apply upward hΘ hv hw t p hp
      have := hr p
      have hf2 := hform p
      simp only [hp, Nat.cast_zero, zero_mul, zero_add] at hf2
      rw [← hf2]; exact_mod_cast this
  intro t
  induction t with
  | zero =>
    intro hk0
    have hform : ∀ p, (exec G (evalN S z) 0 p : ℤ) = S.α p * z + S.β p + (0 : ℕ) * G.δ i p := by
      intro p; simp only [Nat.cast_zero, zero_mul, add_zero]; exact (eval_cast hv hz p).1
    exact ⟨hform, fun h => hchoice 0 h hform⟩
  | succ t ih =>
    intro ht
    obtain ⟨hform, hch⟩ := ih (by omega)
    have hc1 := hch (by omega)
    have hform' : ∀ p, (exec G (evalN S z) (t + 1) p : ℤ) =
        S.α p * z + S.β p + ((t + 1 : ℕ) : ℤ) * G.δ i p := by
      intro p
      rw [exec_succ, step_of_some G hc1]
      have happ := ((firstApp_eq_some G).1 hc1).1 p
      simp only
      push_cast [happ]
      rw [hform p]; unfold Game.δ; ring
    exact ⟨hform', fun h => hchoice (t + 1) h hform'⟩


variable (hlow : G.LowestTerms) (hΘ : ∀ j p, G.b j p ≤ Θ)
include hlow hΘ

theorem long_bound {S : Tmpl d} (hv : Valid S) {z : ℕ} (hz : bigZ Θ S ≤ z) {i : Fin m}
    (hk : kind G Θ S = .long i) :
    0 ≤ (sl G S i : ℤ) * z + cst G S i ∧ ∀ q, G.b i q ≠ 0 →
      ((sl G S i : ℤ) * z + cst G S i) * G.b i q ≤ S.α q * z + S.β q := by
  obtain ⟨-, hw, -, hb, hg⟩ := kind_long hk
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
  constructor
  · have : (0 : ℤ) ≤ z := by positivity
    nlinarith
  · intro q hq
    have hb0 : (0 : ℤ) < G.b i q := by exact_mod_cast Nat.pos_of_ne_zero hq
    set A := S.α q / G.b i q with hA
    have hαq : (S.α q : ℤ) = A * G.b i q := by
      have := Nat.div_mul_cancel (hg q hq); rw [← hA] at this; exact_mod_cast this.symm
    set Bq := S.β q / (G.b i q : ℤ) with hBq
    have hBm := Int.ediv_mul_le (S.β q) hb0.ne'
    rw [← hBq] at hBm
    have hBabs : |Bq| ≤ bsum S := by
      refine le_trans ?_ (abs_beta_le S q)
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast Int.natAbs_ediv_le_natAbs _ _
    have hBa := abs_le.mp hBabs
    have hle : (sl G S i : ℤ) * z + cst G S i ≤ A * z + Bq := by
      have h := lmin_le (S := S) hq
      rw [Prod.Lex.le_iff] at h
      simp only [key, ofLex_toLex] at h
      rcases h with h | h
      · have : (sl G S i : ℤ) + 1 ≤ A := by
          have : (ofLex (lmin G S i)).1 + 1 ≤ A := h
          exact_mod_cast this
        have : (0 : ℤ) ≤ z := by positivity
        nlinarith
      · have e1 : (sl G S i : ℤ) = A := by exact_mod_cast h.1
        have e2 : cst G S i ≤ Bq := h.2
        rw [e1]; linarith
    calc ((sl G S i : ℤ) * z + cst G S i) * G.b i q ≤ (A * z + Bq) * G.b i q :=
          mul_le_mul_of_nonneg_right hle hb0.le
      _ = A * G.b i q * z + Bq * G.b i q := by ring
      _ ≤ S.α q * z + S.β q := by rw [hαq]; linarith

theorem sim_step {S : Tmpl d} (hv : Valid S) {z : ℕ} (hz : bigZ Θ S ≤ z) {i : Fin m}
    (hk : kind G Θ S = .single i ∨ kind G Θ S = .long i) :
    (∀ t < len G Θ S z, firstApp G (exec G (evalN S z) t) = some i) ∧
      exec G (evalN S z) (len G Θ S z) = evalN (next G Θ S) z := by
  rcases hk with hk | hk
  · have hf := (kind_single hk).1
    have hc := firstApp_eval hΘ hv hz hf
    have hlen : len G Θ S z = 1 := by unfold len; rw [hk]
    rw [hlen]
    refine ⟨fun t ht => by
      have : t = 0 := by omega
      subst this; exact hc, ?_⟩
    show step G (evalN S z) = _
    rw [step_of_some G hc, next_single hk]
    funext p
    have happ : G.b i p ≤ evalN S z p := ((firstApp_eq_some G).1 hc).1 p
    have e1 := (eval_cast hv hz p).1
    show evalN S z p - G.b i p + G.a i p = ((S.α p : ℤ) * z + (S.β p + G.δ i p)).toNat
    apply Int.ofNat_inj.mp
    have hnn : (0:ℤ) ≤ (S.α p : ℤ) * z + (S.β p + G.δ i p) := by
      unfold Game.δ
      have : (G.b i p : ℤ) ≤ evalN S z p := by exact_mod_cast happ
      have : (0 : ℤ) ≤ G.a i p := by positivity
      linarith
    rw [Int.toNat_of_nonneg hnn]
    push_cast [happ]
    rw [e1]; unfold Game.δ; ring
  · obtain ⟨hf, hw, hc, -, hg⟩ := kind_long hk
    obtain ⟨hk0, hkb⟩ := long_bound hlow hΘ hv hz hk
    set k := ((sl G S i : ℤ) * z + cst G S i).toNat with hkdef
    have hkk : (k : ℤ) = (sl G S i : ℤ) * z + cst G S i := Int.toNat_of_nonneg hk0
    have hrun := run_lemma hlow hΘ hv hz hf hw hc k (fun q hq => by rw [hkk]; exact hkb q hq)
    have hlen : len G Θ S z = k := by unfold len; rw [hk]
    rw [hlen]
    refine ⟨fun t ht => (hrun t ht.le).2 ht, ?_⟩
    rw [next_long hk]
    funext p
    have hform := (hrun k le_rfl).1 p
    show exec G (evalN S z) k p = (((S.α p + sl G S i * G.a i p - sl G S i * G.b i p : ℕ) : ℤ) * z
      + (S.β p + cst G S i * G.δ i p)).toNat
    apply Int.ofNat_inj.mp
    have hnn : (0 : ℤ) ≤ ((S.α p + sl G S i * G.a i p - sl G S i * G.b i p : ℕ) : ℤ) * z
        + (S.β p + cst G S i * G.δ i p) := by
      rw [alpha_cast hg p]
      have : (0 : ℤ) ≤ exec G (evalN S z) k p := by positivity
      rw [hform, hkk] at this
      linarith
    rw [Int.toNat_of_nonneg hnn, hform, alpha_cast hg p, hkk]; ring

/-- The step kinds after which the machine is still running. -/
def Active (k : Kind m) : Prop := ∃ i, k = .single i ∨ k = .long i

omit hlow hΘ in
/-- Real time at which symbolic step `T` begins. -/
noncomputable def rt (G : Game d m) (Θ : ℕ) (S0 : Tmpl d) (z T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, len G Θ (traj G Θ S0 t) z

omit hlow hΘ in
theorem rt_succ (S0 : Tmpl d) (z T : ℕ) :
    rt G Θ S0 z (T + 1) = rt G Θ S0 z T + len G Θ (traj G Θ S0 T) z := by
  unfold rt; rw [Finset.sum_range_succ]

omit hlow hΘ in
theorem rt_mono (S0 : Tmpl d) (z : ℕ) {T T' : ℕ} (h : T ≤ T') :
    rt G Θ S0 z T ≤ rt G Θ S0 z T' := by
  unfold rt
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

/-- The good hypothesis for the first `T` symbolic steps. -/
def Follows (G : Game d m) (Θ : ℕ) (S0 : Tmpl d) (z T : ℕ) : Prop :=
  ∀ t < T, bigZ Θ (traj G Θ S0 t) ≤ z ∧ Active (kind G Θ (traj G Θ S0 t))

theorem sim_many {S0 : Tmpl d} (hv0 : Valid S0) {z : ℕ} :
    ∀ T, Follows G Θ S0 z T → exec G (evalN S0 z) (rt G Θ S0 z T) = evalN (traj G Θ S0 T) z
  | 0, _ => rfl
  | T + 1, h => by
    have ih := sim_many hv0 T (fun t ht => h t (by omega))
    obtain ⟨hz, i, hk⟩ := h T (by omega)
    rw [rt_succ, exec_add, ih]
    exact (sim_step hlow hΘ (valid_traj hlow hv0 T) hz hk).2

theorem block_choice {S0 : Tmpl d} (hv0 : Valid S0) {z T : ℕ} (hF : Follows G Θ S0 z T)
    {t : ℕ} (ht : t < T) : ∃ i, ∀ n, rt G Θ S0 z t ≤ n → n < rt G Θ S0 z (t + 1) →
      firstApp G (exec G (evalN S0 z) n) = some i := by
  obtain ⟨hz, i, hk⟩ := hF t ht
  refine ⟨i, fun n h1 h2 => ?_⟩
  have hs := sim_many hlow hΘ hv0 t (fun t' ht' => hF t' (by omega))
  have := (sim_step hlow hΘ (valid_traj hlow hv0 t) hz hk).1 (n - rt G Θ S0 z t)
    (by rw [rt_succ] at h2; omega)
  rw [← hs, ← exec_add, Nat.add_sub_cancel' h1] at this
  exact this

omit hlow hΘ in
theorem locate (S0 : Tmpl d) (z T n : ℕ) (hn : n < rt G Θ S0 z T) :
    ∃ t < T, rt G Θ S0 z t ≤ n ∧ n < rt G Θ S0 z (t + 1) := by
  have hex : ∃ t, n < rt G Θ S0 z (t + 1) := ⟨T, lt_of_lt_of_le hn (rt_mono S0 z (by omega))⟩
  have hT : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · subst h; simp [rt] at hn
    · exact h
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · have := Nat.find_min' hex (m := T - 1) (by rw [Nat.sub_add_cancel hT]; exact hn)
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]; simp [rt]
    · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [Nat.sub_add_cancel h] at this
      omega

theorem no_halt_before {S0 : Tmpl d} (hv0 : Valid S0) {z T : ℕ} (hF : Follows G Θ S0 z T)
    {n : ℕ} (hn : n < rt G Θ S0 z T) : firstApp G (exec G (evalN S0 z) n) ≠ none := by
  obtain ⟨t, ht, h1, h2⟩ := locate S0 z T n hn
  obtain ⟨i, hi⟩ := block_choice hlow hΘ hv0 hF ht
  rw [hi n h1 h2]; simp

theorem runs_le {S0 : Tmpl d} (hv0 : Valid S0) {z T : ℕ} (hF : Follows G Θ S0 z T) :
    runsUpTo G (evalN S0 z) (rt G Θ S0 z T) ≤ T := by
  unfold runsUpTo
  calc ((Finset.range (rt G Θ S0 z T)).filter (RunStart G (evalN S0 z))).card
      ≤ ((Finset.range T).image (fun t => rt G Θ S0 z t)).card := by
        apply Finset.card_le_card
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_range] at hn
        obtain ⟨t, ht, h1, h2⟩ := locate S0 z T n hn.1
        obtain ⟨i, hi⟩ := block_choice hlow hΘ hv0 hF ht
        simp only [Finset.mem_image, Finset.mem_range]
        refine ⟨t, ht, ?_⟩
        by_contra hne
        have hlt : rt G Θ S0 z t < n := lt_of_le_of_ne h1 hne
        have hrs := hn.2
        unfold RunStart choice at hrs
        rw [hi n h1 h2, hi (n - 1) (by omega) (by omega)] at hrs
        rcases hrs.2 with h | h
        · omega
        · exact h rfl
    _ ≤ (Finset.range T).card := Finset.card_image_le
    _ = T := Finset.card_range T

omit hlow hΘ in
theorem halted_stays (v : Fin d → ℕ) (n : ℕ) (h : firstApp G (exec G v n) = none) :
    ∀ k, exec G v (n + k) = exec G v n
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, exec_succ, halted_stays v n h k]
    unfold step; rw [h]

omit hlow hΘ in
theorem halted_after (v : Fin d → ℕ) {n n' : ℕ} (h : firstApp G (exec G v n) = none)
    (hle : n ≤ n') : firstApp G (exec G v n') = none := by
  rw [show n' = n + (n' - n) by omega, halted_stays v n h]; exact h

theorem halt_ge {S0 : Tmpl d} (hv0 : Valid S0) {z T : ℕ} (hF : Follows G Θ S0 z T)
    {n : ℕ} (hn : firstApp G (exec G (evalN S0 z) n) = none) : rt G Θ S0 z T ≤ n := by
  by_contra hc
  exact no_halt_before hlow hΘ hv0 hF (by omega) hn

theorem single_choice {S0 : Tmpl d} (hv0 : Valid S0) {z T : ℕ} (hF : Follows G Θ S0 z T)
    {t : ℕ} (ht : t < T) {i : Fin m} (hk : kind G Θ (traj G Θ S0 t) = .single i) :
    rt G Θ S0 z (t + 1) = rt G Θ S0 z t + 1 ∧
      firstApp G (exec G (evalN S0 z) (rt G Θ S0 z t)) = some i := by
  have hlen : len G Θ (traj G Θ S0 t) z = 1 := by unfold len; rw [hk]
  refine ⟨by rw [rt_succ, hlen], ?_⟩
  have hs := sim_many hlow hΘ hv0 t (fun t' ht' => hF t' (by omega))
  have := (sim_step hlow hΘ (valid_traj hlow hv0 t) (hF t ht).1 (Or.inl hk)).1 0 (by omega)
  rw [← hs, ← exec_add, Nat.add_zero] at this
  exact this

theorem diverge_never_halts {S0 : Tmpl d} (hv0 : Valid S0) {z T : ℕ} (hF : Follows G Θ S0 z T)
    {i : Fin m} (hk : kind G Θ (traj G Θ S0 T) = .diverge i) (hz : bigZ Θ (traj G Θ S0 T) ≤ z) :
    ∀ n, firstApp G (exec G (evalN S0 z) n) ≠ none := by
  intro n hn
  have hge := halt_ge hlow hΘ hv0 hF hn
  obtain ⟨hf, hw, hc, hb0⟩ := kind_diverge hk
  have hv := valid_traj hlow hv0 (Θ := Θ) T
  have hrun := run_lemma hlow hΘ hv hz hf hw hc (n - rt G Θ S0 z T + 1)
    (fun q hq => absurd (hb0 q) hq) (n - rt G Θ S0 z T) (by omega)
  have := hrun.2 (by omega)
  rw [← sim_many hlow hΘ hv0 T hF, ← exec_add, Nat.add_sub_cancel' hge, hn] at this
  cases this

end FractranRunsGap
