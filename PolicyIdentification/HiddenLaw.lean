module

public import PolicyIdentification.Runs
public import PolicyIdentification.TwoPlayers

/-! # Routing identification under unknown, correlated sign installations

The observable squarefree quadratic tests determine every squared row relation.
Full support then forces the two channels to map the sign cube to the same vertices.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.HiddenLaw

open Matrix Finset
open scoped BigOperators

variable {n : ℕ} {p : ℝ}
private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev Test (n : ℕ) := V n → ℝ

/-- A finite installation distribution in real coordinates. The moment identities use
real finite sums and signed residuals; a Mathlib `PMF` instead stores ENNReal masses
and a `HasSum` certificate. On this finite space the two representations agree via
`ENNReal.ofReal` and `ENNReal.toReal`. -/
structure Law (n : ℕ) where
  mass : (Fin n → Bool) → ℝ
  nonneg : ∀ s, 0 ≤ mass s
  total : ∑ s, mass s = 1

/-- One installation is shared by all fresh stack executions, with arbitrary sign masses. -/
noncomputable def episode (Q : Routing (Fin n) p) (w : (Fin n → Bool) → ℝ)
    {k : ℕ} (labels : Fin k → Fin n) (bits : Fin k → Bool) : ℝ :=
  ∑ s, w s * (Execution.listReturns (Execution.profile Q s) labels bits).toReal

private noncomputable def avg (Q : Routing (Fin n) p) (w : (Fin n → Bool) → ℝ) :
    Test n →ₗ[ℝ] ℝ where
  toFun f := ∑ s, w s * f (mean Q.channel s)
  map_add' f g := by simp [mul_add, sum_add_distrib]
  map_smul' a f := by simp [← mul_sum, mul_left_comm]

private def pair (i j : Fin n) : Test n := fun y ↦ y i * y j
private noncomputable def residual (v : V n) (c : ℝ) : Test n :=
  fun y ↦ (∑ k, v k * y k)^2 - c

private theorem expand (E : Test n →ₗ[ℝ] ℝ) (v : V n) (c : ℝ) (f : Test n) :
    E (residual v c * f) =
      (∑ i, ∑ j, (v i * v j) * E (pair i j * f)) - c * E f := by
  have eq : residual v c * f =
      (∑ i, ∑ j, (v i * v j) • (pair i j * f)) - c • f := by
    ext y
    simp only [Pi.mul_apply, residual, pair, pow_two, sum_mul, mul_sum, sub_mul,
      Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [eq]
  simp

private theorem row_sign (Q : Routing (Fin n) p) (s : Fin n → Bool) (i : Fin n) :
    ∑ k, (1 - Q.weight) i k * mean Q.channel s k = Q.stop i * sign (s i) := by
  have h : ((1 - Q.weight) * Q.channel) = diagonal Q.stop :=
    Matrix.mul_nonsing_inv_cancel_left _ _ Q.resolvent_det
  have eq := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (M *ᵥ (sign ∘ s)) i) h
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at eq
  exact eq

private theorem vanishes (Q : Routing (Fin n) p) (s : Fin n → Bool) (i : Fin n) :
    residual ((1-Q.weight) i) (Q.stop i ^ 2) (mean Q.channel s) = 0 := by
  rw [residual, row_sign]
  cases s i <;> simp [sign]

/-- Squaring the entries of the unscaled inverse preserves strict row diagonal dominance. -/
theorem squared_rows_unit (Q : Routing (Fin n) p) :
    IsUnit (Matrix.of fun i j ↦ ((1-Q.weight) i j)^2) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  calc
    _ ≤ ∑ j ∈ univ.erase i, Q.weight i j := by
      apply sum_le_sum
      intro j hj
      have hle := (single_le_sum (fun k _ ↦ Q.nonneg i k) (mem_univ j)).trans
        ((Q.budget i).trans Q.subcritical.le)
      simp [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_mem_erase hj).symm, Real.norm_eq_abs]
      nlinarith [mul_nonneg (Q.nonneg i j) (sub_nonneg.mpr hle)]
    _ < _ := by
      rw [sum_erase_eq_sub (mem_univ i)]
      simpa [Matrix.sub_apply, Q.loopless] using (Q.budget i).trans_lt Q.subcritical

private theorem prod_observed (Q : Routing (Fin n) p) (w : (Fin n → Bool) → ℝ)
    {k : ℕ} (l : Fin k → Fin n) :
    avg Q w (fun y ↦ ∏ j, y (l j)) =
      ∑ x : Fin k → Bool, (∏ j, sign (x j)) * episode Q w l x := by
  have bit (v : ℝ) : ∑ x : Bool, sign x * bitMass v x = v := by
    rw [Fintype.sum_bool]
    simp [bitMass, sign]
    ring
  change (∑ s, w s * ∏ j, mean Q.channel s (l j)) = _
  simp only [episode, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [Execution.listReturns_eq_prod, ENNReal.toReal_prod, Execution.root_mass]
  simp_rw [mul_left_comm _ (w s), ← prod_mul_distrib]
  rw [← mul_sum, ← Fintype.prod_sum (fun j x ↦ sign x * bitMass (mean Q.channel s (l j)) x)]
  simp only [bit]

/-- Once the routing is known, singles and pairs of distinct roots determine even the
repeated-root pair laws for an arbitrary installation distribution. -/
theorem complete_pair_laws (Q : Routing (Fin n) p) (v w : Law n)
    (single : ∀ i b, episode Q v.mass ![i] ![b] = episode Q w.mass ![i] ![b])
    (cross : ∀ i j, i ≠ j → ∀ bits : Fin 2 → Bool,
      episode Q v.mass ![i,j] bits = episode Q w.mass ![i,j] bits)
    (i j : Fin n) (b d : Bool) : episode Q v.mass ![i,j] ![b,d] =
      episode Q w.mass ![i,j] ![b,d] := by
  let L := avg Q v.mass - avg Q w.mass
  have one : L 1 = 0 := by simp [L, avg, v.total, w.total]
  have off (k l : Fin n) (hne : k ≠ l) : L (pair k l) = 0 := by
    apply sub_eq_zero.mpr
    have e := (prod_observed Q v.mass ![k,l]).trans (by
      simp only [cross k l hne]; exact (prod_observed Q w.mass ![k,l]).symm)
    change avg Q v.mass (fun y ↦ y k * y l) = avg Q w.mass (fun y ↦ y k * y l)
    simpa [pair, Fin.prod_univ_succ] using e
  have diag : (fun k ↦ L (pair k k)) = 0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr (squared_rows_unit Q)
    rw [Matrix.mulVec_zero]
    funext k
    have eq : L (residual ((1-Q.weight) k) (Q.stop k ^ 2) * 1) = 0 := by
      simp [L, avg, vanishes]
    rw [expand, one, mul_zero, sub_zero] at eq
    simpa [Matrix.mulVec, dotProduct, pow_two] using (show
      ∑ a, (((1-Q.weight) k a)^2 * L (pair a a)) = 0 by
        convert eq using 1
        apply sum_congr rfl
        intro a _
        rw [sum_eq_single a]
        · simp [pow_two]
        · intro l _ hl
          simp [off a l hl.symm]
        · simp)
  have pairZero (k l : Fin n) : L (pair k l) = 0 := by
    by_cases h : k = l
    · subst l; exact congrFun diag k
    · exact off k l h
  have first (k : Fin n) : L (fun y ↦ y k) = 0 := by
    apply sub_eq_zero.mpr
    have same (x : Fin 1 → Bool) := single k (x 0)
    have form (x : Fin 1 → Bool) : x = ![x 0] := by funext a; fin_cases a; rfl
    have e := (prod_observed Q v.mass ![k]).trans (by
      simpa only [fun x ↦ show episode Q v.mass ![k] x = episode Q w.mass ![k] x by
        rw [form x]; exact same x] using (prod_observed Q w.mass ![k]).symm)
    simpa [Fin.prod_univ_succ] using e
  let f : Test n := fun y ↦ bitMass (y i) b * bitMass (y j) d
  have poly : (4 : ℝ) • f = (1 : Test n) + sign b • (fun y ↦ y i) +
      sign d • (fun y ↦ y j) + (sign b * sign d) • pair i j := by
    funext y
    simp [f, bitMass, pair]
    ring
  have eq := congrArg L poly
  simp [one, first, pairZero] at eq
  have h : avg Q v.mass f = avg Q w.mass f := sub_eq_zero.mp (show L f = 0 by linarith)
  simpa [episode, Execution.listReturns_eq_prod, ENNReal.toReal_prod, Execution.root_mass,
    Fin.prod_univ_succ, avg, f] using h

/-- Two source distributions may differ. Only the second needs positive mass at every sign
installation. Agreement of the pair and mixed fourth moments identifies the routing. -/
private theorem row_relations (Q R : Routing (Fin n) p) (w v : (Fin n → Bool) → ℝ)
    (nonneg : ∀ s, 0 ≤ v s)
    (one : avg Q w 1 = avg R v 1)
    (two : ∀ i j, avg Q w (pair i j) = avg R v (pair i j))
    (four : ∀ k l i j, i ≠ j →
      avg Q w (pair k l * pair i j) = avg R v (pair k l * pair i j)) (h : Fin n) :
    ∀ s, 0 < v s → residual ((1-Q.weight) h) (Q.stop h ^ 2) (mean R.channel s) = 0 := by
  let f := residual ((1-Q.weight) h) (Q.stop h ^ 2)
  have base (g : Test n) : avg Q w (f * g) = 0 := by
    change ∑ s, w s * (residual _ _ (mean Q.channel s) * _) = 0
    simp [vanishes]
  have constant : avg R v f = 0 := by
    have a := base 1
    unfold f at a ⊢
    rw [expand] at a
    simp only [mul_one, two, one] at a
    simpa [expand] using (show avg R v (residual ((1-Q.weight) h) (Q.stop h ^ 2) * 1) = 0 by
      rw [expand]; simpa using a)
  have off (i j : Fin n) (ij : i ≠ j) : avg R v (pair i j * f) = 0 := by
    have a := base (pair i j)
    unfold f at a ⊢
    rw [mul_comm, expand]
    rw [expand] at a
    simpa only [fun k l ↦ four k l i j ij, two] using a
  let z (j : Fin n) := avg R v (pair j j * f)
  have allZero : z = 0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr (squared_rows_unit R)
    rw [Matrix.mulVec_zero]
    funext i
    have own : avg R v (residual ((1-R.weight) i) (R.stop i^2) * f) = 0 := by
      change ∑ s, v s * (residual _ _ (mean R.channel s) * _) = 0
      simp [vanishes]
    rw [expand, constant, mul_zero, sub_zero] at own
    have collapse (j : Fin n) :
        (∑ k, ((1-R.weight) i j * (1-R.weight) i k) * avg R v (pair j k * f)) =
        ((1-R.weight) i j)^2 * z j := by
      rw [sum_eq_single j]
      · simp [pow_two, z]
      · intro k _ hkj
        simp [off j k hkj.symm]
      · simp
    simpa only [collapse, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] using own
  have each (i j : Fin n) : avg R v (pair i j * f) = 0 := by
    by_cases ij : i = j
    · subst j
      exact congrFun allZero i
    · exact off i j ij
  have normZero : avg R v (f * f) = 0 := by
    change avg R v (residual _ _ * f) = 0
    rw [expand]
    simp [each, constant]
  change (∑ s, v s * (f (mean R.channel s) * f (mean R.channel s))) = 0 at normZero
  intro s hs
  have term := single_le_sum (s := univ)
    (f := fun t ↦ v t * (f (mean R.channel t) * f (mean R.channel t)))
    (fun t _ ↦ mul_nonneg (nonneg t) (mul_self_nonneg _)) (mem_univ s)
  rw [normZero] at term
  by_contra ne
  exact (mul_pos hs (mul_self_pos.mpr ne)).not_ge term

private noncomputable def decode (Q R : Routing (Fin n) p) (s : Fin n → Bool) (i : Fin n) :=
  decide (0 < ∑ k, (1-Q.weight) i k * mean R.channel s k)

private theorem recover_vertex (Q R : Routing (Fin n) p) (s : Fin n → Bool)
    (cube : ∀ i, residual ((1-Q.weight) i) (Q.stop i ^ 2) (mean R.channel s) = 0) :
    mean Q.channel (decode Q R s) = mean R.channel s := by
  change Q.channel *ᵥ (sign ∘ decode Q R s) = _
  apply Q.reward_unique
  funext i
  have eq := cube i
  simp only [residual, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg] at eq
  have balance : (∑ k, (1-Q.weight) i k * mean R.channel s k) =
      Q.stop i * sign (decode Q R s i) := by
    dsimp only [decode]
    rcases eq with h | h <;> rw [h]
    · simp [Q.stop_pos, sign]
    · simp [sign, not_lt.mpr (Q.stop_pos i).le]
  have step := congrFun (Matrix.sub_mulVec (1 : Matrix (Fin n) (Fin n) ℝ) Q.weight
    (mean R.channel s)) i
  rw [Matrix.one_mulVec] at step
  change _ = mean R.channel s i - _ at step
  rw [Pi.add_apply, Matrix.mulVec_diagonal]
  change _ = Q.stop i * sign (decode Q R s i) + _
  change ((1-Q.weight) *ᵥ mean R.channel s) i = _ at balance
  linarith

private theorem cube_identifies (Q R : Routing (Fin n) p)
    (cube : ∀ s i, residual ((1-Q.weight) i) (Q.stop i ^ 2) (mean R.channel s) = 0) :
    Q.weight = R.weight := by
  classical
  let chooseSign := decode Q R
  have root (s : Fin n → Bool) : mean Q.channel (chooseSign s) = mean R.channel s :=
    recover_vertex Q R s (cube s)
  have injective : Function.Injective chooseSign := by
    intro s t h
    have eq := (root s).symm.trans ((congrArg (mean Q.channel) h).trans (root t))
    have signs := Matrix.mulVec_injective_iff_isUnit.mpr R.channel_unit
      (a₁ := sign ∘ s) (a₂ := sign ∘ t) eq
    funext i
    have hs := congrFun signs i
    cases a : s i <;> cases b : t i <;> simp_all [Function.comp_apply, sign] <;> norm_num at hs
  apply weight_eq_of_agree Q R (t := 4) (r := 3) le_rfl le_rfl
  intro k labels _ bits
  symm
  apply Fintype.expect_bijective chooseSign (Finite.injective_iff_bijective.mp injective)
  intro s
  simp only [conditionalMass, root]

private theorem compatible_rows (Q R : Routing (Fin n) p) (w v : Law n)
    (data : ∀ {k : ℕ} (labels : Fin k → Fin n), Allowed labels 4 3 → ∀ bits,
      episode Q w.mass labels bits = episode R v.mass labels bits) (s : Fin n → Bool)
    (hs : 0 < v.mass s) (h : Fin n) :
    residual ((1-Q.weight) h) (Q.stop h ^ 2) (mean R.channel s) = 0 := by
  apply row_relations Q R w.mass v.mass v.nonneg _ _ _ h s hs
  · simpa [avg] using w.total.trans v.total.symm
  · intro i j
    have allowed : Allowed ![i,j] 4 3 := by
      refine ⟨by decide, fun x ↦ ?_⟩
      have le := card_filter_le univ (fun u : Fin 2 ↦ ![i,j] u = x)
      simp only [card_univ, Fintype.card_fin] at le
      exact le.trans (by decide)
    have H := (prod_observed Q w.mass ![i,j]).trans (by
      simp only [data _ allowed]; exact (prod_observed R v.mass ![i,j]).symm)
    change avg Q w.mass (fun y ↦ y i * y j) = avg R v.mass (fun y ↦ y i * y j)
    simpa [Fin.prod_univ_succ] using H
  · intro k l i j hij
    have allowed : Allowed ![k,l,i,j] 4 3 := by
      refine ⟨le_rfl, fun x ↦ ?_⟩
      have lt : #{u : Fin 4 | ![k,l,i,j] u = x} < #(univ : Finset (Fin 4)) := by
        apply lt_of_le_of_ne (card_filter_le ..)
        intro he
        have all := card_filter_eq_iff.mp he
        exact hij ((all 2 (mem_univ _)).trans (all 3 (mem_univ _)).symm)
      exact Nat.le_of_lt_succ (by simpa using lt)
    have H := (prod_observed Q w.mass ![k,l,i,j]).trans (by
      simp only [data _ allowed]; exact (prod_observed R v.mass ![k,l,i,j]).symm)
    simpa [Fin.prod_univ_succ, pair, mul_assoc, Pi.mul_def] using H

/-- With unknown and possibly different full-support sign laws, four runs, at most three
per label, identify the entire loopless routing from passive interpreter observations. -/
theorem weight_eq_of_episode (Q R : Routing (Fin n) p) (w v : Law n)
    (full : ∀ s, 0 < v.mass s)
    (data : ∀ {k : ℕ} (labels : Fin k → Fin n), Allowed labels 4 3 → ∀ bits,
      episode Q w.mass labels bits = episode R v.mass labels bits) : Q.weight = R.weight := by
  apply cube_identifies
  intro s h
  exact compatible_rows Q R w v data s (full s) h

/-- Uniform independent fair signs on the labelled coordinates. -/
noncomputable def fair (n : ℕ) : Law n where
  mass _ := (Fintype.card (Fin n → Bool) : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp

private theorem episode_fair (Q : Routing (Fin n) p) {k : ℕ} (l : Fin k → Fin n) (x) :
    episode Q (fair n).mass l x = Execution.episode Q l x := by
  simp [episode, Execution.episode, fair, Finset.expect, ← mul_sum, NNRat.smul_def]

/-- Unknown full-support sign laws give the same sharp uniform cutoff as independent fair
signs on three or more players. The two possible worlds may have different installation laws. -/
theorem identification_iff (hn : 3 ≤ n) (hp : 0 < p) (hp' : p < 1) (t r : ℕ) :
    (∀ (Q R : Routing (Fin n) p) (w v : Law n), (∀ s, 0 < w.mass s) → (∀ s, 0 < v.mass s) →
      (∀ {k : ℕ} (labels : Fin k → Fin n), Allowed labels t r → ∀ bits,
        episode Q w.mass labels bits = episode R v.mass labels bits) → Q.weight = R.weight) ↔
      4 ≤ t ∧ 3 ≤ r := by
  constructor
  · intro identify
    apply (Execution.interpreter_identification_iff hn hp hp' t r).mp
    intro Q R h
    have pos (s : Fin n → Bool) : 0 < (fair n).mass s := by
      simp [fair]
    apply identify Q R (fair n) (fair n) pos pos
    intro k labels allowed bits
    simpa only [episode_fair] using h labels allowed bits
  · rintro ⟨ht, hr⟩ Q R w v _ full data
    apply weight_eq_of_episode Q R w v full
    intro k l allowed
    exact data l ⟨allowed.1.trans ht, fun i ↦ (allowed.2 i).trans hr⟩

private noncomputable def transport (v : Law n) (g : (Fin n → Bool) → Fin n → Bool) : Law n where
  mass t := ∑ s, if g s = t then v.mass s else 0
  nonneg _ := sum_nonneg fun s _ ↦ by split <;> simp [v.nonneg]
  total := by rw [sum_comm]; simpa using v.total

private theorem transport_episode (Q R : Routing (Fin n) p) (v : Law n)
    (g : (Fin n → Bool) → Fin n → Bool)
    (same : ∀ s, 0 < v.mass s → mean Q.channel (g s) = mean R.channel s)
    {k : ℕ} (l : Fin k → Fin n) (x : Fin k → Bool) :
    episode Q (transport v g).mass l x = episode R v.mass l x := by
  simp only [episode, transport, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [sum_ite_eq, mem_univ, ite_true]
  by_cases pos : 0 < v.mass s
  · simp only [Execution.listReturns_eq_prod, ENNReal.toReal_prod, Execution.root_mass, same s pos]
  · simp [le_antisymm (le_of_not_gt pos) (v.nonneg s)]

/-- Under arbitrary unknown installation laws, a candidate routing fits the capped data
exactly when its channel cube contains every occupied vertex of the generating model. -/
theorem fits_iff_vertices (Q R : Routing (Fin n) p) (v : Law n) :
    (∃ w : Law n, ∀ {k : ℕ} (l : Fin k → Fin n), Allowed l 4 3 → ∀ x,
      episode Q w.mass l x = episode R v.mass l x) ↔
      ∀ s, 0 < v.mass s → ∃ t, mean Q.channel t = mean R.channel s := by
  constructor
  · rintro ⟨w, data⟩ s hs
    exact ⟨_, recover_vertex Q R s (compatible_rows Q R w v data s hs)⟩
  · intro contains
    classical
    let g (s : Fin n → Bool) := if hs : 0 < v.mass s then (contains s hs).choose else s
    have same (s) (hs : 0 < v.mass s) : mean Q.channel (g s) = mean R.channel s := by
      simpa [g, hs] using (contains s hs).choose_spec
    exact ⟨transport v g, fun l _ x ↦ transport_episode Q R v g same l x⟩

/-- Even without full support, larger passive experiments never further shrink the set of
compatible routings when their nuisance installation laws may be refitted. The one fitted
law on the right must work simultaneously for every finite root list. -/
theorem fits_iff_unlimited (Q R : Routing (Fin n) p) (v : Law n) :
    (∃ w : Law n, ∀ {k : ℕ} (l : Fin k → Fin n), Allowed l 4 3 → ∀ x,
      episode Q w.mass l x = episode R v.mass l x) ↔
    (∃ w : Law n, ∀ {k : ℕ} (l : Fin k → Fin n) (x : Fin k → Bool),
      episode Q w.mass l x = episode R v.mass l x) := by
  constructor
  · rintro ⟨w, data⟩
    exact ⟨transport v (decode Q R), fun l x ↦ transport_episode Q R v _ (fun s hs ↦
      recover_vertex Q R s (compatible_rows Q R w v data s hs)) l x⟩
  · rintro ⟨w, all⟩
    exact ⟨w, fun l _ x ↦ all l x⟩

/-- Probability of an installation in which the two signs disagree. -/
noncomputable def disagreement (w : Law 2) := ∑ s, if s 0 = s 1 then 0 else w.mass s

private noncomputable def coord (Q : Routing (Fin 2) p) (i : Fin 2) := 2*Q.channel i 0 - 1

private theorem pair_two (Q : Routing (Fin 2) p) (w : Law 2) (i j : Fin 2) :
    avg Q w.mass (pair i j) =
      (1-disagreement w) + disagreement w * coord Q i * coord Q j := by
  have col (k : Fin 2) : Q.channel k 1 = 1-Q.channel k 0 := by
    have h := Q.row_sum_channel k
    rw [Fin.sum_univ_two] at h
    linarith
  have both (s : Fin 2 → Bool) :
      w.mass s * (mean Q.channel s i * mean Q.channel s j) =
        w.mass s + (if s 0 = s 1 then 0 else w.mass s)*(coord Q i*coord Q j-1) := by
    cases h : s 0 <;> cases h' : s 1 <;> simp [mean, Fin.sum_univ_two, h,h',sign,coord,col] <;> ring
  change (∑ s, w.mass s * (mean Q.channel s i * mean Q.channel s j)) = _
  simp_rw [both]
  rw [sum_add_distrib, w.total, ← sum_mul]
  unfold disagreement
  ring

/-- With two players, any positive chance of opposite signs suffices in the generating
model. Neither this probability nor either installation law has to be known. -/
theorem two_player_recovery (Q R : Routing (Fin 2) p) (w v : Law 2) (positive : 0 < disagreement v)
    (data : ∀ i j x, episode Q w.mass ![i,j] x = episode R v.mass ![i,j] x) :
    Q.weight = R.weight := by
  have xy (i j : Fin 2) := (prod_observed Q w.mass ![i,j]).trans (by
    simp only [data]; exact (prod_observed R v.mass ![i,j]).symm)
  have pairEq (i j : Fin 2) : avg Q w.mass (pair i j) = avg R v.mass (pair i j) := by
    change avg Q w.mass (fun y ↦ y i*y j) = avg R v.mass (fun y ↦ y i*y j)
    simpa [Fin.prod_univ_succ] using xy i j
  simp_rw [pair_two] at pairEq
  let x := coord Q 0
  let y := coord Q 1
  let b := coord R 0
  let d := coord R 1
  let u := disagreement w
  let v' := disagreement v
  have xx : (1-u)+u*x*x = (1-v')+v'*b*b := pairEq 0 0
  have xy' : (1-u)+u*x*y = (1-v')+v'*b*d := pairEq 0 1
  have yy : (1-u)+u*y*y = (1-v')+v'*d*d := pairEq 1 1
  have dx : 0 < x-y := by
    dsimp [x,y,coord]; linarith [Q.channel_lt_diag (by decide : (1:Fin 2) ≠ 0)]
  have db : 0 < b-d := by
    dsimp [b,d,coord]; linarith [R.channel_lt_diag (by decide : (1:Fin 2) ≠ 0)]
  have var : u*(x-y)^2 = v'*(b-d)^2 := by linarith [xx,xy',yy]
  have proj : u*x*(x-y) = v'*b*(b-d) := by linarith [xx,xy']
  have kv : 0 < v'*(b-d)^2 := mul_pos positive (sq_pos_of_pos db)
  have identity (z a k : ℝ) :
      ((1-z)+z*a*a)*(z*k^2) - (z*a*k)^2 = (1-z)*(z*k^2) := by ring
  have uv : u = v' := by
    have h := identity u x (x-y)
    rw [xx,var,proj,identity] at h
    linarith [mul_right_cancel₀ kv.ne' h]
  rw [uv] at var proj
  have deq : x-y = b-d := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ positive.ne' var) with h|h
    · exact h
    · linarith
  rw [deq] at proj
  have xb := mul_left_cancel₀ positive.ne' (mul_right_cancel₀ db.ne' proj)
  have yd : y=d := by linarith
  apply Q.weight_eq_of_channel_eq
  have first (i : Fin 2) : Q.channel i 0 = R.channel i 0 := by
    change 2*Q.channel 0 0-1 = 2*R.channel 0 0-1 at xb
    change 2*Q.channel 1 0-1 = 2*R.channel 1 0-1 at yd
    fin_cases i
    · change Q.channel 0 0 = R.channel 0 0; linarith only [xb]
    · change Q.channel 1 0 = R.channel 1 0; linarith only [yd]
  ext i j
  fin_cases j
  · exact first i
  · have h := Q.row_sum_channel i
    have h' := R.row_sum_channel i
    rw [Fin.sum_univ_two, first] at h
    rw [Fin.sum_univ_two] at h'
    change Q.channel i 1 = R.channel i 1
    linarith

/-- Put all but a fraction a of the episodes at the constant positive installation.
The remaining episodes have fresh independent fair signs. -/
noncomputable def rareFair (n : ℕ) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) : Law n where
  mass s := (if s = fun _ ↦ true then 1-a else 0) + a * (fair n).mass s
  nonneg s := add_nonneg (by split <;> linarith) (mul_nonneg ha.le ((fair n).nonneg s))
  total := by simp [sum_add_distrib, ← mul_sum, (fair n).total]

/-- The contamination law has full support however small the fair component is. -/
theorem rareFair_pos (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (s : Fin n → Bool) :
    0 < (rareFair n a ha ha').mass s := by
  apply add_pos_of_nonneg_of_pos (by split <;> linarith)
  exact mul_pos ha (by simp [fair])

/-- For every list, even outside the identifying budgets, the entire difference of
the two laws is rescaled by a. An exact cutoff gives no distribution-free sample bound. -/
theorem rareFair_difference (Q R : Routing (Fin n) p) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1)
    {k : ℕ} (l : Fin k → Fin n) (x : Fin k → Bool) :
    episode Q (rareFair n a ha ha').mass l x - episode R (rareFair n a ha ha').mass l x =
      a * (Execution.episode Q l x - Execution.episode R l x) := by
  have mixture (T : Routing (Fin n) p) :
      episode T (rareFair n a ha ha').mass l x =
        (1-a) * (∏ j, bitMass 1 (x j)) + a * Execution.episode T l x := by
    rw [← episode_fair]
    simp only [episode, rareFair, add_mul, sum_add_distrib, mul_assoc, ← mul_sum,
      ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    simp [Execution.listReturns_eq_prod, ENNReal.toReal_prod, Execution.root_mass,
      mean, sign, T.row_sum_channel]
  rw [mixture, mixture]; ring

/-- An installation with just h negative. -/
def defect (h k : Fin n) : Bool := decide (k ≠ h)

/-- Positive mass on the n single-defect installations suffices. All other signs and
their probabilities may be absent or unknown, even to the competing model. -/
theorem singleton_recovery (Q R : Routing (Fin n) p) (w v : Law n)
    (excited : ∀ h, 0 < v.mass (defect h))
    (data : ∀ {k : ℕ} (l : Fin k → Fin n), Allowed l 4 3 → ∀ x,
      episode Q w.mass l x = episode R v.mass l x) : Q.weight = R.weight := by
  classical
  let M := (1-Q.weight) * R.channel
  have row (i : Fin n) : ∑ k, M i k = Q.stop i := by
    have z : M *ᵥ (1 : Fin n → ℝ) = (1-Q.weight) *ᵥ 1 := by
      rw [show M = _ from rfl, ← mulVec_mulVec, R.channel_mul_one]
    rw [sub_mulVec,one_mulVec] at z
    simpa [mulVec,dotProduct,Routing.stop] using congrFun z i
  have evalSign (i : Fin n) (s : Fin n → Bool) :
      (∑ k, (1-Q.weight) i k * mean R.channel s k) = ∑ k, M i k * sign (s k) :=
    congrFun (mulVec_mulVec (sign ∘ s) (1-Q.weight) R.channel) i
  have coordinate (i h : Fin n) : M i h = 0 ∨ M i h = Q.stop i := by
    have eq := compatible_rows Q R w v data (defect h) (excited h) i
    simp only [residual, sub_eq_zero, evalSign,sq_eq_sq_iff_eq_or_eq_neg] at eq
    have signed (k : Fin n) : M i k * sign (defect h k) =
        M i k - if k=h then 2*M i k else 0 := by
      by_cases hh : k=h <;> simp [defect,hh,sign] ; ring
    simp only [signed,sum_sub_distrib, row, sum_ite_eq',mem_univ,ite_true] at eq
    rcases eq with pos|neg <;> (first | left; linarith | right; linarith)
  apply cube_identifies
  intro s i
  obtain ⟨h,hh⟩ : ∃ h, M i h = Q.stop i := by
    by_contra! none
    have zero (k) := (coordinate i k).resolve_right (none k)
    have := row i
    simp [zero] at this
    exact (Q.stop_pos i).ne this
  have z : ∑ k ∈ univ.erase h, M i k = 0 := by rw [sum_erase_eq_sub (mem_univ h),row,hh,sub_self]
  have other (k : Fin n) (ne : k ≠ h) := (sum_eq_zero_iff_of_nonneg (s := univ.erase h)
    (f := M i) (fun l _ ↦ (coordinate i l).elim (fun eq ↦ eq.ge)
      (fun eq ↦ eq ▸ (Q.stop_pos i).le))).mp z k (mem_erase.mpr ⟨ne,mem_univ k⟩)
  simp only [residual, evalSign]
  rw [sum_eq_single h (fun k _ ne ↦ by simp [other k ne]) (by simp),hh]
  cases b : s h <;> simp [sign]

end PolicyIdentification.HiddenLaw
