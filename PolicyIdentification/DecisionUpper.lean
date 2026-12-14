module

public import PolicyIdentification.HeteroBudget
public import PolicyIdentification.HeteroFour

/-!
# Decisions from repeated observations

`hit_eq_of_decision_budget` recovers the specified hit. At a biased outcome the
inverse row of the known column supplies the missing tripled outcome. A trace
then supplies the other missing entry in each mixed slice.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Hetero

open Matrix Finset Filter
open scoped BigOperators Topology Classical

variable {n : ℕ} {p : ℝ}

/-- Sufficient total cap when at least two runs at one label are allowed. -/
def DecisionBudget (m : Fin n → ℝ) (i j : Fin n) (t r : ℕ) : Prop :=
  if ∃ a, m i ≠ a ∧ ∀ k, k ≠ i → m k = a then 1 ≤ t
  else if m i = 0 ∧ 3 ≤ #{k | m k = 0} then 4 ≤ t ∧ (m j = 0 → 3 ≤ r)
  else 3 ≤ t

variable {Q R : Routing (Fin n) p} {m : Fin n → ℝ}
  {lo : ∀ k, -1 < m k} {hi : ∀ k, m k < 1}

private theorem decrease {t r a b : ℕ} (data : LawAgree Q R m lo hi t r)
    (ht : a ≤ t) (hr : b ≤ r) : LawAgree Q R m lo hi a b :=
  fun l ok ↦ data l ⟨ok.1.trans ht, fun i ↦ (ok.2 i).trans hr⟩

-- Subtract the known biased contributions to convert to unweighted moments.
private theorem gram_eq (data : LawAgree Q R m lo hi 4 2) :
    probeGram Q.channel = probeGram R.channel := by
  have small : LawAgree Q R m lo hi 3 2 := decrease data (by decide) le_rfl
  have cols := small.biased_column_eq
  ext i j
  have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j)
    (data.covMatrix_eq (by decide) le_rfl)
  unfold covMatrix at e
  unfold probeGram
  rw [Matrix.mul_apply, Matrix.mul_apply, ← sub_eq_zero, ← sum_sub_distrib] at e ⊢
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply] at e ⊢
  refine Eq.trans (sum_congr rfl ?_) e
  intro k _
  by_cases h : m k = 0
  · simp [h]
  · rw [cols k h, cols k h, sub_self, sub_self]

private theorem legal_fourth (data : LawAgree Q R m lo hi 4 2)
    (i j a b : Fin n) (ij : i ≠ j) (ni : ¬ (a = i ∧ b = i)) (nj : ¬ (a = j ∧ b = j)) :
    fourth Q.channel i j a b = fourth R.channel i j a b := by
  have ok : Allowed ![i,j,a,b] 4 2 := by
    refine ⟨le_rfl, fun x ↦ ?_⟩
    rw [Finset.card_filter, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show ![i,j,a,b] 2 = a from rfl,
      show ![i,j,a,b] 3 = b from rfl]
    grind
  have hv := data.means (by decide) (by decide)
  have hg := data.covMatrix_eq (by decide) le_rfl
  have small : LawAgree Q R m lo hi 3 2 := decrease data (by decide) le_rfl
  have cols := small.biased_column_eq
  have h := observed Q (law m lo hi) (Q.channel *ᵥ m) ![i,j,a,b]
  have g := observed R (law m lo hi) (R.channel *ᵥ m) ![i,j,a,b]
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    show ![i,j,a,b] 2 = a from rfl,
      show ![i,j,a,b] 3 = b from rfl, moments4] at h g
  rw [hg, hv] at h
  simp only [data _ ok] at h
  have e := add_left_cancel (h.trans g.symm)
  apply mul_left_cancel₀ (by norm_num : (-2 : ℝ) ≠ 0)
  rw [← sub_eq_zero] at e
  rw [← sub_eq_zero, ← mul_sub]
  simp only [fourth, cumulant4, ← sum_sub_distrib, mul_sum] at e ⊢
  refine Eq.trans (sum_congr rfl ?_) e
  intro k _
  by_cases z : m k = 0
  · rw [z]
    ring
  · simp only [cols k z, sub_self, mul_zero]

private theorem mixed_action (P : Routing (Fin n) p) (i j : Fin n) :
    of (fourth P.channel i j) * (probeGram P.channel)⁻¹ * P.channel =
    P.channel * diagonal (fun h ↦ P.channel i h * P.channel j h) := by
  have fac : of (fourth P.channel i j) =
      P.channel * diagonal (fun h ↦ P.channel i h * P.channel j h) * P.channelᵀ := by
    ext k l
    rw [Matrix.of_apply, fourth, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    exact sum_congr rfl fun _ _ ↦ by ring
  have ht := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_transpose P.channel).mpr P.channel_unit)
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp P.channel_unit
  rw [fac, probeGram, Matrix.mul_inv_rev]
  simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_nonsing_inv _ ht]

-- The known column fixes the dual vector. Its coordinate at j is nonzero.
private theorem tripled (data : LawAgree Q R m lo hi 4 2)
    {j : Fin n} (hj : m j ≠ 0) (k : Fin n) (jk : j ≠ k) :
    fourth Q.channel j k j j = fourth R.channel j k j j := by
  have small : LawAgree Q R m lo hi 3 2 := decrease data (by decide) le_rfl
  have col := small.biased_column_eq j hj
  let D := (probeGram Q.channel)⁻¹ * Q.channel
  have matchD (a) : D a j = ((probeGram R.channel)⁻¹ * R.channel) a j := by
    simp only [D, gram_eq data, Matrix.mul_apply, col]
  have product (P : Routing (Fin n) p) :
      ∑ a, fourth P.channel j k j a * ((probeGram P.channel)⁻¹ * P.channel) a j =
        P.channel j j * (P.channel j j * P.channel k j) := by
    have h := mixed_action P j k
    rw [Matrix.mul_assoc] at h
    have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j j) h
    rwa [Matrix.mul_apply, Matrix.mul_diagonal] at e
  have diff : ∑ a, (fourth Q.channel j k j a - fourth R.channel j k j a) * D a j = 0 := by
    simp only [sub_mul, sum_sub_distrib]
    change (∑ a, fourth Q.channel j k j a * ((probeGram Q.channel)⁻¹ * Q.channel) a j) -
      (∑ a, fourth R.channel j k j a * D a j) = 0
    rw [product]
    simp only [matchD, product, col, sub_self]
  rw [sum_eq_single_of_mem j (mem_univ _)] at diff
  · have id : D = Q.channel⁻¹ᵀ := by
      unfold D probeGram
      rw [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp Q.channel_unit), Matrix.mul_one,
        Matrix.transpose_nonsing_inv]
    rw [id, Matrix.transpose_apply] at diff
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp diff).resolve_right
    intro zero
    simpa [zero, Q.loopless] using Q.inverse_entry j j
  · intro a _ ne
    rw [legal_fourth data j k j a jk (by simp [ne]) (by simp [jk]), sub_self, zero_mul]

private theorem swap_fourth (P : Routing (Fin n) p) (j k a b : Fin n) :
    fourth P.channel j k a b = fourth P.channel j a k b := by
  exact sum_congr rfl fun _ _ ↦ by ring

-- A repeated outcome first recovers its diagonal slice. The only possible
-- discrepancy in the mixed slice j,k is now the k,k entry.
private theorem complete_mixed (data : LawAgree Q R m lo hi 4 2)
    {j : Fin n} (hj : m j ≠ 0) (k : Fin n) :
    fourth Q.channel j k = fourth R.channel j k := by
  have hg := gram_eq data
  have diag : fourth Q.channel j j = fourth R.channel j j := by
    apply diagonal_slice_eq Q.channel_unit R.channel_unit hg
    intro a b off
    by_cases ja : j = a
    · subst a
      have perm (P : Routing (Fin n) p) :
          fourth P.channel j j j b = fourth P.channel j b j j :=
        sum_congr rfl fun _ _ ↦ by ring
      rw [perm, perm R, tripled data hj b (by grind)]
    rw [swap_fourth, swap_fourth R]
    by_cases jb : j = b
    · subst b
      exact tripled data hj a ja
    exact legal_fourth data j a j b ja (by grind) (by grind)
  by_cases jk : j = k
  · rwa [← jk]
  let d := fourth Q.channel j k k k - fourth R.channel j k k k
  have eq : of (fourth Q.channel j k) - of (fourth R.channel j k) = single k k d := by
    ext a b
    simp only [Matrix.sub_apply, of_apply, Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rfl
    by_cases jj : a = j ∧ b = j
    · rw [jj.1, jj.2, tripled data hj k jk, sub_self]
    rw [legal_fourth data j k a b jk jj (by grind), sub_self]
  have tr := congrArg (fun M ↦ (M * (probeGram R.channel)⁻¹).trace) eq
  rw [Matrix.sub_mul, Matrix.trace_sub, ← hg, fourth_trace _ Q.channel_unit, hg,
    fourth_trace _ R.channel_unit, sub_self, Matrix.trace_single_mul, smul_eq_mul] at tr
  have pd : (probeGram R.channel).PosDef := by
    simpa [probeGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self R.channel
        (Matrix.vecMul_injective_iff_isUnit.mpr R.channel_unit)
  have dz := (mul_eq_zero.mp tr.symm).resolve_right (pd.inv.diag_pos (i := k)).ne'
  have h : of (fourth Q.channel j k) = of (fourth R.channel j k) :=
    sub_eq_zero.mp (by simpa [dz] using eq)
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ fun a b ↦ M a b) h

private theorem hit_of_col (i j : Fin n) (col : ∀ a, Q.channel a i = R.channel a i) :
    Q.hit j i = R.hit j i := by
  apply mul_right_cancel₀ (R.channel_diag_pos i).ne'
  rw [← Active.channel_entry_hit R, ← col i, ← Active.channel_entry_hit Q, col]

private theorem visible_hit (data : LawAgree Q R m lo hi 4 2)
    {j : Fin n} (hj : m j ≠ 0) (i : Fin n) (nz : R.channel j i ≠ 0) :
    Q.hit j i = R.hit j i := by
  let O := Q.channel⁻¹ * R.channel
  have prod : Q.channel * O = R.channel :=
    Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.channel_unit)
  obtain ⟨h, nh⟩ : ∃ h, O h i ≠ 0 := by
    by_contra! zero
    have e := congrFun (congrFun prod j) i
    simp only [Matrix.mul_apply, zero, mul_zero, sum_const_zero] at e
    exact nz e.symm
  have same (k : Fin n) : Q.channel j h * Q.channel k h = R.channel j i * R.channel k i := by
    have mul : diagonal (fun a ↦ Q.channel j a * Q.channel k a) * O =
        O * diagonal (fun b ↦ R.channel j b * R.channel k b) := by
      apply Q.channel_unit.mul_left_cancel
      rw [← Matrix.mul_assoc, ← mixed_action Q j k, Matrix.mul_assoc, prod,
        complete_mixed data hj, gram_eq data, mixed_action, ← Matrix.mul_assoc, prod]
    have e := congrFun (congrFun mul h) i
    simp only [diagonal_mul, mul_diagonal] at e
    exact mul_right_cancel₀ nh (e.trans (mul_comm ..))
  have row : Q.channel j h = R.channel j i :=
    (mul_self_inj_of_nonneg (Q.channel_nonneg j h) (R.channel_nonneg j i)).mp (same j)
  have col (k) : Q.channel k h = R.channel k i :=
    mul_left_cancel₀ nz (by rw [← row, same, row])
  have label : h = i := by
    by_contra ne
    have lt := Q.channel_lt_diag (Ne.symm ne)
    rw [col, col] at lt
    exact (R.channel_lt_diag ne).not_ge lt.le
  subst h
  exact hit_of_col i j col

private theorem exceptional_column (a : ℝ) (i : Fin n) (diff : m i ≠ a)
    (others : ∀ k, k ≠ i → m k = a) (hv : Q.channel *ᵥ m = R.channel *ᵥ m) (j : Fin n) :
    Q.channel j i = R.channel j i := by
  have eq (P : Routing (Fin n) p) :
      (P.channel *ᵥ m) j - a = P.channel j i * (m i - a) := by
    calc
      _ = (P.channel *ᵥ m) j - (∑ k, P.channel j k) * a := by rw [P.row_sum_channel, one_mul]
      _ = _ := by
        rw [Matrix.mulVec, dotProduct, sum_mul, ← sum_sub_distrib,
          sum_eq_single_of_mem i (mem_univ _)]
        · ring
        · intro k _ ne
          rw [others k ne, sub_self]
  exact mul_right_cancel₀ (sub_ne_zero.mpr diff) (by rw [← eq, ← eq, hv])

/-- The decision table actually determines the hit itself in every positive case. -/
theorem hit_eq_of_decision_budget (m : Fin n → ℝ) (lo : ∀ k, -1 < m k) (hi : ∀ k, m k < 1)
    (i j : Fin n) (t r : ℕ) (hr : 2 ≤ r) (ok : DecisionBudget m i j t r)
    (Q R : Routing (Fin n) p) (data : LawAgree Q R m lo hi t r) : Q.hit j i = R.hit j i := by
  unfold DecisionBudget at ok
  split_ifs at ok with ex big
  · obtain ⟨a, diff, others⟩ := ex
    exact hit_of_col i j (exceptional_column a i diff others (data.means ok (by omega)))
  · by_cases hj : m j = 0
    · have w := identifiesAt_four_three (p := p) m lo hi Q R (decrease data ok.1 (ok.2 hj))
      rw [Routing.ext w]
    have d : LawAgree Q R m lo hi 4 2 := decrease data ok.1 hr
    by_cases pos : R.channel j i = 0
    · by_cases pos' : Q.channel j i = 0
      · rw [Active.channel_entry_hit] at pos pos'
        rw [(mul_eq_zero.mp pos).resolve_right (R.channel_diag_pos i).ne',
          (mul_eq_zero.mp pos').resolve_right (Q.channel_diag_pos i).ne']
      exact (visible_hit (Q := R) (R := Q) (m := m) (lo := lo) (hi := hi)
        (fun l ok x ↦ (d l ok x).symm) hj i pos').symm
    exact visible_hit d hj i pos
  · have d : LawAgree Q R m lo hi 3 2 := decrease data ok hr
    by_cases z : m i = 0
    · have few : #{k | m k = 0} ≤ 2 :=
        Nat.le_of_lt_succ (lt_of_not_ge fun h ↦ big ⟨z, h⟩)
      rw [Routing.ext (weight_eq_of_three_two Q R m lo hi few d)]
    exact hit_of_col i j (d.biased_column_eq i z)

end PolicyIdentification.Hetero
