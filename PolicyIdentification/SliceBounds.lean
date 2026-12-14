module

public import PolicyIdentification.Completion

/-!
# Bounds for repeated fourth slices

`fourth_slice_factor` expresses a repeated slice in terms of the squared entries of one row.
`abs_column_gram_diag_sub_one_le` bounds the error in each squared column length.
`abs_missing_mul_inv_col_sq_le` uses both results to control one missing slice entry.
-/

@[expose] public section
namespace PolicyIdentification

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Factor a repeated fourth slice of an invertible real matrix. -/
theorem fourth_slice_factor (B : Matrix ι ι ℝ) (hb : IsUnit B) (v : ι) :
    Matrix.of (fourth B v v) =
      B * Matrix.diagonal (fun h ↦ B v h ^ 2) * B.transpose := by
  have hg : IsUnit (probeGram B) :=
    IsUnit.mul hb ((Matrix.isUnit_transpose B).mpr hb)
  simp only [pow_two]
  rw [← slice_action B hb v, Matrix.mul_assoc _ B B.transpose]
  exact (Matrix.nonsing_inv_mul_cancel_right (probeGram B) (Matrix.of (fourth B v v))
    ((Matrix.isUnit_iff_isUnit_det _).mp hg)).symm

/-- Bound the squared-length error of one column by the row Gram errors. -/
theorem abs_column_gram_diag_sub_one_le (O : Matrix ι ι ℝ) {ε : ℝ}
    (hA : ∀ i j, |(O * O.transpose - 1) i j| ≤ ε) (k : ι) :
    |(O.transpose * O - 1) k k| ≤ (Fintype.card ι : ℝ) * ε := by
  let H := O.transpose * O - 1
  let A := O * O.transpose - 1
  have ht : (H * H.transpose).trace = (A * A.transpose).trace := by
    have h₂ := Matrix.trace_mul_pow_comm O.transpose O 2
    simp only [pow_two] at h₂
    simp only [H, A, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, h₂,
      Matrix.trace_mul_comm O.transpose O]
  have he : 0 ≤ ε := (abs_nonneg _).trans (hA k k)
  change |H k k| ≤ _
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Nat.cast_nonneg _) he)
  calc
    H k k ^ 2 ≤ ∑ j, H k j ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ H k j ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    _ ≤ ∑ i, ∑ j, H i j ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ ∑ j, H i j ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    _ = ∑ i, ∑ j, A i j ^ 2 := by
      simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply, pow_two] using ht
    _ ≤ ∑ _i : ι, ∑ _j : ι, ε ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        sq_le_sq.mpr ((hA i j).trans (le_abs_self ε))
    _ = ((Fintype.card ι : ℝ) * ε) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_pow, pow_two (Fintype.card ι : ℝ), mul_assoc]

/-- Bound the missing coefficient by the pair, relative Gram and known slice errors.
The split isolates the entry at `(v, v)`. Only the diagonal of the transformed
remainder `E` needs an error bound. -/
theorem abs_missing_mul_inv_col_sq_le
    (B C : Matrix ι ι ℝ) (hb : IsUnit B) (hc : IsUnit C) (v : ι)
    {E : Matrix ι ι ℝ} {a δ ε η : ℝ}
    (hsplit : Matrix.of (fourth B v v) - Matrix.of (fourth C v v) =
      E + Matrix.single v v a)
    (hpair : |probeGram B v v - probeGram C v v| ≤ δ)
    (hmass : probeGram C v v ≤ 1)
    (hA : ∀ i j, |((B⁻¹ * C) * (B⁻¹ * C).transpose - 1) i j| ≤ ε)
    (hF : ∀ r, |(B⁻¹ * E * (B⁻¹).transpose) r r| ≤ η) :
    |a| * (∑ r, (B⁻¹) r v ^ 2) ≤ δ + (Fintype.card ι : ℝ) * (ε + η) := by
  let X := B⁻¹
  let O := X * C
  let D (M : Matrix ι ι ℝ) := Matrix.diagonal (fun k ↦ M v k ^ 2)
  let H := O.transpose * O - 1
  let F := X * E * X.transpose
  have hD (M : Matrix ι ι ℝ) : (D M).trace = probeGram M v v := by
    simp only [D, Matrix.trace_diagonal, probeGram, Matrix.mul_apply, Matrix.transpose_apply,
      pow_two]
  have hconj (M : Matrix ι ι ℝ) (hm : IsUnit M) :
      X * Matrix.of (fourth M v v) * X.transpose = (X * M) * D M * (X * M).transpose := by
    rw [fourth_slice_factor M hm, Matrix.transpose_mul]
    simp only [D, Matrix.mul_assoc]
  -- Cycling the trace puts the squared length of column v next to the missing coefficient.
  have ht : a * (∑ r, X r v ^ 2) =
      (probeGram B v v - probeGram C v v) - (H * D C).trace - F.trace := by
    have hXB : X * B = 1 := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hb)
    have h := congrArg (fun M ↦ (X * M * X.transpose).trace) hsplit
    rw [Matrix.mul_sub, Matrix.sub_mul, hconj B hb, hconj C hc, hXB, Matrix.one_mul,
      Matrix.transpose_one, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_mul_cycle O] at h
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
      Matrix.trace_mul_cycle X (Matrix.single v v a), Matrix.trace_mul_comm _ (Matrix.single v v a),
      Matrix.trace_single_mul, smul_eq_mul, Matrix.mul_apply] at h
    simp only [Matrix.transpose_apply, ← pow_two] at h
    unfold H
    rw [← hD B, ← hD C, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      sub_sub_sub_cancel_right, eq_sub_iff_add_eq']
    exact h.symm
  -- The weights are the squared entries of row v of C and sum to at most one.
  have hH : |(H * D C).trace| ≤ (Fintype.card ι : ℝ) * ε := by
    have he : 0 ≤ ε := (abs_nonneg _).trans (hA v v)
    simp only [D, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k, (Fintype.card ι : ℝ) * ε * C v k ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg (C v k))]
        exact mul_le_mul_of_nonneg_right (abs_column_gram_diag_sub_one_le O hA k) (sq_nonneg _)
      _ ≤ (Fintype.card ι : ℝ) * ε := by
        rw [← Finset.mul_sum, ← Matrix.trace_diagonal, hD C]
        exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) he) hmass
  have htrace : |F.trace| ≤ (Fintype.card ι : ℝ) * η := by
    refine (Finset.abs_sum_le_sum_abs F.diag Finset.univ).trans ?_
    calc
      _ ≤ ∑ _ : ι, η := Finset.sum_le_sum fun r _ ↦ hF r
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    |a| * (∑ r, X r v ^ 2) = |a * (∑ r, X r v ^ 2)| := by
      rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun r _ ↦ sq_nonneg (X r v))]
    _ ≤ δ + (Fintype.card ι : ℝ) * ε + (Fintype.card ι : ℝ) * η := by
      rw [ht]
      exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hpair hH)) htrace)
    _ = _ := by rw [mul_add, add_assoc]

end PolicyIdentification
