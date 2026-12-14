module

public import PolicyIdentification.HeteroPair

/-!
# Three labels with nonconstant sign means

`identifiesAt_two_two_of_nonconstant` recovers the routing from the full second moments.
`three_tie_iff` gives the sharp cutoff when two means coincide.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Hetero

open Matrix Finset
open scoped BigOperators

variable {n : ℕ} {p : ℝ}

/-- Multiplying columns by the sign variances preserves invertibility. -/
theorem isUnit_mul_variance {B : Matrix (Fin n) (Fin n) ℝ} (hb : IsUnit B) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) :
    IsUnit (B * diagonal (fun h ↦ 1 - m h ^ 2)) := by
  refine hb.mul (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ ?_))
  have pos : 0 < 1 - m i ^ 2 := by
    nlinarith [mul_pos (by linarith [lo i] : 0 < 1 + m i) (sub_pos.mpr (hi i))]
  exact pos.ne'.isUnit

/-- Polarization in coordinates given by the variance-weighted sum of two channels.
Only the symmetric part of the displacement contributes to the covariance difference. -/
theorem covMatrix_sub_add_self (B C K : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℝ)
    (shift : B - C = (B + C) * diagonal (fun h ↦ 1 - m h ^ 2) * K) :
    let X := (B + C) * diagonal (fun h ↦ 1 - m h ^ 2)
    (covMatrix B m - covMatrix C m) + (covMatrix B m - covMatrix C m) =
      X * (K + Kᵀ) * Xᵀ := by
  intro X
  change B - C = X * K at shift
  calc
    _ = (B - C) * Xᵀ + X * (B - C)ᵀ := by
      simp only [X, covMatrix, Matrix.transpose_mul, Matrix.diagonal_transpose,
        Matrix.transpose_add, Matrix.transpose_sub, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    _ = _ := by
      rw [shift, Matrix.transpose_mul X K, Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]

-- Dividing the difference by the variance-weighted sum gives a skew matrix
-- that annihilates both the constant and the prescribed mean vector.
private theorem skew_difference (Q R : Routing (Fin n) p) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    (hv : Q.channel *ᵥ m = R.channel *ᵥ m) (hg : covMatrix Q.channel m = covMatrix R.channel m) :
    ∃ K : Matrix (Fin n) (Fin n) ℝ, K + Kᵀ = 0 ∧ K *ᵥ (1 : Fin n → ℝ) = 0 ∧
      K *ᵥ m = 0 ∧ (K = 0 → Q.weight = R.weight) := by
  let X := (Q.channel + R.channel) * diagonal (fun h ↦ 1 - m h ^ 2)
  have unit : IsUnit X := isUnit_mul_variance (Q.isUnit_channel_add R) m lo hi
  let K := X⁻¹ * (Q.channel - R.channel)
  have shift : Q.channel - R.channel = X * K :=
    (Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp unit)).symm
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · have h := covMatrix_sub_add_self Q.channel R.channel K m shift
    apply unit.mul_left_cancel
    apply ((Matrix.isUnit_transpose X).mpr unit).mul_right_cancel
    rw [Matrix.mul_zero, Matrix.zero_mul]
    simpa only [hg, sub_self, add_zero] using h.symm
  · simp only [K, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Q.channel_mul_one,
      R.channel_mul_one, sub_self, Matrix.mulVec_zero]
  · simp only [K, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, hv, sub_self, Matrix.mulVec_zero]
  · intro h
    rw [h, Matrix.mul_zero] at shift
    exact Q.weight_eq_of_channel_eq (sub_eq_zero.mp shift)

-- A skew matrix of order three annihilating the constants has just one free
-- entry. If that entry is nonzero its kernel consists of constant vectors.
private theorem skew_zero (m : Fin 3 → ℝ) (nc : ∃ i j, m i ≠ m j)
    (K : Matrix (Fin 3) (Fin 3) ℝ) (skew : K + Kᵀ = 0)
    (rows : K *ᵥ (1 : Fin 3 → ℝ) = 0) (centers : K *ᵥ m = 0) : K = 0 := by
  have flip (i j) : K i j + K j i = 0 :=
    congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A i j) skew
  have diag (i) : K i i = 0 := by linarith [flip i i]
  have row (i) : K i 0 + K i 1 + K i 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun rows i
  have z : K 0 1 = 0 := by
    by_contra nz
    have h0 := congrFun centers 0
    have h1 := congrFun centers 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply,
      diag, zero_mul, zero_add, add_zero] at h0 h1
    rw [show K 0 2 = -K 0 1 by linarith [row 0, diag 0]] at h0
    rw [show K 1 0 = -K 0 1 by linarith [flip 0 1],
      show K 1 2 = K 0 1 by linarith [row 1, diag 1, flip 0 1]] at h1
    have all (i : Fin 3) : m i = m 2 := by
      apply mul_left_cancel₀ nz
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> linarith
    obtain ⟨i, j, ne⟩ := nc
    exact ne ((all i).trans (all j).symm)
  ext i j
  have cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rw [Matrix.zero_apply]
  rcases cases i with rfl | rfl | rfl <;> rcases cases j with rfl | rfl | rfl <;>
    linarith [diag 0, diag 1, diag 2, row 0, row 1, flip 0 1, flip 0 2, flip 1 2]

/-- Three nonconstant sign means and all two-run laws identify the routing. -/
theorem identifiesAt_two_two_of_nonconstant (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    (nc : ∃ i j, m i ≠ m j) : IdentifiesAt p m lo hi 2 2 := by
  intro Q R data
  obtain ⟨K, skew, rows, centers, recover⟩ := skew_difference Q R m lo hi
    (data.means (by decide) (by decide)) (data.covMatrix_eq le_rfl le_rfl)
  exact recover (skew_zero m nc K skew rows centers)

/-- On three labels, a tie in a nonconstant vector makes both two-run caps sharp. -/
theorem three_tie_iff (hp : 0 < p) (hp' : p < 1) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (nc : ∃ i j, m i ≠ m j)
    (tie : ∃ i j, i ≠ j ∧ m i = m j) (t r : ℕ) :
    IdentifiesAt p m lo hi t r ↔ 2 ≤ t ∧ 2 ≤ r := by
  constructor
  · intro id
    by_contra! low
    obtain ⟨Q, R, diff, data⟩ := tie_counterexample hp hp' m lo hi tie
    exact diff (id Q R (data (by omega)))
  · rintro ⟨ht, hr⟩
    exact (identifiesAt_two_two_of_nonconstant m lo hi nc).mono ht hr

end PolicyIdentification.Hetero
