module

public import PolicyIdentification.Moments
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Completing the unobserved fourth moments

Contract the scaled fourth tensor with the inverse covariance. For a diagonal
slice, the three-per-label budget leaves only one missing entry in that equation.
-/

@[expose] public section
namespace PolicyIdentification

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def slice (B : Matrix ι ι ℝ) (i j : ι) : Matrix ι ι ℝ :=
  Matrix.of (fourth B i j)

private theorem slice_factor (B : Matrix ι ι ℝ) (i j : ι) :
    slice B i j = B * diagonal (fun h ↦ B i h * B j h) * B.transpose := by
  ext k l
  simp only [slice, Matrix.of_apply, fourth, Matrix.mul_apply, Matrix.transpose_apply,
    diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro h _
  ring

/-- Contracting the positive fourth tensor against inverse covariance recovers covariance. -/
theorem fourth_trace (B : Matrix ι ι ℝ) (hu : IsUnit B) (i j : ι) :
    ((of (fourth B i j)) * (probeGram B)⁻¹).trace = probeGram B i j := by
  change (slice B i j * (probeGram B)⁻¹).trace = _
  have ht := (Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.isUnit_transpose B).mpr hu)
  have hb := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [slice_factor, probeGram, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ ht]
  rw [Matrix.trace_mul_cycle', Matrix.nonsing_inv_mul_cancel_left _ _ hb, Matrix.trace_diagonal]
  rfl

private theorem inverse_gram_diag_pos (B : Matrix ι ι ℝ) (hu : IsUnit B) (i : ι) :
    0 < (probeGram B)⁻¹ i i := by
  have hp : (probeGram B).PosDef := by
    simpa [probeGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self B (Matrix.vecMul_injective_iff_isUnit.mpr hu)
  exact hp.inv.diag_pos

/-- Completing a diagonal slice requires only its mixed entries and the pair matrix. -/
theorem diagonal_slice_eq {B C : Matrix ι ι ℝ} (hb : IsUnit B) (hc : IsUnit C)
    (hg : probeGram B = probeGram C) (i : ι)
    (off : ∀ k l, ¬(i = k ∧ i = l) → fourth B i i k l = fourth C i i k l) :
    fourth B i i = fourth C i i := by
  funext k l
  by_cases h : i = k ∧ i = l
  · obtain ⟨rfl, rfl⟩ := h
    let d := fourth B i i i i - fourth C i i i i
    have hs : of (fourth B i i) - of (fourth C i i) = single i i d := by
      ext k l
      simp only [Matrix.sub_apply, of_apply, single_apply]
      split_ifs with heq
      · obtain ⟨rfl, rfl⟩ := heq
        rfl
      · rw [off k l (by simpa using heq), sub_self]
    have htrace := congrArg (fun M : Matrix ι ι ℝ ↦ (M * (probeGram C)⁻¹).trace) hs
    simp only [sub_mul, trace_sub, ← hg, fourth_trace B hb] at htrace
    rw [hg, fourth_trace C hc, sub_self, trace_single_mul, smul_eq_mul] at htrace
    have hd : d = 0 := (mul_eq_zero.mp htrace.symm).resolve_right
      (inverse_gram_diag_pos C hc i).ne'
    exact sub_eq_zero.mp hd
  · exact off k l h

/-- An observable slice times inverse covariance has the channel columns as eigenvectors. -/
theorem slice_action (B : Matrix ι ι ℝ) (hb : IsUnit B) (i : ι) :
    (of (fourth B i i) * (probeGram B)⁻¹) * B = B * diagonal (fun k ↦ B i k * B i k) := by
  change (slice B i i * _ ) * B = _
  have ht := (Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.isUnit_transpose B).mpr hb)
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hb
  rw [slice_factor, probeGram, Matrix.mul_inv_rev]
  simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_nonsing_inv _ ht]

/-- Agreement of accessible lists fixes the entire positive scaled fourth cumulant. -/
theorem Agree.fourth_eq {B C : Matrix ι ι ℝ} (hb : IsUnit B) (hc : IsUnit C)
    {t r : ℕ} (h : Agree B C t r) (ht : 4 ≤ t) (hr : 3 ≤ r) : fourth B = fourth C := by
  funext i j k l
  by_cases hall : i = j ∧ i = k ∧ i = l
  · obtain ⟨rfl, rfl, rfl⟩ := hall
    have hs := diagonal_slice_eq hb hc (h.gram_eq (by omega) (by omega)) i
      (fun k l bad ↦ h.fourth_off ht hr (by simpa using bad))
    exact congrFun (congrFun hs i) i
  · exact h.fourth_off ht hr hall

end PolicyIdentification
