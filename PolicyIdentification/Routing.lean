module

public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Absorbing copy networks

The linear channel of a loopless copy network is the resolvent of its routing matrix
times the diagonal matrix of fallback probabilities.
-/

@[expose] public section
namespace PolicyIdentification

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Each invocation either copies a successor or returns its own installed sign. -/
protected structure Routing (ι : Type*) [Fintype ι] (p : ℝ) where
  weight : Matrix ι ι ℝ
  nonneg : ∀ i j, 0 ≤ weight i j
  loopless : ∀ i, weight i i = 0
  budget : ∀ i, ∑ j, weight i j ≤ p
  subcritical : p < 1

open PolicyIdentification (Routing)

namespace Routing

/-- Routing weights determine the structure, since every other field is a proof. -/
@[ext] theorem ext {ι : Type*} [Fintype ι] {p : ℝ} {Q R : Routing ι p}
    (h : Q.weight = R.weight) : Q = R := by cases Q; cases R; congr

variable (Q : Routing ι p)

/-- Probability of returning the local sign on entry. -/
noncomputable def stop (i : ι) : ℝ := 1 - ∑ j, Q.weight i j

/-- The matrix taking installed signs to conditional root means. -/
noncomputable def channel : Matrix ι ι ℝ :=
  (1 - Q.weight)⁻¹ * diagonal Q.stop

omit [DecidableEq ι] in
/-- Strict contraction leaves positive fallback probability at every label. -/
theorem stop_pos (i : ι) : 0 < Q.stop i := sub_pos.mpr ((Q.budget i).trans_lt Q.subcritical)

/-- Strict row contraction makes the resolvent nonsingular. -/
theorem resolvent_det : IsUnit (1 - Q.weight).det := by
  apply isUnit_iff_ne_zero.mpr
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have off (j : ι) (hj : j ∈ Finset.univ.erase i) :
      ‖(1 - Q.weight) i j‖ = Q.weight i j := by
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [Matrix.sub_apply, Matrix.one_apply_ne hij, Real.norm_eq_abs, abs_of_nonneg (Q.nonneg i j)]
  rw [Finset.sum_congr rfl off, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  simpa [Matrix.sub_apply, Q.loopless] using ((Q.budget i).trans_lt Q.subcritical)

/-- Resolving the first call gives the stopping law at all endpoints. -/
theorem channel_eq : Q.channel = diagonal Q.stop + Q.weight * Q.channel := by
  have h : (1 - Q.weight) * Q.channel = diagonal Q.stop :=
    Matrix.mul_nonsing_inv_cancel_left _ _ Q.resolvent_det
  rwa [sub_mul, one_mul, sub_eq_iff_eq_add] at h

/-- Entrywise first-step balance for a specified root and stopping label. -/
theorem channel_entry (i h : ι) :
    Q.channel i h = (if i = h then Q.stop i else 0) + ∑ j, Q.weight i j * Q.channel j h :=
  congrArg (fun A : Matrix ι ι ℝ ↦ A i h) Q.channel_eq

/-- No stopping probability is negative, by the minimum principle for a killed chain. -/
theorem channel_nonneg (i h : ι) : 0 ≤ Q.channel i h := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨k, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun j ↦ Q.channel j h) Finset.univ_nonempty
  by_contra! hi
  have hk : Q.channel k h < 0 := lt_of_le_of_lt (hmin i (Finset.mem_univ _)) hi
  have hsum : (∑ j, Q.weight k j) * Q.channel k h ≤ ∑ j, Q.weight k j * Q.channel j h := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hmin j (Finset.mem_univ _)) (Q.nonneg k j)
  have hlt := mul_lt_mul_of_neg_right ((Q.budget k).trans_lt Q.subcritical) hk
  have hstop : 0 ≤ (if k = h then Q.stop k else 0) := by split <;> positivity [Q.stop_pos k]
  linarith [Q.channel_entry k h]

/-- Each player can return its own installed bit with positive probability. -/
theorem channel_diag_pos (h : ι) : 0 < Q.channel h h := by
  rw [Q.channel_entry h h, ite_eq_left rfl]
  exact add_pos_of_pos_of_nonneg (Q.stop_pos h) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Q.nonneg h j) (Q.channel_nonneg j h))

/-- The source label is the unique maximum in its own stopping column. -/
theorem channel_lt_diag {i h : ι} (hne : i ≠ h) : Q.channel i h < Q.channel h h := by
  have : Nonempty ι := ⟨h⟩
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ Q.channel j h) Finset.univ_nonempty
  have hk : 0 < Q.channel k h := (Q.channel_diag_pos h).trans_le (hmax h (Finset.mem_univ _))
  have bound (j : ι) (hne' : j ≠ h) : Q.channel j h < Q.channel k h := by
    rw [Q.channel_entry j h, ite_eq_right hne', zero_add]
    calc
      _ ≤ ∑ l, Q.weight j l * Q.channel k h := Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_left (hmax l (Finset.mem_univ _)) (Q.nonneg j l)
      _ = _ := (Finset.sum_mul ..).symm
      _ < 1 * Q.channel k h := mul_lt_mul_of_pos_right ((Q.budget j).trans_lt Q.subcritical) hk
      _ = _ := one_mul _
  have heq : k = h := by
    by_contra hh
    exact (lt_irrefl _ (bound k hh))
  exact heq ▸ bound i hne

/-- The stopping channel is invertible, including when some players are isolated. -/
theorem channel_unit : IsUnit Q.channel := by
  apply IsUnit.mul
  · exact Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr Q.resolvent_det)
  · exact Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (Q.stop_pos i).ne'.isUnit)

/-- A constant endpoint reward of one is preserved at every root. -/
theorem channel_mul_one : Q.channel *ᵥ (1 : ι → ℝ) = 1 := by
  have h : (1 - Q.weight) *ᵥ (1 : ι → ℝ) = diagonal Q.stop *ᵥ 1 := by
    funext i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal]
    simp [Matrix.mulVec, dotProduct, stop]
  rw [channel, ← mulVec_mulVec, ← h, mulVec_mulVec, nonsing_inv_mul _ Q.resolvent_det,
    one_mulVec]

/-- The endpoint masses in each row sum to one. -/
theorem row_sum_channel (i : ι) : ∑ j, Q.channel i j = 1 := by
  simpa [Matrix.mulVec, dotProduct] using congrFun Q.channel_mul_one i

/-- The inverse channel determines the fallback mass and all routing weights in its row. -/
theorem inverse_entry (i j : ι) :
    Q.stop i * Q.channel⁻¹ i j = (1 : Matrix ι ι ℝ) i j - Q.weight i j := by
  have h : (1 - Q.weight) * Q.channel = diagonal Q.stop :=
    Matrix.mul_nonsing_inv_cancel_left _ _ Q.resolvent_det
  have h' := congrArg (fun A : Matrix ι ι ℝ ↦ A * Q.channel⁻¹) h
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp
    Q.channel_unit)] at h'
  simpa [Matrix.diagonal_mul] using congrArg (fun A : Matrix ι ι ℝ ↦ A i j) h'.symm

/-- Identifying the labelled channel identifies the routing matrix. -/
theorem weight_eq_of_channel_eq {R : Routing ι p} (h : Q.channel = R.channel) :
    Q.weight = R.weight := by
  ext i j
  have hd := Q.inverse_entry i i
  have hd' := R.inverse_entry i i
  simp only [h, Q.loopless, R.loopless, Matrix.one_apply_eq, sub_zero] at hd hd'
  have hs : Q.stop i = R.stop i := by
    have hn : R.channel⁻¹ i i ≠ 0 := by intro hz; simp [hz] at hd'
    exact mul_right_cancel₀ hn (hd.trans hd'.symm)
  have hij := Q.inverse_entry i j
  rw [hs, h, R.inverse_entry] at hij
  linarith

open Finset in
/-- The sum of two stopping channels is invertible. Indeed, the sum of their
inverses has nonpositive off-diagonal entries and row sums two. -/
theorem isUnit_channel_add {n : ℕ} {p : ℝ} (Q R : Routing (Fin n) p) :
    IsUnit (Q.channel + R.channel) := by
  have inv (P : Routing (Fin n) p) : IsUnit P.channel.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp P.channel_unit
  have rows (P : Routing (Fin n) p) : P.channel⁻¹ *ᵥ (1 : Fin n → ℝ) = 1 := by
    calc
      _ = P.channel⁻¹ *ᵥ (P.channel *ᵥ 1) := by rw [P.channel_mul_one]
      _ = 1 := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (inv P), Matrix.one_mulVec]
  have off (P : Routing (Fin n) p) (i j) (ne : i ≠ j) : P.channel⁻¹ i j ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (P.stop_pos i)
    rw [P.inverse_entry, Matrix.one_apply_ne ne]
    exact sub_nonpos.mpr (P.nonneg i j)
  let A := Q.channel⁻¹ + R.channel⁻¹
  have unit : IsUnit A := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    have h : A *ᵥ (1 : Fin n → ℝ) = 1 + 1 := by
      simp only [A, Matrix.add_mulVec, rows]
    have total : ∑ j, A i j = 1 + 1 := by simpa [Matrix.mulVec, dotProduct] using congrFun h i
    have e (j) (hj : j ∈ univ.erase i) : ‖A i j‖ = -A i j := by
      have ne := (ne_of_mem_erase hj).symm
      rw [Real.norm_eq_abs]
      exact abs_of_nonpos (add_nonpos (off Q i j ne) (off R i j ne))
    rw [sum_congr rfl e, sum_neg_distrib, sum_erase_eq_sub (mem_univ i), total, Real.norm_eq_abs]
    linarith [le_abs_self (A i i)]
  have eq : Q.channel * A * R.channel = Q.channel + R.channel := by
    dsimp only [A]
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv _ (inv Q), Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (inv R), Matrix.mul_one, add_comm]
  rw [← eq]
  exact (Q.channel_unit.mul unit).mul R.channel_unit

end Routing
end PolicyIdentification
