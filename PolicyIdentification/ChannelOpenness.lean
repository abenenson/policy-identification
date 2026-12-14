module

public import PolicyIdentification.Routing
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Local realization of stopping channels

`Routing.eventually_exists_channel_eq` gives strict inverse bounds under which each
nearby matrix of row sums one is the channel of a routing with the same budget.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Routing

open Matrix Finset Filter
open scoped Topology BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Normalize each inverse row to diagonal one. Its complement is the loopless
routing and the normalizing factors are the stopping masses. This includes
channels on the boundary of the feasible set. -/
theorem exists_channel_of_inverse (hp : p < 1) (B A : Matrix ι ι ℝ) (left : A * B = 1)
    (rows : B *ᵥ (1 : ι → ℝ) = 1) (pos : ∀ i, 0 < A i i)
    (cap : ∀ i, (1 - p) * A i i ≤ 1) (off : ∀ i j, i ≠ j → A i j ≤ 0) :
    ∃ Q : Routing ι p, Q.channel = B := by
  let D := diagonal fun i ↦ (A i i)⁻¹
  let W := 1 - D * A
  have diag (i) : W i i = 0 := by
    simp [W, D, Matrix.diagonal_mul, (pos i).ne']
  have nonneg (i j) : 0 ≤ W i j := by
    by_cases ne : i = j
    · rw [ne, diag]
    simp only [W, D, Matrix.sub_apply, Matrix.one_apply_ne ne, Matrix.diagonal_mul]
    exact sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (pos i)).le (off i j ne))
  have arows : A *ᵥ (1 : ι → ℝ) = 1 := by
    calc
      _ = A *ᵥ (B *ᵥ 1) := by rw [rows]
      _ = 1 := by rw [Matrix.mulVec_mulVec, left, Matrix.one_mulVec]
  have sum (i) : ∑ j, W i j = 1 - (A i i)⁻¹ := by
    have h : W *ᵥ (1 : ι → ℝ) = 1 - D *ᵥ 1 := by
      rw [show W = 1 - D * A from rfl, Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, arows]
    have e := congrFun h i
    rw [Pi.sub_apply, Matrix.mulVec_diagonal] at e
    simpa [Matrix.mulVec, dotProduct] using e
  have budget (i) : ∑ j, W i j ≤ p := by
    rw [sum]
    have h := (le_div_iff₀ (pos i)).mpr (cap i)
    rw [one_div] at h
    linarith
  let Q : Routing ι p := ⟨W, nonneg, diag, budget, hp⟩
  have stop : Q.stop = fun i ↦ (A i i)⁻¹ := by
    funext i
    change 1 - ∑ j, W i j = _
    rw [sum, sub_sub_cancel]
  have eq : (1 - Q.weight) * B = diagonal Q.stop := by
    change (1 - W) * B = _
    rw [stop, show 1 - W = D * A from sub_sub_cancel .., Matrix.mul_assoc, left, Matrix.mul_one]
  refine ⟨Q, ?_⟩
  rw [Routing.channel, ← eq, Matrix.nonsing_inv_mul_cancel_left _ _ Q.resolvent_det]

/-- Strict inequalities on the inverse guarantee that every nearby matrix with
row sums one is itself a stopping channel at the same budget. -/
theorem eventually_exists_channel_eq (hp : p < 1) (B A : Matrix ι ι ℝ) (left : A * B = 1)
    (pos : ∀ i, 0 < A i i) (cap : ∀ i, (1 - p) * A i i < 1)
    (off : ∀ i j, i ≠ j → A i j < 0) :
    ∀ᶠ C in 𝓝 B, C *ᵥ (1 : ι → ℝ) = 1 → ∃ Q : Routing ι p, Q.channel = C := by
  have det := (Matrix.isUnit_det_of_left_inverse left).ne_zero
  have inv : ContinuousAt Inv.inv B := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ det
  have entry (i j) : ContinuousAt (fun C : Matrix ι ι ℝ ↦ C⁻¹ i j) B :=
    ((continuous_id.matrix_elem i j).continuousAt.comp inv)
  have unit : ∀ᶠ C in 𝓝 B, C.det ≠ 0 :=
    continuous_id.matrix_det.continuousAt.eventually_ne det
  have eq := Matrix.inv_eq_left_inv left
  have diag : ∀ᶠ C in 𝓝 B, ∀ i, 0 < C⁻¹ i i := by
    refine eventually_all.mpr fun i ↦ continuousAt_const.eventually_lt (entry i i) ?_
    simpa only [eq] using pos i
  have bound : ∀ᶠ C in 𝓝 B, ∀ i, (1 - p) * C⁻¹ i i < 1 := by
    refine eventually_all.mpr fun i ↦
      (continuousAt_const.mul (entry i i)).eventually_lt continuousAt_const ?_
    simpa only [Pi.mul_apply, eq] using cap i
  have neg : ∀ᶠ C in 𝓝 B, ∀ i j, i ≠ j → C⁻¹ i j < 0 := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases ne : i = j
    · exact Eventually.of_forall fun _ h ↦ (h ne).elim
    have h : ∀ᶠ C in 𝓝 B, C⁻¹ i j < 0 := by
      refine (entry i j).eventually_lt continuousAt_const ?_
      simpa only [eq] using off i j ne
    exact h.mono fun _ lt _ ↦ lt
  filter_upwards [unit, diag, bound, neg] with C hc hd hb hn rows
  exact exists_channel_of_inverse hp C C⁻¹ (Matrix.nonsing_inv_mul C hc.isUnit) rows hd
    (fun i ↦ (hb i).le) (fun i j ne ↦ (hn i j ne).le)

/-- Mix the identity with a common strictly positive row, at a rate strictly
inside the call budget. Every nearby matrix with row sums one is realizable. -/
theorem exists_interior_mixture (hp : p < 1) (v : ι → ℝ) (hv : ∀ j, 0 < v j)
    (total : ∑ j, v j = 1) {q : ℝ} (q0 : 0 < q) (qp : q < p) :
    ∃ B : Matrix ι ι ℝ, IsUnit B ∧ B *ᵥ (1 : ι → ℝ) = 1 ∧
      (∀ (x : ι → ℝ) j, (B *ᵥ x) j = (1 - q) * x j + q * ∑ h, v h * x h) ∧
      ∀ᶠ C in 𝓝 B, C *ᵥ (1 : ι → ℝ) = 1 → ∃ Q : Routing ι p, Q.channel = C := by
  have q1 := sub_pos.mpr (qp.trans hp)
  let D := vecMulVec (1 : ι → ℝ) v
  let B := (1 - q) • (1 : Matrix ι ι ℝ) + q • D
  let A := (1 - q)⁻¹ • (1 - q • D)
  have sq : D * D = D := by
    simp only [D, vecMulVec_mul_vecMulVec, dotProduct, Pi.one_apply, mul_one, total, one_smul]
  have fixed : D * B = D := by
    rw [show B = (1 - q) • 1 + q • D from rfl, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_one, Matrix.mul_smul, sq, ← add_smul, sub_add_cancel, one_smul]
  have left : A * B = 1 := by
    dsimp only [A]
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, fixed]
    dsimp only [B]
    rw [add_sub_cancel_right, inv_smul_smul₀ q1.ne']
  have applyB (x : ι → ℝ) (j) :
      (B *ᵥ x) j = (1 - q) * x j + q * ∑ h, v h * x h := by
    simp only [B, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [D, Matrix.mulVec, dotProduct]
  have rows : B *ᵥ (1 : ι → ℝ) = 1 := by
    funext j
    simp [applyB, total]
  have entry (j k) : A j k = ((if j = k then 1 else 0) - q * v k) / (1 - q) := by
    simp [A, D, Matrix.one_apply, div_eq_inv_mul]
  have unit : IsUnit B :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse left)
  refine ⟨B, unit, rows, applyB, eventually_exists_channel_eq hp B A left ?_ ?_ ?_⟩
  · intro j
    rw [entry, ite_eq_left rfl]
    have le : v j ≤ 1 := total ▸ single_le_sum (f := v) (fun k _ ↦ (hv k).le) (mem_univ j)
    exact div_pos (by nlinarith) q1
  · intro j
    rw [entry, ite_eq_left rfl, ← mul_div_assoc, div_lt_iff₀ q1]
    linarith [mul_pos (sub_pos.mpr hp) (mul_pos q0 (hv j))]
  · intro j k ne
    rw [entry, ite_eq_right ne]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (mul_pos q0 (hv k))) q1

/-- Any nonzero displacement with zero row sums gives two distinct routings
on opposite sides of a channel in the relative interior. -/
theorem exists_opposite_channels {B : Matrix ι ι ℝ} (rows : B *ᵥ (1 : ι → ℝ) = 1)
    (near : ∀ᶠ C in 𝓝 B, C *ᵥ (1 : ι → ℝ) = 1 → ∃ Q : Routing ι p, Q.channel = C)
    (V : Matrix ι ι ℝ) (vnz : V ≠ 0) (zero : V *ᵥ (1 : ι → ℝ) = 0) :
    ∃ (t : ℝ) (Q R : Routing ι p), 0 < t ∧ Q.weight ≠ R.weight ∧
      Q.channel = B + t • V ∧ R.channel = B + (-t) • V := by
  let C (t : ℝ) := B + t • V
  have one (t) : C t *ᵥ (1 : ι → ℝ) = 1 := by
    simp only [C, Matrix.add_mulVec, Matrix.smul_mulVec, rows, zero, smul_zero, add_zero]
  have cont : Continuous C := by unfold C; fun_prop
  have plus : Tendsto C (𝓝 0) (𝓝 B) := by
    simpa [C] using cont.tendsto 0
  have minus : Tendsto (fun t ↦ C (-t)) (𝓝 0) (𝓝 B) := by
    simpa [C, Function.comp_def] using (cont.comp continuous_neg).tendsto 0
  have small := (plus.eventually near).and (minus.eventually near)
  obtain ⟨t, ⟨a, c⟩, ht⟩ := ((small.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi 0)).exists
  change 0 < t at ht
  obtain ⟨Q, hQ⟩ := a (one t)
  obtain ⟨R, hR⟩ := c (one (-t))
  refine ⟨t, Q, R, ht, ?_, hQ, hR⟩
  intro same
  have eq : B + t • V = B + (-t) • V := by
    change C t = C (-t)
    rw [← hQ, ← hR, Routing.ext same]
  apply smul_ne_zero (show t - -t ≠ 0 by linarith) vnz
  rw [sub_smul, add_left_cancel eq, sub_self]

end PolicyIdentification.Routing
