module

public import PolicyIdentification.ChannelOpenness
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Feasibility of two-scale channel perturbations

`eventually_ray_channel` covers directions with zero off-diagonal entries
when the next coefficient is positive there. An exact inverse expansion
controls the sign at both scales.
-/

@[expose] public section
noncomputable section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Routing

open Matrix Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
variable {D : Type*} [TopologicalSpace D] {x : D}

private theorem inverse_step (t z : ℝ) (A V J : Matrix ι ι ℝ)
    (left : A * (1 + (t ^ 2 * z) • (V + t • J)) = 1) :
    let W := V + t • J
    A = 1 - (t ^ 2 * z) • (A * W) ∧
    A * W = V + t • (J - (t * z) • (A * W * W)) := by
  intro W
  have eq : A = 1 - (t ^ 2 * z) • (A * W) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at left
    exact eq_sub_iff_add_eq.mpr left
  refine ⟨eq, ?_⟩
  calc
    _ = (1 - (t ^ 2 * z) • (A * W)) * W := by rw [← eq]
    _ = _ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, smul_sub, smul_smul,
        sq, mul_assoc t t, ← add_sub_assoc]

private theorem eventually_positive {a : ℝ} {f t : D → ℝ}
    (ct : ContinuousAt t x) (zt : t x = 0) (cf : ContinuousAt f x)
    (pos : 0 < a ∨ a = 0 ∧ 0 < f x) :
    ∀ᶠ y in 𝓝 x, 0 < t y → 0 < a + t y * f y := by
  rcases pos with ha | ⟨rfl, hf⟩
  · have h : ContinuousAt (fun y ↦ a + t y * f y) x := continuousAt_const.add (ct.mul cf)
    have e : ∀ᶠ y in 𝓝 x, 0 < a + t y * f y :=
      continuousAt_const.eventually_lt h (by simpa only [zt, zero_mul, add_zero] using ha)
    exact e.mono fun _ h _ ↦ h
  · filter_upwards [continuousAt_const.eventually_lt cf hf] with y hy ht
    rw [zero_add]
    exact mul_pos ht hy

/-- In `I + t² z (V + t J)`, each off-diagonal entry of `V` is positive or
vanishes with positive next coefficient. For small positive parameters
the inverse sign and diagonal constraints hold at any positive call cap. -/
theorem eventually_ray_channel (hp : 0 < p) (hp' : p < 1) {t z : D → ℝ}
    (ct : ContinuousAt t x) (cz : ContinuousAt z x) (zt : t x = 0)
    (V : Matrix ι ι ℝ) {J : D → Matrix ι ι ℝ} (cj : ContinuousAt J x)
    (pos : ∀ i j, i ≠ j → 0 < V i j ∨ V i j = 0 ∧ 0 < J x i j)
    {U : Set (Matrix ι ι ℝ)} (near : U ∈ 𝓝 1) :
    ∀ᶠ y in 𝓝 x, 0 < t y → 0 < z y →
      let B := 1 + (t y ^ 2 * z y) • (V + t y • J y)
      B *ᵥ (1 : ι → ℝ) = 1 → B ∈ U ∧ ∃ Q : Routing ι p, Q.channel = B := by
  let W := fun y ↦ V + t y • J y
  let B := fun y ↦ 1 + (t y ^ 2 * z y) • W y
  let A := fun y ↦ (B y)⁻¹
  have cw : ContinuousAt W x := continuousAt_const.add (ct.smul cj)
  have cb : ContinuousAt B x := continuousAt_const.add (((ct.pow 2).mul cz).smul cw)
  have bx : B x = 1 := by simp [B, zt]
  have ax : A x = 1 := by simp [A, bx]
  have det : (B x).det ≠ 0 := by simp [bx]
  have ca : ContinuousAt A x := by
    have inv : ContinuousAt Inv.inv (B x) := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ det
    exact inv.comp cb
  let H := fun y ↦ J y - (t y * z y) • (A y * W y * W y)
  have ch : ContinuousAt H x := cj.sub ((ct.mul cz).smul ((ca.mul cw).mul cw))
  have hx : H x = J x := by simp [H, zt]
  have entry (i j) : ContinuousAt (fun y ↦ A y i j) x :=
    (continuous_id.matrix_elem i j).continuousAt.comp ca
  have diag : ∀ᶠ y in 𝓝 x, ∀ i, 0 < A y i i := by
    refine eventually_all.mpr fun i ↦ continuousAt_const.eventually_lt (entry i i) ?_
    simp [ax]
  have cap : ∀ᶠ y in 𝓝 x, ∀ i, (1 - p) * A y i i < 1 := by
    refine eventually_all.mpr fun i ↦
      (continuousAt_const.mul (entry i i)).eventually_lt continuousAt_const ?_
    simpa [ax] using hp
  have off : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → 0 < t y → 0 < V i j + t y * H y i j := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases ne : i = j
    · exact Eventually.of_forall fun _ h ↦ (h ne).elim
    have co : ContinuousAt (fun y ↦ H y i j) x :=
      (continuous_id.matrix_elem i j).continuousAt.comp ch
    exact (eventually_positive ct zt co (a := V i j) (by rw [hx]; exact pos i j ne)).mono
      fun _ h _ ↦ h
  have unit : ∀ᶠ y in 𝓝 x, (B y).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.comp cb).eventually_ne det
  have inside : ∀ᶠ y in 𝓝 x, B y ∈ U := cb.eventually (by rwa [bx])
  filter_upwards [inside, unit, diag, cap, off] with y hy hu hd hc ho ht hz _ rows
  have left : A y * B y = 1 := Matrix.nonsing_inv_mul _ hu.isUnit
  obtain ⟨eq, corr⟩ := inverse_step (t y) (z y) (A y) V (J y) left
  refine ⟨hy, exists_channel_of_inverse hp' (B y) (A y) left rows hd (fun i ↦ (hc i).le) ?_⟩
  intro i j ne
  rw [eq, corr, Matrix.sub_apply, Matrix.one_apply_ne ne, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sub_nonpos]
  exact (mul_pos (mul_pos (pow_pos ht 2) hz) (ho i j ne ht)).le

end PolicyIdentification.Routing
