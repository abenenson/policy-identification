module

public import PolicyIdentification.FourSmooth
public import PolicyIdentification.ChannelRays

/-!
# Feasible perturbations in any neighborhood of the identity

`eventually_feasible` works after any relabeling and for either sign of
the displacement. The two channels are distinct near zero whenever
the parameters are positive.
-/

@[expose] public section
noncomputable section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Hetero.Four

open Matrix Filter Finset
open scoped Topology BigOperators

local notation "P" => partner
local notation "K" => across
local notation "L" => other

variable {m : Fin 4 → ℝ} {h : Fin 4 → ℝ} {p : ℝ}

/-- Two external scales together with the implicit coordinates. -/
abbrev Parameters := (ℝ × ℝ) × Controls

/-- The proposed channel, transferred from sorted labels via `e`. -/
def proposal (m h : Fin 4 → ℝ) (e : Fin 4 ≃ Fin 4) (c : ℝ) (s : Parameters) :=
  (ray (s.1.1 ^ 2 * s.1.2) (c * s.1.1 ^ 2) (center m h s.1.1 s.2)
    (displacement m s.1.1 s.2.2.1 s.2.1)).submatrix e e

theorem proposal_rows (m h : Fin 4 → ℝ) (e : Fin 4 ≃ Fin 4) (c : ℝ) (s : Parameters) :
    proposal m h e c s *ᵥ (1 : Fin 4 → ℝ) = 1 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, proposal, submatrix_apply, Pi.one_apply, mul_one]
  rw [e.sum_comp (fun j ↦ ray _ _ _ _ (e i) j)]
  simp only [ray, Matrix.of_apply, center, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ,
    ite_true]
  rw [show ∑ j, base m h (e i) j = 0 from sum_balance _ _,
    show ∑ j, velocity m (target m h s.2) (e i) j = 0 from sum_balance _ _,
    show ∑ j, displacement m s.1.1 s.2.2.1 s.2.1 (e i) j = 0 from sum_balance _ _]
  ring

private def nextTerm (m h : Fin 4 → ℝ) (e : Fin 4 ≃ Fin 4) (c : ℝ) (s : Parameters) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ velocity m (target m h s.2) (e i) (e j) +
    s.1.1 * c * displacement m s.1.1 s.2.2.1 s.2.1 (e i) (e j)

private theorem nextTerm_continuous (m h : Fin 4 → ℝ) (e : Fin 4 ≃ Fin 4) (c : ℝ) :
    Continuous (nextTerm m h e c) := by
  have v := (smooth_speed m h).continuous
  have d := (smooth_displacement m).continuous
  apply continuous_matrix
  intro i j
  simp only [nextTerm, of_apply]
  exact (continuous_pi_iff.mp (continuous_pi_iff.mp v (e i)) (e j)).add
    ((continuous_fst.fst.mul continuous_const).mul
      (continuous_pi_iff.mp (continuous_pi_iff.mp d (e i)) (e j)))

private theorem proposal_eq (m h : Fin 4 → ℝ) (e : Fin 4 ≃ Fin 4) (c : ℝ) (s : Parameters) :
    proposal m h e c s = 1 + (s.1.1 ^ 2 * s.1.2) •
      ((Matrix.of (base m h)).submatrix e e + s.1.1 • nextTerm m h e c s) := by
  ext i j
  simp only [proposal, submatrix_apply, ray, of_apply, center, nextTerm, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, e.injective.eq_iff]
  ring

/-- Every prescribed positive budget and every neighborhood of the
identity contain the proposed channel for sufficiently small parameters
with both external scales positive. -/
theorem eventually_feasible (hm : Ordered m) (hh : ∀ i, 0 < h i)
    (hp : 0 < p) (hp' : p < 1) (e : Fin 4 ≃ Fin 4) (c : ℝ)
    {U : Set (Matrix (Fin 4) (Fin 4) ℝ)} (near : U ∈ 𝓝 1) :
    ∀ᶠ s in 𝓝 (0 : Parameters), 0 < s.1.1 → 0 < s.1.2 →
      proposal m h e c s ∈ U ∧ ∃ Q : Routing (Fin 4) p, Q.channel = proposal m h e c s := by
  let V := (Matrix.of (base m h)).submatrix e e
  have pos (i j) (ij : i ≠ j) :
      0 < V i j ∨ V i j = 0 ∧ 0 < nextTerm m h e c 0 i j := by
    simp only [V, Matrix.submatrix_apply, of_apply, nextTerm, Prod.fst_zero, Prod.snd_zero,
      target_zero, zero_mul, add_zero]
    rcases cases_four (e j) (e i) with eq | eq | eq | eq
    · exact (e.injective.ne ij eq).elim
    · rw [eq, base_partner]
      exact Or.inr ⟨rfl, velocity_partner_pos hm _⟩
    · rw [eq, base_across]
      exact Or.inl (mul_pos (hh _) (abs_pos.mpr (edge_ne hm (across_ne_self _))))
    · rw [eq, base_other]
      exact Or.inl (mul_pos (hh _) (abs_pos.mpr (edge_ne hm (other_ne_self _))))
  have ok := Routing.eventually_ray_channel hp hp' (x := (0 : Parameters))
    continuous_fst.fst.continuousAt continuous_fst.snd.continuousAt rfl V
    (nextTerm_continuous m h e c).continuousAt pos near
  filter_upwards [ok] with s hs ht hz
  rw [proposal_eq]
  apply hs ht hz
  rw [← proposal_eq]
  exact proposal_rows m h e c s

/-- A nonzero cross entry distinguishes the two proposed matrices. -/
theorem eventually_different (hm : Ordered m) (h : Fin 4 → ℝ) (e : Fin 4 ≃ Fin 4) :
    ∀ᶠ s in 𝓝 (0 : Parameters), 0 < s.1.1 → 0 < s.1.2 →
      proposal m h e 1 s ≠ proposal m h e (-1) s := by
  let a : Fin 4 := 0
  let f (s : Parameters) := displacement m s.1.1 s.2.2.1 s.2.1 (K a) a
  have cf : Continuous f := continuous_pi_iff.mp
    (continuous_pi_iff.mp (smooth_displacement m).continuous (K a)) a
  have nz : f 0 ≠ 0 := by
    simp only [f, displacement, Prod.fst_zero, balance_apply _ (across_ne_self a),
      weighted_zero, basis_across, sub_zero, mul_one]
    exact div_ne_zero (edge_ne hm (across_ne_self a)) (hm.pos a).ne'
  filter_upwards [cf.continuousAt.eventually_ne nz] with s hs ht hz eq
  have bad := congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ ↦ B (e.symm (K a)) (e.symm a)) eq
  simp only [proposal, Matrix.submatrix_apply, Equiv.apply_symm_apply, ray, Matrix.of_apply] at bad
  apply mul_ne_zero (by positivity : (2 : ℝ) * s.1.1 ^ 4 * s.1.2 ≠ 0) hs
  dsimp only [f]
  linear_combination bad

end PolicyIdentification.Hetero.Four
