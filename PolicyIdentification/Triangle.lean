module

public import PolicyIdentification.Histogram
public import Mathlib.Tactic.LinearCombination

/-!
# Two orientations of an embedded copying triangle
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification

open Matrix Finset
open scoped BigOperators

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Triangle

/-- The two cyclic orders on the three active labels. -/
def next (b : Bool) (x : Fin 3) := if b then x - 1 else x + 1

private theorem no_loop : ∀ b x, next b x ≠ x := by decide

private theorem cycle : ∀ b x, next b (next b (next b x)) = x := by decide

/-- Embed a directed triangle at arbitrary labels. Every other player stops immediately. -/
def route (u : Fin 3 ⊕ κ ≃ ι) {a p : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) (hp : p < 1)
    (b : Bool) : Routing ι p where
  weight i j := match u.symm i with
    | .inl x => if j = u (.inl (next b x)) then a else 0
    | .inr _ => 0
  nonneg i j := by cases u.symm i <;> simp_all [apply_ite]
  loopless i := by
    obtain ⟨x, rfl⟩ := u.surjective i
    cases x with
    | inl x => simp [Ne.symm (no_loop b x)]
    | inr _ => simp
  budget i := by
    cases u.symm i <;> simp_all [ha.trans hap]
  subcritical := hp

variable (u : Fin 3 ⊕ κ ≃ ι) {a p : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) (hp : p < 1)
local notation "Q[" b "]" => route u ha hap hp b

/-- A general endpoint reward covers both signed observations and individual columns. -/
private theorem reward_step (b : Bool) (v : ι → ℝ) (i : ι) :
    (Q[b].channel *ᵥ v) i = Q[b].stop i * v i +
      ∑ j, Q[b].weight i j * (Q[b].channel *ᵥ v) j := by
  conv_lhs => rw [(Q[b]).channel_eq, add_mulVec, ← mulVec_mulVec, Pi.add_apply, mulVec_diagonal]
  rfl

/-- An active root can stop locally or move one step around its oriented cycle. -/
theorem active_step (b : Bool) (v : ι → ℝ) (x : Fin 3) :
    (Q[b].channel *ᵥ v) (u (.inl x)) = (1-a) * v (u (.inl x)) +
      a * (Q[b].channel *ᵥ v) (u (.inl (next b x))) := by
  conv_lhs => rw [reward_step]
  simp [Routing.stop, route, ite_mul]

/-- A root outside the triangle receives only its own endpoint reward. -/
theorem isolated_reward (b : Bool) (v : ι → ℝ) (z : κ) :
    (Q[b].channel *ᵥ v) (u (.inr z)) = v (u (.inr z)) := by
  rw [reward_step]
  simp [Routing.stop, route]

/-- Three successive copy steps return to the starting label. -/
noncomputable def reward (a : ℝ) (b : Bool) (v : Fin 3 → ℝ) (x : Fin 3) :=
  (v x + a * v (next b x) + a^2 * v (next b (next b x))) / (1+a+a^2)

/-- Closed form for the expected endpoint reward from each triangle vertex. -/
theorem active_reward (b : Bool) (v : ι → ℝ) (x : Fin 3) :
    (Q[b].channel *ᵥ v) (u (.inl x)) = reward a b (fun j ↦ v (u (.inl j))) x := by
  have h₀ := active_step u ha hap hp b v x
  have h₁ := active_step u ha hap hp b v (next b x)
  have h₂ := active_step u ha hap hp b v (next b (next b x))
  rw [cycle] at h₂
  unfold reward
  apply (eq_div_iff (by positivity : 1+a+a^2 ≠ 0)).mpr
  apply mul_left_cancel₀ (show 1-a ≠ 0 by linarith)
  linear_combination h₀ + a * h₁ + a^2 * h₂

/-- A positive copying rate gives different labelled edges in the two orientations. -/
theorem different (ha' : 0 < a) : Q[false].weight ≠ Q[true].weight := by
  intro h
  have hh := congrArg (fun M : Matrix ι ι ℝ ↦ M (u (.inl 0)) (u (.inl 1))) h
  simp [route, next, show (0 - 1 : Fin 3) = 2 by decide] at hh
  linarith

end Triangle

end PolicyIdentification
