module

public import PolicyIdentification.Identification

/-!
# Command replacement and its causal threshold
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification

open Matrix Finset
open scoped BigOperators

namespace Routing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (Q : Routing ι p)

/-- Replace the program at i by an immediate return. Its installed reward is supplied
separately so the command applies also to subsequent simulated invocations. -/
def replace (i : ι) : Routing ι p where
  weight j k := if j = i then 0 else Q.weight j k
  nonneg j k := by split <;> simp [Q.nonneg]
  loopless j := by simp [Q.loopless]
  budget j := by
    by_cases hj : j = i
    · simp [hj, le_trans (sum_nonneg fun k _ ↦ Q.nonneg i k) (Q.budget i)]
    · simpa [hj] using Q.budget j
  subcritical := Q.subcritical

/-- `Q.hit j i` is the probability that a chain starting at `j` ever enters `i`,
counting the starting root as an entry. It equals the probability of stopping at `i`
after replacing the program there by immediate return. -/
noncomputable def hit : Matrix ι ι ℝ := fun j i ↦ (Q.replace i).channel j i

private theorem reward_eq (v : ι → ℝ) : Q.channel *ᵥ v =
    diagonal Q.stop *ᵥ v + Q.weight *ᵥ (Q.channel *ᵥ v) := by
  conv_lhs => rw [Q.channel_eq, add_mulVec, ← mulVec_mulVec]

/-- The first-step equation uniquely determines the expected endpoint reward. -/
theorem reward_unique (v z : ι → ℝ) (hz : z = diagonal Q.stop *ᵥ v + Q.weight *ᵥ z) :
    Q.channel *ᵥ v = z := by
  have h : (1 - Q.weight) *ᵥ z = diagonal Q.stop *ᵥ v := by
    rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add]
    exact hz
  rw [channel, ← mulVec_mulVec, ← h, mulVec_mulVec, nonsing_inv_mul _ Q.resolvent_det,
    one_mulVec]

/-- Replacing a row with its own baseline continuation value preserves every root value. -/
theorem replace_baseline (i : ι) (v : ι → ℝ) :
    (Q.replace i).channel *ᵥ Function.update v i ((Q.channel *ᵥ v) i) = Q.channel *ᵥ v := by
  apply reward_unique
  funext j
  simp only [Pi.add_apply, mulVec_diagonal]
  by_cases hj : j = i
  · subst j
    simp [stop, replace, Matrix.mulVec, dotProduct]
  · have h := congrFun (Q.reward_eq v) j
    simp only [Pi.add_apply, mulVec_diagonal] at h
    simpa only [stop, Matrix.mulVec, dotProduct, replace, ite_eq_right hj, Function.update_of_ne hj]
      using h

/-- Changing the installed command alters the baseline value in proportion to H. -/
theorem replace_command (i j : ι) (v : ι → ℝ) (c : ℝ) :
    ((Q.replace i).channel *ᵥ Function.update v i c) j =
      (Q.channel *ᵥ v) j + Q.hit j i * (c - (Q.channel *ᵥ v) i) := by
  have h : Function.update v i c = Function.update v i ((Q.channel *ᵥ v) i) +
      Pi.single i (c - (Q.channel *ᵥ v) i) := by
    ext k
    by_cases hk : k = i <;> simp [hk, Function.update_of_ne, Pi.single_eq_of_ne]
  rw [h, Matrix.mulVec_add, Q.replace_baseline, Matrix.mulVec_single]
  rfl

/-- Each hitting column is scaled by its own diagonal stopping probability. -/
theorem channel_eq_hit_mul_diag : Q.channel = Q.hit * diagonal (fun i ↦ Q.channel i i) := by
  ext j i
  have h := Q.replace_command i j (Pi.single i 1) 0
  have hv : Function.update (Pi.single i 1 : ι → ℝ) i 0 = 0 := by
    ext k
    by_cases hk : k = i <;> simp [hk, Function.update_of_ne, Pi.single_eq_of_ne]
  rw [hv, Matrix.mulVec_zero, Matrix.mulVec_single_one] at h
  simp only [Pi.zero_apply, zero_sub, Matrix.col_apply, mul_neg] at h
  rw [Matrix.mul_diagonal]
  linarith

/-- The labelled matrix of hitting probabilities is invertible. -/
theorem hit_unit : IsUnit Q.hit := by
  have h := Q.channel_unit
  rw [Q.channel_eq_hit_mul_diag] at h
  exact ((Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_left h))

/-- The missing column scales are determined by the row sums of the stopping channel. -/
theorem recover_diagonal : (fun i ↦ Q.channel i i) = Q.hit⁻¹ *ᵥ (1 : ι → ℝ) := by
  have h := Q.channel_mul_one
  conv_lhs at h => rw [Q.channel_eq_hit_mul_diag, ← mulVec_mulVec]
  have hd : diagonal (fun i ↦ Q.channel i i) *ᵥ (1 : ι → ℝ) = fun i ↦ Q.channel i i := by
    ext i
    simp [mulVec_diagonal]
  rw [hd] at h
  rw [← h, mulVec_mulVec, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.hit_unit),
    one_mulVec]

/-- All hitting probabilities together determine every edge weight. -/
theorem weight_eq_of_hit_eq {R : Routing ι p} (h : Q.hit = R.hit) : Q.weight = R.weight := by
  apply Q.weight_eq_of_channel_eq
  calc
    Q.channel = Q.hit * diagonal (fun i ↦ Q.channel i i) := Q.channel_eq_hit_mul_diag
    _ = R.hit * diagonal (fun i ↦ R.channel i i) := by
      rw [Q.recover_diagonal, h, R.recover_diagonal]
    _ = R.channel := R.channel_eq_hit_mul_diag.symm

end Routing

end PolicyIdentification
