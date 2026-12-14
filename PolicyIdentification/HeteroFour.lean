module

public import PolicyIdentification.HeteroThree
public import PolicyIdentification.TwoRunFailure

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Second-order failure on four or more labels

`second_order_counterexample` constructs a pair for each prescribed product law.
`four_or_more_tie_iff` gives the exact cutoff when there is a tie and at most two
labels are fair.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Hetero

open Matrix Finset Filter
open scoped Topology BigOperators

variable {n : ℕ} {p : ℝ}

-- Two independent vectors in the common kernel give a nonzero skew matrix
-- on their plane. The rank bound also covers a constant mean vector.
private theorem skew_plane (hn : 4 ≤ n) (m : Fin n → ℝ) :
    ∃ K : Matrix (Fin n) (Fin n) ℝ, K ≠ 0 ∧ K + Kᵀ = 0 ∧
      K *ᵥ (1 : Fin n → ℝ) = 0 ∧ K *ᵥ m = 0 := by
  let F : Matrix (Fin 2) (Fin n) ℝ := Matrix.of ![1, m]
  let U := LinearMap.ker F.mulVecLin
  have dim : 2 ≤ Module.finrank ℝ U := by
    have h := F.mulVecLin.finrank_range_add_finrank_ker
    have le := (LinearMap.range F.mulVecLin).finrank_le
    rw [Module.finrank_pi, Fintype.card_fin] at h le
    unfold U
    omega
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank dim
  let x := (v 0).val
  let y := (v 1).val
  let K := vecMulVec x y - vecMulVec y x
  have killed (z : Fin n → ℝ) (hx : z ⬝ᵥ x = 0) (hy : z ⬝ᵥ y = 0) : K *ᵥ z = 0 := by
    rw [show K = vecMulVec x y - vecMulVec y x from rfl, Matrix.sub_mulVec,
      vecMulVec_mulVec, vecMulVec_mulVec, dotProduct_comm y z, dotProduct_comm x z, hx, hy]
    simp
  have kernel (i : Fin 2) : F *ᵥ (v i).val = 0 := (v i).property
  refine ⟨K, ?_, ?_, killed _ (congrFun (kernel 0) 0) (congrFun (kernel 1) 0),
    killed _ (congrFun (kernel 0) 1) (congrFun (kernel 1) 1)⟩
  · intro zero
    have pair : LinearIndependent ℝ ![v 0, v 1] := by
      have e : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
      rwa [e]
    apply hv.ne_zero 0
    apply Subtype.ext
    funext i
    have eq : y i • v 0 = x i • v 1 := by
      apply Subtype.ext
      funext j
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) zero
      exact (sub_eq_zero.mp h).symm
    exact (pair.eq_zero_of_pair' eq).2
  · dsimp only [K]
    rw [Matrix.transpose_sub, transpose_vecMulVec, transpose_vecMulVec]
    abel

/-- For every product law with four or more labels and every `0 < p < 1`,
two different routings agree on all lists of length at most two, repeats included.
Opposite perturbations on a plane preserve both means and covariances. -/
theorem second_order_counterexample (hn : 4 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (m : Fin n → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) :
    ∃ Q R : Routing (Fin n) p, Q.weight ≠ R.weight ∧ LawAgree Q R m lo hi 2 2 := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let v (_ : Fin n) : ℝ := (n : ℝ)⁻¹
  have total : ∑ j, v j = 1 := by simp [v, nsmul_eq_mul, hn0.ne']
  obtain ⟨B, unit, rows, _, near⟩ := Routing.exists_interior_mixture hp' v
    (fun _ ↦ inv_pos.mpr hn0) total (half_pos hp) (half_lt_self hp)
  obtain ⟨K, ne, skew, ones, centers⟩ := skew_plane hn m
  let L := diagonal (fun h ↦ 1 - m h ^ 2)
  let V := B * L * K
  have vnz : V ≠ 0 := by
    intro h
    apply ne
    apply (isUnit_mul_variance unit m lo hi).mul_left_cancel
    rwa [Matrix.mul_zero]
  have one : V *ᵥ (1 : Fin n → ℝ) = 0 := by
    simp only [V, ← Matrix.mulVec_mulVec, ones, Matrix.mulVec_zero]
  have vm : V *ᵥ m = 0 := by
    simp only [V, ← Matrix.mulVec_mulVec, centers, Matrix.mulVec_zero]
  obtain ⟨t, Q, R, _, diff, hQ, hR⟩ := Routing.exists_opposite_channels rows near V vnz one
  have hv : Q.channel *ᵥ m = R.channel *ᵥ m := by
    simp only [hQ, hR, Matrix.add_mulVec, Matrix.smul_mulVec, vm, smul_zero]
  have shift : Q.channel - R.channel = (Q.channel + R.channel) * L * (t • K) := by
    have sum : Q.channel + R.channel = B + B := by rw [hQ, hR, neg_smul]; abel
    rw [sum, Matrix.mul_smul, Matrix.add_mul, Matrix.add_mul, smul_add, hQ, hR, neg_smul]
    dsimp only [V]
    abel
  have hg : covMatrix Q.channel m = covMatrix R.channel m := by
    have h := covMatrix_sub_add_self Q.channel R.channel (t • K) m shift
    have sk : t • K + (t • K)ᵀ = 0 := by
      rw [Matrix.transpose_smul, ← smul_add, skew, smul_zero]
    dsimp only at h
    rw [sk, Matrix.mul_zero, Matrix.zero_mul] at h
    ext i j
    simpa only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, add_self_eq_zero,
      sub_eq_zero] using congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) h
  exact ⟨Q, R, diff, fun l ok x ↦ two_two_of_moments m lo hi Q R hv hg l ok.1 x⟩

/-- With four or more labels, a tie and at most two fair coordinates, the exact
cutoff is three runs with two uses of a label, for every `0 < p < 1`. -/
theorem four_or_more_tie_iff (hn : 4 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (m : Fin n → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    (fair : #{i | m i = 0} ≤ 2) (tie : ∃ i j, i ≠ j ∧ m i = m j) (t r : ℕ) :
    IdentifiesAt p m lo hi t r ↔ 3 ≤ t ∧ 2 ≤ r := by
  constructor
  · intro id
    constructor
    · by_contra! low
      obtain ⟨Q, R, diff, data⟩ := second_order_counterexample hn hp hp' m lo hi
      apply diff
      apply id Q R
      intro k l ok
      have hk : k ≤ 2 := ok.1.trans (by omega)
      exact data l ⟨hk, fun i ↦ (card_filter_le ..).trans (by simpa using hk)⟩
    · by_contra! low
      obtain ⟨Q, R, diff, data⟩ := tie_counterexample hp hp' m lo hi tie
      exact diff (id Q R (data (Or.inr (by omega))))
  · rintro ⟨ht, hr⟩
    have upper : IdentifiesAt p m lo hi 3 2 :=
      fun Q R data ↦ weight_eq_of_three_two Q R m lo hi fair data
    exact upper.mono ht hr

end PolicyIdentification.Hetero
