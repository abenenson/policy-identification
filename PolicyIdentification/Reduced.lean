module

public import PolicyIdentification.Runs

/-! # Identification using pairs and quartets with a repeated label

Diagonal fourth-cumulant slices have common labelled eigenvectors. Opposite strict
column maxima force every intertwining matrix entry between distinct labels to vanish.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Execution

open Matrix Finset
open scoped BigOperators

variable {n : ℕ} {p : ℝ} (Q R : Routing (Fin n) p)

/-- A diagonal change of source coordinates is fixed by the unit row sums. -/
theorem weight_eq_of_diagonal_change (O : Matrix (Fin n) (Fin n) ℝ)
    (prod : Q.channel * O = R.channel) (off : ∀ h k, h ≠ k → O h k = 0) :
    Q.weight = R.weight := by
  have ones : O *ᵥ (1 : Fin n → ℝ) = 1 := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr Q.channel_unit)
    change Q.channel *ᵥ (O *ᵥ _) = Q.channel *ᵥ _
    rw [Matrix.mulVec_mulVec, prod, Q.channel_mul_one, R.channel_mul_one]
  have identity : O = 1 := by
    ext h k
    by_cases eq : h = k
    · subst k
      have row := congrFun ones h
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one] at row
      rw [sum_eq_single h (fun x _ hx ↦ off h x hx.symm) (by simp)] at row
      simpa using row
    · simp [off h k eq, Matrix.one_apply_ne eq]
  apply Q.weight_eq_of_channel_eq
  simpa only [identity, mul_one] using prod

/-- One signed product expectation per pair and per repeated mixed quartet suffices. -/
theorem weight_eq_of_repeated_moments
    (pairs : ∀ i j : Fin n, moment Q.channel ![i,j] = moment R.channel ![i,j])
    (quartets : ∀ i k l : Fin n, ¬(i = k ∧ i = l) →
      moment Q.channel ![i,i,k,l] = moment R.channel ![i,i,k,l]) :
    Q.weight = R.weight := by
  let B := Q.channel
  let C := R.channel
  have hg : probeGram B = probeGram C := by
    ext i j
    simpa [B,C,moment,Fin.prod_univ_succ,mean_pair] using pairs i j
  have slices (i : Fin n) : fourth B i i = fourth C i i := by
    apply diagonal_slice_eq Q.channel_unit R.channel_unit hg
    intro k l h
    have m : moment B ![i,i,k,l] = moment C ![i,i,k,l] := quartets i k l h
    simp [moment,Fin.prod_univ_succ,← mul_assoc,mean_four,hg] at m
    linarith
  let O := B⁻¹ * C
  have prod : B * O = C :=
    Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.channel_unit)
  have intertwine (i : Fin n) :
      diagonal (fun h ↦ B i h * B i h) * O = O * diagonal (fun k ↦ C i k * C i k) := by
    apply Q.channel_unit.mul_left_cancel
    change B * (_ * O) = B * (O * _)
    rw [← Matrix.mul_assoc, ← slice_action B Q.channel_unit, Matrix.mul_assoc, prod,
      slices, hg, slice_action C R.channel_unit, ← Matrix.mul_assoc, prod]
  have off (h k : Fin n) (hk : h ≠ k) : O h k = 0 := by
    by_contra nonzero
    have same (i : Fin n) : B i h = C i k := by
      have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M h k) (intertwine i)
      simp only [diagonal_mul, mul_diagonal] at e
      have eq : B i h * B i h = C i k * C i k := by
        apply mul_right_cancel₀ nonzero
        simpa only [mul_comm (O h k)] using e
      exact (mul_self_inj_of_nonneg (Q.channel_nonneg ..) (R.channel_nonneg ..)).mp eq
    have hb : B k h < B h h := Q.channel_lt_diag hk.symm
    have hc : C h k < C k k := R.channel_lt_diag hk
    linarith [same h, same k]
  exact weight_eq_of_diagonal_change Q R O prod off

/-- Only pair laws and mixed quartets with a repeated label are required. -/
theorem weight_eq_of_repeated_quartets
    (pairs : ∀ i j : Fin n, ∀ bits, episode Q ![i,j] bits = episode R ![i,j] bits)
    (quartets : ∀ i k l : Fin n, ¬(i = k ∧ i = l) → ∀ bits,
      episode Q ![i,i,k,l] bits = episode R ![i,i,k,l] bits) :
    Q.weight = R.weight := by
  have observed {m : ℕ} (L : Fin m → Fin n) (h : ∀ bits, episode Q L bits = episode R L bits) :
      moment Q.channel L = moment R.channel L := by
    simp only [episode_eq_jointMass] at h
    simp only [moment_eq_signed_sum, h]
  exact weight_eq_of_repeated_moments Q R (fun i j ↦ observed _ (pairs i j))
    (fun i k l h ↦ observed _ (quartets i k l h))

end PolicyIdentification.Execution
