module

public import PolicyIdentification.ChannelOpenness

/-!
# Rank-one lines of stopping channels on three labels

Positive channel determinants exclude a weighted reflection.
On a rank-one line, averaging channels also preserves feasibility.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Routing

open Matrix Finset
open scoped BigOperators

variable {p : ℝ}

/-- Each inverse row sums to one. -/
theorem inv_rows (Q : Routing (Fin 3) p) (i : Fin 3) :
    ∑ j, Q.channel⁻¹ i j = 1 := by
  have eq : Q.channel⁻¹ *ᵥ (1 : Fin 3 → ℝ) = 1 := by
    calc
      _ = Q.channel⁻¹ *ᵥ (Q.channel *ᵥ 1) := by rw [Q.channel_mul_one]
      _ = 1 := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
          Q.channel_unit), Matrix.one_mulVec]
  simpa [mulVec, dotProduct] using congrFun eq i

/-- Off-diagonal entries of the inverse channel are nonpositive. -/
theorem inv_channel_off (Q : Routing (Fin 3) p) (i j : Fin 3) (ne : i ≠ j) :
    Q.channel⁻¹ i j ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (Q.stop_pos i)
  rw [Q.inverse_entry, Matrix.one_apply_ne ne]
  exact sub_nonpos.mpr (Q.nonneg i j)

/-- The inverse diagonal is the reciprocal stopping mass. -/
theorem inv_channel_diag (Q : Routing (Fin 3) p) (i : Fin 3) :
    Q.channel⁻¹ i i = (Q.stop i)⁻¹ := by
  have h := Q.inverse_entry i i
  rw [Matrix.one_apply_eq, Q.loopless, sub_zero] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

/-- A three-label stopping channel preserves orientation. -/
theorem det_channel_pos (Q : Routing (Fin 3) p) : 0 < Q.channel.det := by
  let A := Q.channel⁻¹
  have row := Q.inv_rows
  simp only [Fin.sum_univ_three] at row
  have h (i j : Fin 3) (ne : i ≠ j) : 0 ≤ -A i j := neg_nonneg.mpr (Q.inv_channel_off i j ne)
  have aux (a b c d e f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
      0 < (1+a+b)*(1+c+d)*(1+e+f) - (1+a+b)*d*f - a*c*(1+e+f)
        - a*d*e - b*c*f - b*(1+c+d)*e := by
    ring_nf
    positivity
  have pos : 0 < A.det := by
    have a : A 0 0 = 1 - A 0 1 - A 0 2 := by dsimp [A]; linarith [row 0]
    have b : A 1 1 = 1 - A 1 0 - A 1 2 := by dsimp [A]; linarith [row 1]
    have c : A 2 2 = 1 - A 2 0 - A 2 1 := by dsimp [A]; linarith [row 2]
    rw [det_fin_three, a, b, c]
    linarith only [aux _ _ _ _ _ _ (h 0 1 (by decide)) (h 0 2 (by decide))
      (h 1 0 (by decide)) (h 1 2 (by decide)) (h 2 0 (by decide)) (h 2 1 (by decide))]
  dsimp only [A] at pos
  rwa [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_pos] at pos

/-- A rank-one reflection reverses orientation, so its right action cannot
take a stopping channel to another stopping channel at any call budget. -/
theorem channel_reflection_ne (Q R : Routing (Fin 3) p) (z w : Fin 3 → ℝ)
    (nz : z ⬝ᵥ w ≠ 0) :
    Q.channel * (1 - (2 / (z ⬝ᵥ w)) • vecMulVec w z) ≠ R.channel := by
  have det (t : ℝ) : (1 - t • vecMulVec w z).det = 1 - t * (z ⬝ᵥ w) := by
    simp only [det_fin_three, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, dotProduct, Fin.sum_univ_three]
    norm_num
    ring
  intro eq
  have h := congrArg Matrix.det eq
  rw [Matrix.det_mul, det, div_mul_cancel₀ _ nz] at h
  linarith [Q.det_channel_pos, R.det_channel_pos]

/-- The diagonal of the inverse is bounded by the reciprocal unused budget. -/
theorem inv_channel_bound (Q : Routing (Fin 3) p) (i : Fin 3) :
    (1 - p) * Q.channel⁻¹ i i ≤ 1 := by
  rw [Q.inv_channel_diag, ← div_eq_mul_inv, div_le_iff₀ (Q.stop_pos i), one_mul]
  exact sub_le_sub_left (Q.budget i) 1

private theorem channel_adjugate (Q : Routing (Fin 3) p) :
    Q.channel.det • Q.channel⁻¹ = Q.channel.adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_inv_smul₀ Q.det_channel_pos.ne']

-- Both identities use affinity along the same rank-one line. Each cofactor
-- only needs the two-dimensional determinant formula.
private theorem midpoint_inverse (Q R : Routing (Fin 3) p) (d z : Fin 3 → ℝ)
    (shift : Q.channel - R.channel = vecMulVec d z) :
    let B := (1 / 2 : ℝ) • (Q.channel + R.channel)
    0 < B.det ∧ B⁻¹ = (Q.channel.det + R.channel.det)⁻¹ •
      (Q.channel.det • Q.channel⁻¹ + R.channel.det • R.channel⁻¹) := by
  intro B
  have eq := sub_eq_iff_eq_add.mp shift
  have det : B.det = (Q.channel.det + R.channel.det) / 2 := by
    simp only [B, eq, det_fin_three, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply, vecMulVec_apply]
    ring
  have adj : B.adjugate = (1 / 2 : ℝ) • (Q.channel.adjugate + R.channel.adjugate) := by
    ext i j
    simp only [B, eq, adjugate_fin_succ_eq_det_submatrix, det_fin_two, submatrix_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, vecMulVec_apply]
    ring
  have pos := add_pos Q.det_channel_pos R.det_channel_pos
  refine ⟨det.symm ▸ half_pos pos, ?_⟩
  rw [Matrix.inv_def, Ring.inverse_eq_inv', det, adj, smul_smul, channel_adjugate,
    channel_adjugate]
  congr 1
  field_simp

/-- Along a rank-one line the channel midpoint remains feasible. Its inverse is
the average of the endpoint inverses weighted by their positive determinants. -/
theorem exists_channel_midpoint (Q R : Routing (Fin 3) p) (d z : Fin 3 → ℝ)
    (shift : Q.channel - R.channel = vecMulVec d z) :
    ∃ M : Routing (Fin 3) p,
      M.channel = (1 / 2 : ℝ) • (Q.channel + R.channel) ∧
      M.channel⁻¹ = (Q.channel.det + R.channel.det)⁻¹ •
        (Q.channel.det • Q.channel⁻¹ + R.channel.det • R.channel⁻¹) := by
  let B := (1 / 2 : ℝ) • (Q.channel + R.channel)
  obtain ⟨pos, avg⟩ := midpoint_inverse Q R d z shift
  change 0 < B.det at pos
  change B⁻¹ = _ at avg
  have entry (i j) : B⁻¹ i j =
      (Q.channel.det * Q.channel⁻¹ i j + R.channel.det * R.channel⁻¹ i j) /
        (Q.channel.det + R.channel.det) := by
    rw [avg, div_eq_inv_mul]
    rfl
  have q := Q.det_channel_pos
  have r := R.det_channel_pos
  have rows : B *ᵥ (1 : Fin 3 → ℝ) = 1 := by
    simp only [B, Matrix.smul_mulVec, Matrix.add_mulVec, Q.channel_mul_one, R.channel_mul_one]
    funext i
    norm_num
  obtain ⟨M, hM⟩ := exists_channel_of_inverse Q.subcritical B B⁻¹
    (Matrix.nonsing_inv_mul _ pos.ne'.isUnit) rows (by
      intro i
      rw [entry, Q.inv_channel_diag, R.inv_channel_diag]
      have a := Q.stop_pos i
      have b := R.stop_pos i
      positivity) (by
      intro i
      rw [entry, ← mul_div_assoc, div_le_iff₀ (add_pos q r)]
      linarith only [mul_le_mul_of_nonneg_left (Q.inv_channel_bound i) q.le,
        mul_le_mul_of_nonneg_left (R.inv_channel_bound i) r.le]) (by
      intro i j ne
      rw [entry]
      exact div_nonpos_of_nonpos_of_nonneg (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos q.le (Q.inv_channel_off i j ne))
        (mul_nonpos_of_nonneg_of_nonpos r.le (R.inv_channel_off i j ne))) (add_pos q r).le)
  exact ⟨M, hM, by rw [hM, avg]⟩

end PolicyIdentification.Routing
