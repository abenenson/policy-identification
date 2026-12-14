module

public import PolicyIdentification.HiddenCommand
public import PolicyIdentification.Active.Rigidity

/-!
# Identification with heterogeneous sign means

For independent signs of known means, `weight_eq_of_three_two` identifies the routing
from three runs with at most two per label whenever at most two signs are fair.
The singleton means center the observations. The proof of `complete_slice`
uses `trace_slice` to recover the missing pure triples. Then `LawAgree.biased_column_eq`
identifies every biased column without a bound on the number of fair signs.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Hetero

open Matrix Finset
open scoped BigOperators

variable {n : ℕ} {p : ℝ}

/-- Moment of a centered sign of mean `m`. -/
noncomputable def atom (m : ℝ) (e : ℕ) : ℝ :=
  ∑ b : Bool, bitMass m b * (sign b - m) ^ e

/-- The first three centered moments and total mass for a single sign. -/
theorem atoms (m : ℝ) : atom m 0 = 1 ∧ atom m 1 = 0 ∧ atom m 2 = 1 - m ^ 2 ∧
    atom m 3 = -2 * m * (1 - m ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [atom, bitMass, sign] <;> ring

/-- Independent signs with a prescribed mean at each label. -/
noncomputable def law (m : Fin n → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) :
    HiddenLaw.Law n where
  mass s := ∏ i, bitMass (m i) (s i)
  nonneg s := by
    refine prod_nonneg fun i _ ↦ ?_
    cases s i <;> simp [bitMass, sign] <;> linarith [lo i, hi i]
  total := by
    have one (i : Fin n) : ∑ b, bitMass (m i) b = 1 := by
      simpa [atom] using (atoms (m i)).1
    rw [← Fintype.prod_sum (fun i b ↦ bitMass (m i) b)]
    simp only [one, prod_const_one]

/-- Every installation has positive mass when all sign means are interior. -/
theorem law_mass_pos (m : Fin n → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    (s : Fin n → Bool) : 0 < (law m lo hi).mass s := by
  change 0 < ∏ i, bitMass (m i) (s i)
  refine Finset.prod_pos fun i _ ↦ ?_
  cases s i <;> simp [bitMass, sign] <;> linarith [lo i, hi i]

/-- For any installation law and choice of centers, fresh returns recover the product of
centered conditional means in expectation, including when a root is repeated. -/
theorem observed (Q : Routing (Fin n) p) (w : HiddenLaw.Law n) (c : Fin n → ℝ)
    {k : ℕ} (l : Fin k → Fin n) :
    HiddenLaw.average w (fun s ↦ ∏ j, (mean Q.channel s (l j) - c (l j))) =
      ∑ x : Fin k → Bool, (∏ j, (sign (x j) - c (l j))) * HiddenLaw.episode Q w.mass l x := by
  have bit (v z : ℝ) : ∑ x : Bool, (sign x - z) * bitMass v x = v - z := by
    rw [Fintype.sum_bool]
    simp [bitMass, sign]
    ring
  simp only [HiddenLaw.average, HiddenLaw.episode, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [Execution.listReturns_eq_prod, ENNReal.toReal_prod, Execution.root_mass]
  simp_rw [mul_left_comm _ (w.mass s), ← prod_mul_distrib]
  rw [← mul_sum, ← Fintype.prod_sum (fun j x ↦
    (sign x - c (l j)) * bitMass (mean Q.channel s (l j)) x)]
  simp only [bit]

section Moments

variable (m : Fin n → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)

/-- Independence factors arbitrary centered monomials into single-sign moments. -/
theorem average_powers (e : Fin n → ℕ) :
    HiddenLaw.average (law m lo hi) (fun s ↦ ∏ i, (sign (s i) - m i) ^ e i) =
      ∏ i, atom (m i) (e i) := by
  simp only [HiddenLaw.average, law, ← prod_mul_distrib, atom, Fintype.prod_sum]

private def point (i h : Fin n) : ℕ := if i = h then 1 else 0

private theorem prod_point (s : Fin n → Bool) (i : Fin n) :
    (∏ h, (sign (s h) - m h) ^ point i h) = sign (s i) - m i := by
  simp [point, apply_ite]

private theorem raw_one (i : Fin n) :
    HiddenLaw.average (law m lo hi) (fun s ↦ sign (s i) - m i) = 0 := by
  have h := average_powers m lo hi (point i)
  simp only [prod_point] at h
  rw [h]
  apply prod_eq_zero (mem_univ i)
  simp [point, (atoms (m i)).2.1]

/-- Each installed sign has its prescribed mean. -/
theorem average_sign (i : Fin n) :
    HiddenLaw.average (law m lo hi) (fun s ↦ sign (s i)) = m i := by
  simpa [HiddenLaw.average, mul_sub, sum_sub_distrib, ← sum_mul, (law m lo hi).total,
    sub_eq_zero] using raw_one m lo hi i

/-- The product law realizes the prescribed means and has full support.
Use this as a single citation when specifying the installation law. For the
individual properties see `average_sign` and `law_mass_pos`. -/
theorem law_means_and_full_support :
    (∀ i, HiddenLaw.average (law m lo hi) (fun s ↦ sign (s i)) = m i) ∧
      ∀ s, 0 < (law m lo hi).mass s := by
  exact ⟨average_sign m lo hi, law_mass_pos m lo hi⟩

private theorem raw_pair (i j : Fin n) :
    HiddenLaw.average (law m lo hi) (fun s ↦ (sign (s i) - m i) * (sign (s j) - m j)) =
      if i = j then 1 - m i ^ 2 else 0 := by
  have h := average_powers m lo hi (fun k ↦ point i k + point j k)
  simp only [pow_add, prod_mul_distrib, prod_point] at h
  rw [h]
  by_cases ij : i = j
  · subst j
    rw [ite_eq_left rfl, prod_eq_single_of_mem i (mem_univ _)]
    · simp [point, (atoms (m i)).2.2.1]
    · intro k _ hk
      simp [point, hk.symm, (atoms (m k)).1]
  · rw [ite_eq_right ij]
    apply prod_eq_zero (mem_univ i)
    simp [point, Ne.symm ij, (atoms (m i)).2.1]

private theorem raw_three (i j k : Fin n) :
    HiddenLaw.average (law m lo hi) (fun s ↦
      (sign (s i) - m i) * (sign (s j) - m j) * (sign (s k) - m k)) =
      if i = j ∧ i = k then -2 * m i * (1 - m i ^ 2) else 0 := by
  have h := average_powers m lo hi (fun l ↦ point i l + point j l + point k l)
  simp only [pow_add, prod_mul_distrib, prod_point] at h
  rw [h]
  by_cases ij : i = j
  · subst j
    by_cases ik : i = k
    · subst k
      rw [ite_eq_left (by simp), prod_eq_single_of_mem i (mem_univ _)]
      · simp [point, (atoms (m i)).2.2.2]
      · intro l _ hl
        simp [point, hl.symm, (atoms (m l)).1]
    · rw [ite_eq_right (by simp [ik])]
      apply prod_eq_zero (mem_univ k)
      simp [point, ik, (atoms (m k)).2.1]
  · rw [ite_eq_right (by simp [ij])]
    by_cases ik : i = k
    · subst k
      apply prod_eq_zero (mem_univ j)
      simp [point, ij, (atoms (m j)).2.1]
    · apply prod_eq_zero (mem_univ i)
      simp [point, Ne.symm ij, Ne.symm ik, (atoms (m i)).2.1]

end Moments

private theorem average_sum (w : HiddenLaw.Law n) (g : Fin n → (Fin n → Bool) → ℝ) :
    HiddenLaw.average w (fun s ↦ ∑ i, g i s) = ∑ i, HiddenLaw.average w (g i) := by
  simp only [HiddenLaw.average, mul_sum]
  rw [sum_comm]

private theorem average_scale (w : HiddenLaw.Law n) (a : ℝ) (g : (Fin n → Bool) → ℝ) :
    HiddenLaw.average w (fun s ↦ a * g s) = a * HiddenLaw.average w g := by
  simp only [HiddenLaw.average, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm ..

section Channel

variable (B : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℝ)
variable (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)

/-- Covariance of the conditional means under independent signs of means `m`. -/
noncomputable def covMatrix :=
  B * diagonal (fun h ↦ 1 - m h ^ 2) * B.transpose

/-- Third central moment with the first root fixed at `i`. The diagonal entries for source `h`
multiply to its third central moment times `B i h`. -/
noncomputable def slice (i : Fin n) :=
  B * diagonal (fun h ↦ -2 * m h * B i h) * diagonal (fun h ↦ 1 - m h ^ 2) * B.transpose

private theorem centered (s : Fin n → Bool) (i : Fin n) :
    mean B s i - (B *ᵥ m) i = ∑ h, B i h * (sign (s h) - m h) := by
  simp only [mean, Matrix.mulVec, dotProduct, mul_sub, sum_sub_distrib]

/-- The center of the return at root `i` is the corresponding entry of `B *ᵥ m`. -/
theorem average_mean (i : Fin n) :
    HiddenLaw.average (law m lo hi) (fun s ↦ mean B s i) = (B *ᵥ m) i := by
  have h : HiddenLaw.average (law m lo hi) (fun s ↦ mean B s i - (B *ᵥ m) i) = 0 := by
    simp_rw [centered, average_sum, average_scale, raw_one, mul_zero, sum_const_zero]
  simp only [HiddenLaw.average, mul_sub, sum_sub_distrib, ← sum_mul, (law m lo hi).total,
    one_mul] at h
  exact sub_eq_zero.mp h

/-- Centered pair moments give the variance-weighted Gram matrix. -/
theorem moments2 (i j : Fin n) :
    HiddenLaw.average (law m lo hi) (fun s ↦
      (mean B s i - (B *ᵥ m) i) * (mean B s j - (B *ᵥ m) j)) = covMatrix B m i j := by
  simp only [centered, mul_sum, sum_mul]
  simp_rw [mul_mul_mul_comm (B _ _) _ (B _ _) _, average_sum, average_scale, raw_pair]
  simp [covMatrix, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm,
    mul_assoc]

/-- Centered triple moments give the entries of the third central slice. -/
theorem moments3 (i j k : Fin n) :
    HiddenLaw.average (law m lo hi) (fun s ↦ (mean B s i - (B *ᵥ m) i) *
      (mean B s j - (B *ᵥ m) j) * (mean B s k - (B *ᵥ m) k)) = slice B m i j k := by
  simp only [centered, mul_sum, sum_mul]
  have swap (a b c d e f : ℝ) : a * b * (c * d) * (e * f) = a * c * e * (b * d * f) := by
    ring
  simp_rw [swap (B _ _) _ (B _ _) _ (B _ _) _, average_sum, average_scale, raw_three]
  simp [slice, Matrix.mul_apply, Matrix.diagonal_apply, ite_and, mul_comm, mul_left_comm,
    mul_assoc]

private theorem repeated_four (i j k : Fin n) :
    HiddenLaw.average (law m lo hi) (fun s ↦ (sign (s i) - m i) * (sign (s i) - m i) *
      (sign (s j) - m j) * (sign (s k) - m k)) =
      (1 - m i ^ 2) * (if j = k then 1 - m j ^ 2 else 0) +
      (if i = j ∧ i = k then 4 * m i ^ 2 * (1 - m i ^ 2) else 0) := by
  have eq (s : Fin n → Bool) :
      (sign (s i) - m i) * (sign (s i) - m i) * (sign (s j) - m j) * (sign (s k) - m k) =
      (1 - m i ^ 2) * ((sign (s j) - m j) * (sign (s k) - m k)) -
      2 * m i * ((sign (s i) - m i) * (sign (s j) - m j) * (sign (s k) - m k)) := by
    cases s i <;> simp [sign] <;> ring
  have sub (w : HiddenLaw.Law n) (f g : (Fin n → Bool) → ℝ) :
      HiddenLaw.average w (fun s ↦ f s - g s) = HiddenLaw.average w f - HiddenLaw.average w g := by
    simp [HiddenLaw.average, mul_sub, sum_sub_distrib]
  simp_rw [eq, sub, average_scale, raw_pair, raw_three]
  split_ifs <;> ring

private theorem raw_four (i j k l : Fin n) :
    HiddenLaw.average (law m lo hi) (fun s ↦ (sign (s i) - m i) * (sign (s j) - m j) *
      (sign (s k) - m k) * (sign (s l) - m l)) =
      (if i = j ∧ k = l then (1 - m i ^ 2) * (1 - m k ^ 2) else 0) +
      (if i = k ∧ j = l then (1 - m i ^ 2) * (1 - m j ^ 2) else 0) +
      (if i = l ∧ j = k then (1 - m i ^ 2) * (1 - m j ^ 2) else 0) +
      (if i = j ∧ i = k ∧ i = l then 2 * (3 * m i ^ 2 - 1) * (1 - m i ^ 2) else 0) := by
  by_cases ij : i = j
  · subst j
    rw [repeated_four]
    by_cases ik : i = k
    · subst k
      by_cases il : i = l <;> simp [il]
      ring
    · simp [ik, mul_ite]
  by_cases ik : i = k
  · subst k
    have move (a b : ℝ) : a * b * a = a * a * b := by ring
    simp_rw [move]
    simp [repeated_four, ij, mul_ite, Ne.symm ij]
  by_cases il : i = l
  · subst l
    have move (a b c : ℝ) : a * b * c * a = a * a * b * c := by ring
    simp_rw [move, repeated_four]
    simp [ij, ik, mul_ite]
  have h := average_powers m lo hi (fun x ↦ point i x + point j x + point k x + point l x)
  simp only [pow_add, prod_mul_distrib, prod_point] at h
  rw [h]
  simp only [ij, ik, il, false_and, ite_false, add_zero]
  apply prod_eq_zero (mem_univ i)
  simp [point, Ne.symm ij, Ne.symm ik, Ne.symm il, (atoms (m i)).2.1]

/-- Joint fourth cumulant of the conditional means for four specified roots. -/
noncomputable def cumulant4 (i j k l : Fin n) : ℝ :=
  ∑ h, B i h * B j h * B k h * B l h * (2 * (3 * m h ^ 2 - 1) * (1 - m h ^ 2))

/-- The fourth centered moment is the sum of the three covariance
pairings and the joint fourth cumulant. -/
theorem moments4 (i j k l : Fin n) :
    HiddenLaw.average (law m lo hi) (fun s ↦ (mean B s i - (B *ᵥ m) i) *
      (mean B s j - (B *ᵥ m) j) * (mean B s k - (B *ᵥ m) k) * (mean B s l - (B *ᵥ m) l)) =
      covMatrix B m i j * covMatrix B m k l + covMatrix B m i k * covMatrix B m j l +
      covMatrix B m i l * covMatrix B m j k + cumulant4 B m i j k l := by
  simp only [centered, mul_sum, sum_mul]
  have swap (a b c d w x y z : ℝ) : a*w * (b*x) * (c*y) * (d*z) = a*b*c*d * (w*x*y*z) := by
    ring
  simp_rw [swap (B i _) (B j _) (B k _) (B l _), average_sum, average_scale, raw_four]
  simp only [mul_add, sum_add_distrib]
  simp [ite_and, mul_ite, covMatrix, cumulant4, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_sum, mul_comm, mul_left_comm, mul_assoc]

end Channel

section Contraction

variable {B C : Matrix (Fin n) (Fin n) ℝ} {m : Fin n → ℝ}
variable (hb : IsUnit B) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)

include hb lo hi

/-- Interior sign means give positive covariance for an invertible channel. -/
theorem covariance_posDef : (covMatrix B m).PosDef := by
  have hd : (diagonal (fun h ↦ 1 - m h ^ 2)).PosDef := by
    apply Matrix.PosDef.diagonal
    intro h
    nlinarith [mul_pos (by linarith [lo h] : 0 < 1 + m h) (sub_pos.mpr (hi h))]
  simpa only [covMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hd.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hb)

/-- Inverse covariance cancels the variances, leaving a diagonal action in source coordinates. -/
theorem slice_mul_inv (i : Fin n) :
    slice B m i * (covMatrix B m)⁻¹ = B * diagonal (fun h ↦ -2 * m h * B i h) * B⁻¹ := by
  have hc := (covariance_posDef hb lo hi).isUnit
  apply hc.mul_right_cancel
  rw [Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hc)]
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hb
  simp only [slice, covMatrix, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hd]

/-- The trace of a contracted third slice is minus twice the observed singleton mean. -/
theorem trace_slice (i : Fin n) :
    (slice B m i * (covMatrix B m)⁻¹).trace = -2 * (B *ᵥ m) i := by
  rw [slice_mul_inv hb lo hi, Matrix.trace_mul_cycle,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hb), Matrix.one_mul,
    Matrix.trace_diagonal]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Each channel column is a common eigenvector of the contracted third slices. -/
theorem slice_action (i : Fin n) :
    slice B m i * (covMatrix B m)⁻¹ * B = B * diagonal (fun h ↦ -2 * m h * B i h) := by
  rw [slice_mul_inv hb lo hi,
    Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hb)]

/-- The mean and covariance determine the missing pure triple given the mixed entries. -/
theorem complete_slice (hc : IsUnit C) (hv : B *ᵥ m = C *ᵥ m)
    (hg : covMatrix B m = covMatrix C m) (i : Fin n)
    (off : ∀ j k, ¬(i = j ∧ i = k) → slice B m i j k = slice C m i j k) :
    slice B m i = slice C m i := by
  let d := slice B m i i i - slice C m i i i
  have eq : slice B m i - slice C m i = Matrix.single i i d := by
    ext j k
    simp only [Matrix.sub_apply, Matrix.single_apply]
    split_ifs with heq
    · obtain ⟨rfl, rfl⟩ := heq
      rfl
    · rw [off j k (by simpa using heq), sub_self]
  have tr := congrArg (fun M ↦ (M * (covMatrix C m)⁻¹).trace) eq
  rw [Matrix.sub_mul, Matrix.trace_sub, ← hg, trace_slice hb lo hi, hg,
    trace_slice hc lo hi, hv, sub_self, Matrix.trace_single_mul, smul_eq_mul] at tr
  have pd := covariance_posDef hc lo hi
  have dz := (mul_eq_zero.mp tr.symm).resolve_right (pd.inv.diag_pos (i := i)).ne'
  exact sub_eq_zero.mp (by simpa [dz] using eq)

end Contraction

/-- Equal covariance and third slices pin every column with nonzero sign mean.
Taking absolute values preserves the location of the peak for either sign of the mean. -/
theorem biased_column_eq (Q R : Routing (Fin n) p) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    (hg : covMatrix Q.channel m = covMatrix R.channel m)
    (hs : ∀ i, slice Q.channel m i = slice R.channel m i)
    (k : Fin n) (hk : m k ≠ 0) (j : Fin n) : Q.channel j k = R.channel j k := by
  let O := Q.channel⁻¹ * R.channel
  have prod : Q.channel * O = R.channel :=
    Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.channel_unit)
  obtain ⟨h, nz⟩ : ∃ h, O h k ≠ 0 := by
    by_contra! zero
    have e := congrFun (congrFun prod k) k
    simp only [Matrix.mul_apply, zero, mul_zero, sum_const_zero] at e
    exact (R.channel_diag_pos k).ne e
  have same (i : Fin n) : m h * Q.channel i h = m k * R.channel i k := by
    have intertwine : diagonal (fun a ↦ -2 * m a * Q.channel i a) * O =
        O * diagonal (fun b ↦ -2 * m b * R.channel i b) := by
      apply Q.channel_unit.mul_left_cancel
      rw [← Matrix.mul_assoc, ← slice_action Q.channel_unit lo hi, Matrix.mul_assoc, prod,
        hs, hg, slice_action R.channel_unit lo hi, ← Matrix.mul_assoc, prod]
    have e := congrFun (congrFun intertwine h) k
    simp only [diagonal_mul, mul_diagonal] at e
    apply mul_left_cancel₀ (by norm_num : (-2 : ℝ) ≠ 0)
    simpa only [mul_assoc] using mul_right_cancel₀ nz (e.trans (mul_comm ..))
  have label : h = k := by
    by_contra ne
    have scaled (i : Fin n) : |m h| * Q.channel i h = |m k| * R.channel i k := by
      simpa only [abs_mul, abs_of_nonneg (Q.channel_nonneg i h),
        abs_of_nonneg (R.channel_nonneg i k)] using congrArg abs (same i)
    have le := mul_le_mul_of_nonneg_left (Q.channel_lt_diag (Ne.symm ne)).le (abs_nonneg (m h))
    rw [scaled, scaled] at le
    exact (mul_lt_mul_of_pos_left (R.channel_lt_diag ne) (abs_pos.mpr hk)).not_ge le
  subst h
  exact mul_left_cancel₀ hk (same j)

/-- Given the biased columns, at most two fair columns remain. The covariance fixes
their Gram contribution, and the unit row sums and peak labels eliminate a swap. -/
theorem channel_eq_of_biased_columns (Q R : Routing (Fin n) p) (m : Fin n → ℝ)
    (fair : #{i | m i = 0} ≤ 2) (hg : covMatrix Q.channel m = covMatrix R.channel m)
    (cols : ∀ k, m k ≠ 0 → ∀ j, Q.channel j k = R.channel j k) :
    Q.channel = R.channel := by
  rcases isEmpty_or_nonempty (Fin n) with empty | nonempty
  · ext i
    exact (empty.false i).elim
  let Z := univ.filter fun i ↦ m i = 0
  obtain ⟨x, y, cover⟩ : ∃ x y, Z ⊆ ({x, y} : Finset (Fin n)) := by
    rcases lt_or_eq_of_le fair with h | h
    · obtain ⟨x, hx⟩ := card_le_one_iff_subset_singleton.mp (Nat.le_of_lt_succ h)
      exact ⟨x, x, hx.trans (subset_insert _ _)⟩
    · obtain ⟨x, y, _, hxy⟩ := card_eq_two.mp h
      exact ⟨x, y, hxy.subset⟩
  apply Active.channel_eq_of_gram_of_hit Q R x y
  · ext i j
    have e := congrFun (congrFun hg i) j
    rw [covMatrix, covMatrix, Matrix.mul_apply, Matrix.mul_apply, ← sub_eq_zero,
      ← sum_sub_distrib] at e
    rw [probeGram, probeGram, Matrix.mul_apply, Matrix.mul_apply, ← sub_eq_zero,
      ← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl ?_) e
    intro k _
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    by_cases hk : m k = 0
    · simp [hk]
    · simp only [cols k hk, sub_self]
  · intro k hx hy j
    have hk : m k ≠ 0 := by
      intro zero
      have mem := cover (mem_filter.mpr ⟨mem_univ k, zero⟩)
      simp [hx, hy] at mem
    apply mul_right_cancel₀ (R.channel_diag_pos k).ne'
    rw [← Active.channel_entry_hit R, ← cols k hk k, ← Active.channel_entry_hit Q, cols k hk]

/-- Each coordinate of the centering vector is observable from a singleton episode. -/
theorem singleton_mean (Q : Routing (Fin n) p) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (i : Fin n) :
    (Q.channel *ᵥ m) i =
      ∑ x : Fin 1 → Bool, sign (x 0) * HiddenLaw.episode Q (law m lo hi).mass ![i] x := by
  simpa [Fin.prod_univ_succ, average_mean] using observed Q (law m lo hi) 0 ![i]

/-- Equality of the fixed-list episode laws at a shared vector of sign means. -/
def LawAgree (Q R : Routing (Fin n) p) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (t r : ℕ) : Prop :=
  ∀ {k : ℕ} (l : Fin k → Fin n), Allowed l t r → ∀ x,
    HiddenLaw.episode Q (law m lo hi).mass l x = HiddenLaw.episode R (law m lo hi).mass l x

/-- A budget of at least one at both caps determines the vector of return means. -/
theorem LawAgree.means {Q R : Routing (Fin n) p} {m : Fin n → ℝ}
    {lo : ∀ i, -1 < m i} {hi : ∀ i, m i < 1} {t r : ℕ}
    (data : LawAgree Q R m lo hi t r) (ht : 1 ≤ t) (hr : 1 ≤ r) :
    Q.channel *ᵥ m = R.channel *ᵥ m := by
  funext i
  have ok : Allowed ![i] t r := by
    refine ⟨ht, fun x ↦ le_trans ?_ hr⟩
    simpa using card_filter_le univ (fun z : Fin 1 ↦ ![i] z = x)
  rw [singleton_mean Q m lo hi, singleton_mean R m lo hi]
  simp only [data _ ok]

/-- A repeated pair supplies the diagonal as well as the mixed entries. -/
theorem LawAgree.covMatrix_eq {Q R : Routing (Fin n) p} {m : Fin n → ℝ}
    {lo : ∀ i, -1 < m i} {hi : ∀ i, m i < 1} {t r : ℕ}
    (data : LawAgree Q R m lo hi t r) (ht : 2 ≤ t) (hr : 2 ≤ r) :
    covMatrix Q.channel m = covMatrix R.channel m := by
  have hv := data.means (by omega) (by omega)
  ext i j
  have ok : Allowed ![i,j] t r :=
    ⟨ht, fun a ↦ (card_filter_le ..).trans (by simpa using hr)⟩
  have eq := observed Q (law m lo hi) (Q.channel *ᵥ m) ![i,j]
  have other := observed R (law m lo hi) (R.channel *ᵥ m) ![i,j]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, moments2] at eq other
  rw [eq, other, hv]
  simp only [data _ ok]

/-- Agreement at budget `(3, 2)` determines the stopping column of each biased label,
regardless of how many other labels are fair. -/
theorem LawAgree.biased_column_eq {Q R : Routing (Fin n) p} {m : Fin n → ℝ}
    {lo : ∀ i, -1 < m i} {hi : ∀ i, m i < 1}
    (data : LawAgree Q R m lo hi 3 2) (k : Fin n) (hk : m k ≠ 0) (j : Fin n) :
    Q.channel j k = R.channel j k := by
  have hv := data.means (by decide) (by decide)
  have hg := data.covMatrix_eq (by decide) le_rfl
  have obs {k : ℕ} (l : Fin k → Fin n) (ok : Allowed l 3 2) :
      HiddenLaw.average (law m lo hi) (fun s ↦
        ∏ j, (mean Q.channel s (l j) - (Q.channel *ᵥ m) (l j))) =
      HiddenLaw.average (law m lo hi) (fun s ↦
        ∏ j, (mean R.channel s (l j) - (R.channel *ᵥ m) (l j))) := by
    rw [observed, observed, hv]
    simp only [data l ok]
  have hs (i : Fin n) : slice Q.channel m i = slice R.channel m i := by
    apply complete_slice Q.channel_unit lo hi R.channel_unit hv hg
    intro j k mixed
    have ok : Allowed ![i,j,k] 3 2 := by
      refine ⟨le_rfl, fun x ↦ ?_⟩
      have lt : #{z : Fin 3 | ![i,j,k] z = x} < #(univ : Finset (Fin 3)) := by
        apply lt_of_le_of_ne (card_filter_le ..)
        intro he
        have all := card_filter_eq_iff.mp he
        exact mixed ⟨(all 0 (mem_univ _)).trans (all 1 (mem_univ _)).symm,
          (all 0 (mem_univ _)).trans (all 2 (mem_univ _)).symm⟩
      exact Nat.le_of_lt_succ (by simpa using lt)
    simpa only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_eq_empty, prod_empty, mul_one, ← mul_assoc, moments3] using obs ![i,j,k] ok
  exact Hetero.biased_column_eq Q R m lo hi hg hs k hk j

/-- With known independent interior sign means and at most two fair labels, the laws
of at most three fresh runs in one episode sharing an installation, with at most two runs
at any one label, identify the routing. Sharpness depends on the pattern of means. -/
theorem weight_eq_of_three_two (Q R : Routing (Fin n) p) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    (fair : #{i | m i = 0} ≤ 2)
    (data : ∀ {k : ℕ} (l : Fin k → Fin n), Allowed l 3 2 → ∀ x,
      HiddenLaw.episode Q (law m lo hi).mass l x = HiddenLaw.episode R (law m lo hi).mass l x) :
    Q.weight = R.weight := by
  change LawAgree Q R m lo hi 3 2 at data
  exact Q.weight_eq_of_channel_eq (channel_eq_of_biased_columns Q R m fair
    (data.covMatrix_eq (by decide) le_rfl) data.biased_column_eq)

end PolicyIdentification.Hetero
