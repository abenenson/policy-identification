module

public import PolicyIdentification.ThreeRun

/-!
# The inverse column at a fixed row of a three-label channel

`rowRelation_iff` expresses the two-by-two determinant in terms of the
fixed row, its two ratios and the negative off-diagonal entries in the
corresponding inverse column.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Hetero

open Matrix Finset
open scoped BigOperators

variable {p : ℝ}

/-- The zero-loading equation and the determinant condition. The fixed row
is proportional to `(1,r,s)`, the axis entries are `(L,J,K)`, and the other
entries in the inverse column are `-u,-v`. -/
def RowRelation (a b c L J K r s u v : ℝ) : Prop :=
  L + J * r + K * s = 0 ∧
  J * K * (c * s - b * r) * (1 + r + s) =
    (K * u - J * v) * (L * a + J * b * r ^ 2 + K * c * s ^ 2)

/-- Positive row ratios and feasible inverse column at odds `P`. -/
def RowCost (P r s u v : ℝ) : Prop :=
  0 < r ∧ 0 < s ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 < u + v ∧
  u ≤ P ∧ v ≤ P ∧ r + s + r * u + s * v ≤ P

/-- A scalar collision witness at the specified odds. -/
def RowWitness (P a b c L J K : ℝ) : Prop :=
  ∃ r s u v, RowCost P r s u v ∧ RowRelation a b c L J K r s u v

/-- Scaling all axis coordinates leaves the row equations unchanged. -/
theorem rowRelation_scale (a b c L J K r s u v t : ℝ) (nt : t ≠ 0) :
    RowRelation a b c (t * L) (t * J) (t * K) r s u v ↔
    RowRelation a b c L J K r s u v := by
  unfold RowRelation
  apply and_congr
  · rw [mul_assoc t J, mul_assoc t K, ← mul_add, ← mul_add, mul_eq_zero]
    simp [nt]
  · conv_rhs => rw [← mul_right_inj' (pow_ne_zero 2 nt)]
    ring_nf

variable {i j k : Fin 3}

/-- Expand a matrix vector product in the order of the fixed row and the other labels. -/
theorem action_three (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (h : Fin 3) :
    (B *ᵥ x) h = B h i * x i + B h j * x j + B h k * x k := by
  exact sum_three ij ik jk (fun a ↦ B h a * x a)

private theorem inv_action (Q : Routing (Fin 3) p) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x : Fin 3 → ℝ) (h : Fin 3) :
    x h = Q.channel⁻¹ h i * (Q.channel *ᵥ x) i + Q.channel⁻¹ h j * (Q.channel *ᵥ x) j +
      Q.channel⁻¹ h k * (Q.channel *ᵥ x) k := by
  rw [← action_three ij ik jk, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ Q.det_channel_pos.ne'.isUnit, Matrix.one_mulVec]

/-- Each positive inverse diagonal strictly dominates an individual off-diagonal magnitude. -/
theorem inv_strict (Q : Routing (Fin 3) p) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    -Q.channel⁻¹ i j < Q.channel⁻¹ i i := by
  have row := Q.inv_rows i
  rw [sum_three ij ik jk] at row
  linarith [Q.inv_channel_off i k ik]

-- Acting by the two other inverse rows multiplies the determinant by a positive minor.
private theorem det_inverse_rows (Q : Routing (Fin 3) p)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (w f : Fin 3 → ℝ)
    (hz : (Q.channel *ᵥ w) i = 0) :
    let x := Q.channel *ᵥ w
    let y := Q.channel *ᵥ f
    x j * y k = x k * y j ↔ w j * (f k - Q.channel⁻¹ k i * y i) =
      w k * (f j - Q.channel⁻¹ j i * y i) := by
  intro x y
  let A := Q.channel⁻¹
  have pos : 0 < A j j * A k k - A j k * A k j := by
    have h := inv_strict Q jk ij.symm ik.symm
    have g := inv_strict Q jk.symm ik.symm ij.symm
    have b := neg_nonneg.mpr (Q.inv_channel_off j k jk)
    have c := neg_nonneg.mpr (Q.inv_channel_off k j jk.symm)
    dsimp only [A]
    nlinarith [mul_lt_mul_of_pos_right h (lt_of_le_of_lt c g), mul_le_mul_of_nonneg_left g.le b]
  rw [← mul_right_inj' pos.ne', inv_action Q ij ik jk w j, inv_action Q ij ik jk w k,
    inv_action Q ij ik jk f j, inv_action Q ij ik jk f k, hz]
  dsimp only [x, y, A]
  conv_lhs => rw [← sub_eq_zero]
  conv_rhs => rw [← sub_eq_zero]
  ring_nf

/-- For a fixed channel row, the zero loading and singularity of the two
midpoint equations are exactly `RowRelation` in its row ratios. -/
theorem rowRelation_iff (Q : Routing (Fin 3) p) (m w : Fin 3 → ℝ)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (r s : ℝ)
    (gr : Q.channel i j = r * Q.channel i i) (gs : Q.channel i k = s * Q.channel i i) :
    let x := Q.channel *ᵥ w
    let y := Q.channel *ᵥ (fun h ↦ m h * w h * Q.channel i h)
    RowRelation (m i) (m j) (m k) (w i) (w j) (w k) r s (-Q.channel⁻¹ j i)
      (-Q.channel⁻¹ k i) ↔ x i = 0 ∧ x j * y k = x k * y j := by
  intro x y
  have pos := Q.channel_diag_pos i
  have unit : Q.channel i i * (1 + r + s) = 1 := by
    have h := Q.row_sum_channel i
    rw [sum_three ij ik jk, gr, gs] at h
    linarith
  have v : y i = Q.channel i i ^ 2 *
      (w i * m i + w j * m j * r ^ 2 + w k * m k * s ^ 2) := by
    dsimp only [y]
    rw [action_three ij ik jk, gr, gs]
    ring
  have z : w i + w j * r + w k * s = 0 ↔ x i = 0 := by
    dsimp only [x]
    rw [← mul_right_inj' pos.ne', action_three ij ik jk, gr, gs]
    ring_nf
  unfold RowRelation
  rw [z]
  refine and_congr_right fun hx ↦ ?_
  refine Iff.trans ?_ (det_inverse_rows Q ij ik jk w (fun h ↦ m h * w h * Q.channel i h) hx).symm
  change _ ↔ w j * (m k * w k * Q.channel i k - Q.channel⁻¹ k i * y i) =
    w k * (m j * w j * Q.channel i j - Q.channel⁻¹ j i * y i)
  rw [v, gr, gs]
  constructor
  · intro h
    linear_combination Q.channel i i ^ 2 * h -
      Q.channel i i * w j * w k * (m k * s - m j * r) * unit
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero 2 pos.ne')
    linear_combination h + Q.channel i i * w j * w k * (m k * s - m j * r) * unit

/-- The fixed row determines the diagonal cost from the other two inverse entries. -/
theorem column_cost (Q : Routing (Fin 3) p) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (r s : ℝ) (gr : Q.channel i j = r * Q.channel i i) (gs : Q.channel i k = s * Q.channel i i) :
    Q.channel⁻¹ i i - 1 = r + s + r * (-Q.channel⁻¹ j i) + s * (-Q.channel⁻¹ k i) := by
  have a := Q.row_sum_channel i
  have b := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A i i)
    (Matrix.mul_nonsing_inv _ Q.det_channel_pos.ne'.isUnit)
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at b
  rw [sum_three ij ik jk, gr, gs] at a b
  apply mul_left_cancel₀ (Q.channel_diag_pos i).ne'
  linear_combination b - a

private theorem product_entry (Q : Routing (Fin 3) p)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a b : Fin 3) (ab : a ≠ b) :
    Q.channel a i * Q.channel⁻¹ i b + Q.channel a j * Q.channel⁻¹ j b +
      Q.channel a k * Q.channel⁻¹ k b = 0 := by
  have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A a b)
    (Matrix.mul_nonsing_inv _ Q.det_channel_pos.ne'.isUnit)
  simpa only [Matrix.mul_apply, sum_three ij ik jk, Matrix.one_apply_ne ab] using h

private theorem propagate_zero (Q : Routing (Fin 3) p)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (zero : Q.channel i k = 0) (pos : 0 < Q.channel i j) :
    Q.channel⁻¹ i k = 0 ∧ Q.channel j k = 0 := by
  have h := product_entry Q ij ik jk i k ik
  rw [zero, zero_mul, add_zero] at h
  have a := Q.inv_channel_off i k ik
  have b := Q.inv_channel_off j k jk
  have c := Q.channel_diag_pos i
  have g : Q.channel⁻¹ j k = 0 := by
    apply mul_left_cancel₀ pos.ne'
    linarith [mul_nonpos_of_nonneg_of_nonpos c.le a, mul_nonpos_of_nonneg_of_nonpos pos.le b]
  rw [g, mul_zero, add_zero] at h
  refine ⟨(mul_eq_zero.mp h).resolve_left c.ne', ?_⟩
  have eq := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A j k)
    (Matrix.nonsing_inv_mul _ Q.det_channel_pos.ne'.isUnit)
  simp only [Matrix.mul_apply, sum_three ij ik jk, Matrix.one_apply_ne jk, zero, g, zero_mul,
    mul_zero, zero_add, add_zero, Q.inv_channel_diag] at eq
  exact (mul_eq_zero.mp eq).resolve_left (inv_ne_zero (Q.stop_pos j).ne')

private theorem unreachable (Q : Routing (Fin 3) p)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (b : Q.channel⁻¹ j i = 0)
    (c : Q.channel⁻¹ k i = 0) : Q.channel j i = 0 := by
  have h := product_entry Q ij ik jk j i ij.symm
  rw [b, c, mul_zero, mul_zero, add_zero, add_zero, Q.inv_channel_diag] at h
  exact (mul_eq_zero.mp h).resolve_right (inv_ne_zero (Q.stop_pos i).ne')

private theorem odds_bound (Q : Routing (Fin 3) p) (i : Fin 3) :
    Q.channel⁻¹ i i - 1 ≤ p / (1 - p) := by
  rw [le_div_iff₀ (sub_pos.mpr Q.subcritical)]
  linarith [Q.inv_channel_bound i]

private theorem column_bound (Q : Routing (Fin 3) p)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    -Q.channel⁻¹ j i ≤ p / (1 - p) := by
  have row := Q.inv_rows j
  rw [sum_three ij ik jk] at row
  linarith [odds_bound Q j, Q.inv_channel_off j k jk]

/-- Each component of the row direction is nonzero for distinct means. -/
theorem direction_ne_zero (m : Fin 3 → ℝ) (inj : Function.Injective m) (i : Fin 3) :
    twoRunDirection m i ≠ 0 := by
  let e := Tuple.sort m
  obtain ⟨a, rfl⟩ := e.surjective i
  fin_cases a <;> simp [twoRunDirection, e, sub_ne_zero, inj.eq_iff]

-- A pair of distinct fits, represented by their midpoint and displacement.
private structure Fits (Q R M : Routing (Fin 3) p) (m e : Fin 3 → ℝ) (i : Fin 3) : Prop where
  plus : Q.channel = M.channel + vecMulVec e (twoRunDirection m)
  minus : R.channel = M.channel - vecMulVec e (twoRunDirection m)
  fixed : e i = 0
  zero : (M.channel *ᵥ loadingAxis m) i = 0
  diff : Q.weight ≠ R.weight
  avg : M.channel⁻¹ = (Q.channel.det + R.channel.det)⁻¹ •
    (Q.channel.det • Q.channel⁻¹ + R.channel.det • R.channel⁻¹)

variable {Q R M : Routing (Fin 3) p} {m e : Fin 3 → ℝ}

private theorem Fits.active (h : Fits Q R M m e i) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ej : e j = 0) : e k ≠ 0 := by
  intro ek
  have zero : e = 0 := by
    funext a
    have cover : ∀ i j k a : Fin 3, i ≠ j → i ≠ k → j ≠ k → a = i ∨ a = j ∨ a = k := by
      decide
    rcases cover i j k a ij ik jk with ha | ha | ha <;> simp [ha, h.fixed, ej, ek]
  apply h.diff
  apply Q.weight_eq_of_channel_eq
  simp [h.plus, h.minus, zero]

private theorem Fits.ratio_pos (h : Fits Q R M m e i)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (inj : Function.Injective m)
    (nz : loadingAxis m i ≠ 0)
    (pair : e j * (M.channel *ᵥ loadingAxis m) k + e k * (M.channel *ᵥ loadingAxis m) j = 0) :
    0 < M.channel i k := by
  by_contra! bad
  have z := le_antisymm bad (M.channel_nonneg i k)
  have pos : 0 < M.channel i j := by
    by_contra! bad'
    have z' := le_antisymm bad' (M.channel_nonneg i j)
    have zero := h.zero
    rw [action_three ij ik jk, z, z', zero_mul, zero_mul, add_zero, add_zero] at zero
    exact mul_ne_zero (M.channel_diag_pos i).ne' nz zero
  have q := (propagate_zero Q ij ik jk
    (by simp [h.plus, vecMulVec_apply, h.fixed, z])
    (by simpa [h.plus, vecMulVec_apply, h.fixed] using pos)).2
  have ⟨a, b⟩ := propagate_zero M ij ik jk z pos
  have ej : e j = 0 := by
    rw [h.plus, Matrix.add_apply, vecMulVec_apply, b, zero_add] at q
    exact (mul_eq_zero.mp q).resolve_right (direction_ne_zero m inj k)
  rw [ej, zero_mul, zero_add] at pair
  have uj := (mul_eq_zero.mp pair).resolve_left (h.active ij ik jk ej)
  apply nz
  rw [inv_action M ij ik jk (loadingAxis m) i, h.zero, uj, a,
    zero_mul, mul_zero, mul_zero, add_zero, add_zero]

private theorem Fits.incoming (h : Fits Q R M m e i)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (inj : Function.Injective m) :
    0 < -M.channel⁻¹ j i + -M.channel⁻¹ k i := by
  by_contra! bad
  have vanish (a : Fin 3) (ne : a ≠ i) (le : 0 ≤ M.channel⁻¹ a i) :
      Q.channel⁻¹ a i = 0 ∧ R.channel⁻¹ a i = 0 := by
    have z := (M.inv_channel_off a i ne).antisymm le
    rw [h.avg, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at z
    have q := Q.det_channel_pos
    have r := R.det_channel_pos
    have t := (mul_eq_zero.mp z).resolve_left (inv_ne_zero (add_pos q r).ne')
    have b := mul_nonpos_of_nonneg_of_nonpos q.le (Q.inv_channel_off a i ne)
    have c := mul_nonpos_of_nonneg_of_nonpos r.le (R.inv_channel_off a i ne)
    exact ⟨(mul_eq_zero.mp (show Q.channel.det * Q.channel⁻¹ a i = 0 by linarith)).resolve_left
      q.ne', (mul_eq_zero.mp (show R.channel.det * R.channel⁻¹ a i = 0 by linarith)).resolve_left
      r.ne'⟩
  obtain ⟨qj, rj⟩ := vanish j ij.symm (by linarith [M.inv_channel_off k i ik.symm])
  obtain ⟨qk, rk⟩ := vanish k ik.symm (by linarith [M.inv_channel_off j i ij.symm])
  have ze (a : Fin 3) (q : Q.channel a i = 0) (r : R.channel a i = 0) : e a = 0 := by
    rw [h.plus, Matrix.add_apply, vecMulVec_apply] at q
    rw [h.minus, Matrix.sub_apply, vecMulVec_apply] at r
    exact (mul_eq_zero.mp (show e a * twoRunDirection m i = 0 by linarith)).resolve_right
      (direction_ne_zero m inj i)
  exact h.active ij ik jk (ze j (unreachable Q ij ik jk qj qk) (unreachable R ij ik jk rj rk))
    (ze k (unreachable Q ik ij jk.symm qk qj) (unreachable R ik ij jk.symm rk rj))

private theorem Fits.witness (h : Fits Q R M m e i) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m)
    (data : LawAgree Q R m lo hi 3 1) :
    RowWitness (p / (1 - p)) (m i) (m j) (m k)
      (loadingAxis m i) (loadingAxis m j) (loadingAxis m k) := by
  let w := loadingAxis m
  let x := M.channel *ᵥ w
  let y := M.channel *ᵥ (fun a ↦ m a * w a * M.channel i a)
  have eq := lawAgree_three_one_iff Q R M m lo hi e h.plus h.minus i j k ij ik jk h.fixed h.zero
  obtain ⟨a, b⟩ := eq.mp data
  change e j * x k + e k * x j = 0 at a
  change e j * y k + e k * y j = 0 at b
  have det : x j * y k = x k * y j := by
    by_cases z : e j = 0
    · apply mul_left_cancel₀ (h.active ij ik jk z)
      rw [z, zero_mul, zero_add] at a b
      linear_combination y k * a - x k * b
    · apply mul_left_cancel₀ z
      linear_combination x j * b - y j * a
  have nz : w i ≠ 0 := by
    have pos : 0 < 1 - m i ^ 2 := by
      nlinarith [mul_pos (by linarith [lo i] : 0 < 1 + m i) (sub_pos.mpr (hi i))]
    exact mul_ne_zero pos.ne' (direction_ne_zero m inj i)
  let r := M.channel i j / M.channel i i
  let s := M.channel i k / M.channel i i
  have pos := M.channel_diag_pos i
  have gr : M.channel i j = r * M.channel i i := (div_mul_cancel₀ _ pos.ne').symm
  have gs : M.channel i k = s * M.channel i i := (div_mul_cancel₀ _ pos.ne').symm
  refine ⟨r, s, -M.channel⁻¹ j i, -M.channel⁻¹ k i, ?_,
    (rowRelation_iff M m w ij ik jk r s gr gs).mpr ⟨h.zero, det⟩⟩
  refine ⟨div_pos (h.ratio_pos ik ij jk.symm inj nz ((add_comm ..).trans a)) pos,
    div_pos (h.ratio_pos ij ik jk inj nz a) pos, neg_nonneg.mpr (M.inv_channel_off j i ij.symm),
    neg_nonneg.mpr (M.inv_channel_off k i ik.symm), h.incoming ij ik jk inj,
    column_bound M ij ik jk, column_bound M ik ij jk.symm, ?_⟩
  rw [← column_cost M ij ik jk r s gr gs]
  exact odds_bound M i

/-- A collision yields a fixed label whose row ratios and inverse column
satisfy the scalar equations and odds bounds, in either order of the other labels. -/
theorem exists_rowWitness (Q R : Routing (Fin 3) p) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m)
    (diff : Q.weight ≠ R.weight) (data : LawAgree Q R m lo hi 3 1) :
    ∃ i, ∀ j k, i ≠ j → i ≠ k → j ≠ k →
      RowWitness (p / (1 - p)) (m i) (m j) (m k)
        (loadingAxis m i) (loadingAxis m j) (loadingAxis m k) := by
  have pair : LawAgree Q R m lo hi 2 1 := fun l ok ↦ data l ⟨by have := ok.1; omega, ok.2⟩
  obtain ⟨i, z, _, common⟩ := exists_common_zero Q R m lo hi inj diff pair
  obtain ⟨d, shift⟩ := channel_difference Q R m inj (data.means (by decide) le_rfl)
  obtain ⟨M, mid, avg⟩ := Routing.exists_channel_midpoint Q R d (twoRunDirection m) shift
  let e := (1 / 2 : ℝ) • d
  have half : vecMulVec e (twoRunDirection m) = (1 / 2 : ℝ) • (Q.channel - R.channel) := by
    rw [shift, ← Matrix.smul_vecMulVec]
  have plus : Q.channel = M.channel + vecMulVec e (twoRunDirection m) := by
    rw [mid, half]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have minus : R.channel = M.channel - vecMulVec e (twoRunDirection m) := by
    rw [mid, half]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have ei : e i = 0 := by
    have h := congrFun common i
    rw [plus, minus, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply] at h
    exact (mul_eq_zero.mp (show e i * twoRunDirection m i = 0 by linarith)).resolve_right
      (direction_ne_zero m inj i)
  have zero : (M.channel *ᵥ loadingAxis m) i = 0 := by
    simpa only [plus, Matrix.mulVec, dotProduct, Matrix.add_apply, vecMulVec_apply, ei,
      zero_mul, add_zero] using z
  have fit : Fits Q R M m e i := ⟨plus, minus, ei, zero, diff, avg⟩
  exact ⟨i, fun _ _ ij ik jk ↦ fit.witness ij ik jk lo hi inj data⟩

end PolicyIdentification.Hetero
