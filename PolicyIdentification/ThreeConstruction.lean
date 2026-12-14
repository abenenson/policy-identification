module

public import PolicyIdentification.ThreeEndpoint

/-!
# Constructing distinct routings with the same repeat-free data

A strict row can be realized with every inverse off-diagonal entry negative.
At a solution of the row relation, the midpoint equations then give a
nonzero perturbation in both directions.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Hetero

open Matrix Finset Filter
open scoped BigOperators Topology

variable {p r s u v : ℝ} {i j k : Fin 3}

private theorem three_cases (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a : Fin 3) :
    a = i ∨ a = j ∨ a = k := by
  have all : ∀ i j k a : Fin 3, i ≠ j → i ≠ k → j ≠ k → a = i ∨ a = j ∨ a = k := by
    decide
  exact all i j k a ij ik jk

private theorem strict_inverse (hp' : p < 1) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (rows : A *ᵥ (1 : Fin 3 → ℝ) = 1)
    (pos : ∀ a, 0 < A a a) (cap : ∀ a, (1 - p) * A a a < 1)
    (off : ∀ a b, a ≠ b → A a b < 0) :
    ∃ M : Routing (Fin 3) p, M.channel⁻¹ = A ∧
      ∀ᶠ C in 𝓝 M.channel, C *ᵥ (1 : Fin 3 → ℝ) = 1 → ∃ Q : Routing (Fin 3) p, Q.channel = C := by
  have unit : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    apply det_ne_zero_of_sum_row_lt_diag
    intro a
    have total : ∑ b, A a b = 1 := by simpa [Matrix.mulVec, dotProduct] using congrFun rows a
    have e (b) (hb : b ∈ univ.erase a) : ‖A a b‖ = -A a b := by
      rw [Real.norm_eq_abs]
      exact abs_of_neg (off a b (ne_of_mem_erase hb).symm)
    rw [sum_congr rfl e, sum_neg_distrib, sum_erase_eq_sub (mem_univ a), total, Real.norm_eq_abs]
    linarith [le_abs_self (A a a)]
  have left := Matrix.mul_nonsing_inv A unit
  have near := Routing.eventually_exists_channel_eq hp' A⁻¹ A left pos cap off
  have rev : A⁻¹ *ᵥ (1 : Fin 3 → ℝ) = 1 := by
    calc
      _ = A⁻¹ *ᵥ (A *ᵥ 1) := by rw [rows]
      _ = 1 := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ unit, Matrix.one_mulVec]
  obtain ⟨M, eq⟩ := near.self_of_nhds rev
  exact ⟨M, by rw [eq, Matrix.inv_eq_left_inv left], by rw [eq]; exact near⟩

/-- Realize the prescribed ratios of row `i` and magnitudes of the inverse
entries in column `i` at an interior channel. The two remaining off-diagonals
are proportional to `s` and `r`, so they cancel in the row identity. -/
theorem exists_channel_of_strictRow (hp' : p < 1) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (strict : StrictRow (p / (1 - p)) r s u v) :
    ∃ M : Routing (Fin 3) p,
      M.channel i j = r * M.channel i i ∧ M.channel i k = s * M.channel i i ∧
      -M.channel⁻¹ j i = u ∧ -M.channel⁻¹ k i = v ∧
      ∀ᶠ C in 𝓝 M.channel, C *ᵥ (1 : Fin 3 → ℝ) = 1 → ∃ Q : Routing (Fin 3) p, Q.channel = C := by
  obtain ⟨hr, hs, hu, hv, up, vp, total⟩ := strict
  obtain ⟨t, ht, small⟩ := exists_between (lt_min
    (div_pos (sub_pos.mpr up) hs) (div_pos (sub_pos.mpr vp) hr))
  rw [lt_min_iff, lt_div_iff₀ hs, lt_div_iff₀ hr] at small
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b ↦
    if a = i then
      if b = i then 1 + (r + s + r * u + s * v) else if b = j then -r * (1 + u) else -s * (1 + v)
    else if a = j then
      if b = i then -u else if b = j then 1 + (u + s * t) else -s * t
    else
      if b = i then -v else if b = j then -r * t else 1 + (v + r * t)
  have rows : A *ᵥ (1 : Fin 3 → ℝ) = 1 := by
    funext a
    rw [action_three ij ik jk]
    rcases three_cases ij ik jk a with ha | ha | ha <;> subst a <;>
      simp [A, ij.symm, ik.symm, jk.symm] <;> ring
  have pos (a) : 0 < A a a := by
    rcases three_cases ij ik jk a with ha | ha | ha <;> subst a <;>
      simp [A, ij.symm, ik.symm, jk.symm] <;> positivity
  have cap (a) : (1 - p) * A a a < 1 := by
    have bound (x : ℝ) (hx : x < p / (1 - p)) : (1 - p) * (1 + x) < 1 := by
      rw [lt_div_iff₀ (sub_pos.mpr hp')] at hx
      linarith
    rcases three_cases ij ik jk a with ha | ha | ha <;> subst a <;>
      simp [A, ij.symm, ik.symm, jk.symm] <;> apply bound
    · exact total
    · linarith [small.1]
    · linarith [small.2]
  have off (a b) (hne : a ≠ b) : A a b < 0 := by
    rcases three_cases ij ik jk a with ha | ha | ha <;> subst a <;>
      rcases three_cases ij ik jk b with hb | hb | hb <;> subst b <;>
      first | contradiction | (simp [A, ij.symm, ik.symm, jk.symm]; positivity)
  obtain ⟨M, inv, near⟩ := strict_inverse hp' A rows pos cap off
  have left : A * M.channel = 1 := by
    rw [← inv, Matrix.nonsing_inv_mul _ M.det_channel_pos.ne'.isUnit]
  have col (a b) : A a i * M.channel i b + A a j * M.channel j b +
      A a k * M.channel k b = if a = b then 1 else 0 := by
    rw [← Matrix.one_apply, ← left, Matrix.mul_apply, sum_three ij ik jk]
  have row (b) : (1 + r + s) * M.channel i b =
      (if i = b then 1 else 0) + r * (if j = b then 1 else 0) + s * (if k = b then 1 else 0) := by
    have x := col i b
    have y := col j b
    have z := col k b
    simp [A, ij.symm, ik.symm, jk.symm] at x y z
    linear_combination x + r * y + s * z
  have x := row i
  have y := row j
  have z := row k
  simp [ij, ik, jk, ij.symm, ik.symm, jk.symm] at x y z
  have nz : 1 + r + s ≠ 0 := by positivity
  refine ⟨M, mul_left_cancel₀ nz ?_, mul_left_cancel₀ nz ?_, ?_, ?_, near⟩
  · linear_combination y - r * x
  · linear_combination z - s * x
  · simp [inv, A, ij.symm]
  · simp [inv, A, ik.symm, jk.symm]

/-- At a strict solution of the row equations the two other loadings,
with one sign reversed, give a nonzero simultaneous solution of the two
midpoint equations. Small opposite steps preserve all repeat-free data. -/
theorem exists_lawAgree_of_strictRow (hp' : p < 1) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (strict : StrictRow (p / (1 - p)) r s u v)
    (rel : RowRelation (m i) (m j) (m k) (loadingAxis m i) (loadingAxis m j)
      (loadingAxis m k) r s u v) :
    ∃ Q R : Routing (Fin 3) p, Q.weight ≠ R.weight ∧ LawAgree Q R m lo hi 3 1 := by
  obtain ⟨M, gr, gs, ju, kv, near⟩ := exists_channel_of_strictRow hp' ij ik jk strict
  rw [← ju, ← kv] at rel
  obtain ⟨zero, det⟩ := (rowRelation_iff M m (loadingAxis m) ij ik jk r s gr gs).mp rel
  let x := M.channel *ᵥ loadingAxis m
  let d (a) := if a = k then -x a else x a
  have dn : d ≠ 0 := by
    intro eq
    have null : M.channel *ᵥ loadingAxis m = M.channel *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      funext a
      have h := congrFun eq a
      by_cases e : a = k <;> simpa [d, x, e] using h
    have vanish := Matrix.mulVec_injective_of_det_ne_zero M.det_channel_pos.ne' null
    obtain ⟨b, _, _, neg, _⟩ := pstar_axis m lo hi inj
    exact neg.ne (congrFun vanish b)
  let V := vecMulVec d (twoRunDirection m)
  have vn : V ≠ 0 :=
    Matrix.vecMulVec_ne_zero dn fun h ↦ direction_ne_zero m inj i (congrFun h i)
  have rows : V *ᵥ (1 : Fin 3 → ℝ) = 0 := by
    simp [V, vecMulVec_mulVec, dotProduct, sum_twoRunDirection m]
  obtain ⟨t, Q, R, _, diff, plus, minus⟩ :=
    Routing.exists_opposite_channels M.channel_mul_one near V vn rows
  refine ⟨Q, R, diff, (lawAgree_three_one_iff Q R M m lo hi (t • d)
    (by rw [plus, Matrix.smul_vecMulVec])
    (by rw [minus, Matrix.smul_vecMulVec, neg_smul, sub_eq_add_neg]) i j k ij ik jk
    (by simp [d, x, ik, zero]) zero).mpr ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, d, x, ite_eq_right jk, ite_true]
  constructor
  · ring
  · linear_combination t * det

end PolicyIdentification.Hetero
