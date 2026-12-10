module

public import PolicyIdentification.Active.Transfer

/-!
# Two players calling each other

The witnesses below the cutoffs with one or two untouched players live on two labels. Player `x`
calls `y` at rate `a`, player `y` calls `x` at rate `b`, and everyone else stops at once.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Active

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Players `x` and `y` call each other at rates `a` and `b`. Everyone else stops at once. -/
def pairNet (x y : ι) (hxy : x ≠ y) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hap : a ≤ p)
    (hbp : b ≤ p) (hp : p < 1) : Routing ι p where
  weight i j := if i = x ∧ j = y then a else if i = y ∧ j = x then b else 0
  nonneg i j := by split_ifs <;> first | exact ha | exact hb | exact le_rfl
  loopless i := by
    have h1 : ¬(i = x ∧ i = y) := fun h ↦ hxy (h.1.symm.trans h.2)
    have h2 : ¬(i = y ∧ i = x) := fun h ↦ hxy (h.2.symm.trans h.1)
    simp [h1, h2]
  budget i := by
    by_cases hix : i = x
    · have row : ∀ j, (if i = x ∧ j = y then a else if i = y ∧ j = x then b else 0) =
          if j = y then a else 0 := by
        intro j
        simp [hix, hxy]
      simp only [row, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hap
    · by_cases hiy : i = y
      · have row : ∀ j, (if i = x ∧ j = y then a else if i = y ∧ j = x then b else 0) =
            if j = x then b else 0 := by
          intro j
          simp [hiy, Ne.symm hxy]
        simp only [row, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact hbp
      · have row : ∀ j, (if i = x ∧ j = y then a else if i = y ∧ j = x then b else 0) = 0 := by
          intro j
          simp [hix, hiy]
        simp only [row, Finset.sum_const_zero]
        exact ha.trans hap
  subcritical := hp

/-- Every stopping mass is read from the action on an indicator reward. -/
theorem channel_apply_eq (P : Routing ι p) (i h : ι) :
    P.channel i h = (P.channel *ᵥ (Pi.single h 1 : ι → ℝ)) i := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

section

variable (x y : ι) (hxy : x ≠ y) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hap : a ≤ p) (hbp : b ≤ p)
  (hp : p < 1)

local notation "N" => pairNet x y hxy a b ha hb hap hbp hp

theorem pairNet_isolated {i : ι} (hx : i ≠ x) (hy : i ≠ y) : Isolated N i := by
  intro j
  constructor <;> simp [pairNet, hx, hy]

theorem pairNet_sum_x (f : ι → ℝ) : ∑ j, (N).weight x j * f j = a * f y := by
  have row : ∀ j, (N).weight x j = if j = y then a else 0 := by
    intro j
    simp [pairNet, hxy]
  simp only [row, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem pairNet_sum_y (f : ι → ℝ) : ∑ j, (N).weight y j * f j = b * f x := by
  have row : ∀ j, (N).weight y j = if j = x then b else 0 := by
    intro j
    simp [pairNet, Ne.symm hxy]
  simp only [row, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem pairNet_sum_other {i : ι} (hx : i ≠ x) (hy : i ≠ y) (f : ι → ℝ) :
    ∑ j, (N).weight i j * f j = 0 := by
  have row : ∀ j, (N).weight i j = 0 := by
    intro j
    simp [pairNet, hx, hy]
  simp only [row, zero_mul, Finset.sum_const_zero]

theorem pairNet_stop_x : (N).stop x = 1 - a := by
  have h := pairNet_sum_x x y hxy a b ha hb hap hbp hp (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [Routing.stop, h]

theorem pairNet_stop_y : (N).stop y = 1 - b := by
  have h := pairNet_sum_y x y hxy a b ha hb hap hbp hp (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [Routing.stop, h]

theorem pairNet_stop_other {i : ι} (hx : i ≠ x) (hy : i ≠ y) : (N).stop i = 1 := by
  have h := pairNet_sum_other x y hxy a b ha hb hap hbp hp hx hy (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [Routing.stop, h, sub_zero]

/-- Expected endpoint reward from every root of the two-player network. -/
theorem pairNet_reward (v : ι → ℝ) :
    (N).channel *ᵥ v = fun i ↦ if i = x then ((1 - a) * v x + a * (1 - b) * v y) / (1 - a * b)
      else if i = y then ((1 - b) * v y + b * (1 - a) * v x) / (1 - a * b) else v i := by
  have hab : 1 - a * b ≠ 0 := by
    have hlt : a * b < 1 := by nlinarith [mul_le_mul hap hbp hb (ha.trans hap)]
    linarith
  have hab' : 1 - b * a ≠ 0 := by
    rw [mul_comm]
    exact hab
  apply (N).reward_unique
  funext i
  rw [Pi.add_apply, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct]
  by_cases hix : i = x
  · rw [hix, pairNet_sum_x, pairNet_stop_x]
    simp only [↓reduceIte, Ne.symm hxy]
    field_simp
    ring
  · by_cases hiy : i = y
    · rw [hiy, pairNet_sum_y, pairNet_stop_y]
      simp only [↓reduceIte, Ne.symm hxy]
      field_simp
      ring
    · rw [pairNet_sum_other x y hxy a b ha hb hap hbp hp hix hiy,
        pairNet_stop_other x y hxy a b ha hb hap hbp hp hix hiy]
      simp [hix, hiy]

/-- Cross covariance of the two active players. -/
theorem pairNet_gram :
    probeGram (N).channel x y = (b * (1 - a) ^ 2 + a * (1 - b) ^ 2) / (1 - a * b) ^ 2 := by
  have hab : 1 - a * b ≠ 0 := by
    have hlt : a * b < 1 := by nlinarith [mul_le_mul hap hbp hb (ha.trans hap)]
    linarith
  have hab' : 1 - b * a ≠ 0 := by
    rw [mul_comm]
    exact hab
  have hyx : (N).channel y x = b * (1 - a) / (1 - a * b) := by
    rw [channel_apply_eq, pairNet_reward]
    simp [Ne.symm hxy]
  have hyy : (N).channel y y = (1 - b) / (1 - a * b) := by
    rw [channel_apply_eq, pairNet_reward]
    simp [Ne.symm hxy]
  have form : probeGram (N).channel x y = ((N).channel *ᵥ fun h ↦ (N).channel y h) x := by
    simp [probeGram, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [form, pairNet_reward]
  simp only [↓reduceIte]
  rw [hyx, hyy]
  field_simp

/-- The two endpoints of the pair disagree as soon as the first rate differs. -/
theorem pairNet_weight_xy : (N).weight x y = a := by simp [pairNet]

end

/-- Substituting the first player erases its own rate. -/
theorem pairNet_replace_eq (x y : ι) (hxy : x ≠ y) (a a' b : ℝ) (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hb : 0 ≤ b) (hap : a ≤ p) (hap' : a' ≤ p) (hbp : b ≤ p) (hp : p < 1) :
    (pairNet x y hxy a b ha hb hap hbp hp).replace x =
      (pairNet x y hxy a' b ha' hb hap' hbp hp).replace x := by
  apply Routing.ext
  funext i j
  by_cases hi : i = x <;> simp [Routing.replace, pairNet, hi]

end PolicyIdentification.Active
