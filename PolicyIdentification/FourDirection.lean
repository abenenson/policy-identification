module

public import PolicyIdentification.FourDifference

/-!
# Mean-preserving directions on four labels

Two signed matching patterns and a row correction parameterize the
weighted displacement. The row correction preserves the pair differences
of the free coordinates because its added entries are symmetric.
-/

@[expose] public section
noncomputable section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Hetero.Four

open Matrix Finset
open scoped BigOperators

local notation "P" => partner
local notation "K" => across
local notation "L" => other

variable {m : Fin 4 → ℝ} {i j : Fin 4}

/-- The only conditions used on the sorted means. -/
structure Ordered (m : Fin 4 → ℝ) : Prop where
  strict : StrictMono m
  pos : ∀ i, 0 < variance m i

/-- Skew coefficient converting matching weights to variance-weighted entries. -/
def edge (m : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  variance m i * variance m j / (m j - m i)

theorem edge_ne (hm : Ordered m) (ij : i ≠ j) : edge m i j ≠ 0 := by
  exact div_ne_zero (mul_ne_zero (hm.pos i).ne' (hm.pos j).ne')
    (sub_ne_zero.mpr (hm.strict.injective.ne ij.symm))

theorem edge_swap (m : Fin 4 → ℝ) (i j) : edge m j i = -edge m i j := by
  unfold edge
  rw [mul_comm, ← neg_sub (m j), div_neg]

/-- Signed matching weights. At `a = 0` only cross entries move,
and at `a = 1` the first matching replaces the second. -/
def pattern (a : ℝ) : Entries := fun i j ↦
  if i = P j then a else if i = K j then 1 - a else -1

/-- Weighted entries for one matching pattern. -/
def basisDir (m : Fin 4 → ℝ) (a : ℝ) : Entries := fun i j ↦ edge m i j * pattern a i j

private theorem pattern_swap (a : ℝ) (i j) : pattern a i j = pattern a j i := by
  rcases cases_four j i with h | h | h | h <;> subst i <;>
    simp [pattern, (partner_ne_across j).symm, (partner_ne_other j).symm,
      (across_ne_other j).symm, (partner_ne_self j).symm, (across_ne_self j).symm,
      (other_ne_self j).symm]

private theorem pattern_sum (a : ℝ) (i) :
    pattern a i (P i) + pattern a i (K i) + pattern a i (L i) = 0 := by
  rw [pattern_swap a i, pattern_swap a i, pattern_swap a i]
  simp only [pattern, ite_true, ite_eq_right (partner_ne_across i).symm,
    ite_eq_right (partner_ne_other i).symm, ite_eq_right (across_ne_other i).symm]
  ring

/-- Supply the missing off-diagonal sum in row `i`. -/
def deficit (C : Entries) (i : Fin 4) := -(C i (P i) + C i (K i) + C i (L i))

/-- Adding a symmetric array repairs all four row sums at once. -/
def repair (C : Entries) : Entries := fun i j ↦
  C i j + (deficit C i + deficit C j) / 2 - (∑ k, deficit C k) / 6

private theorem repair_sum (C : Entries) (i) :
    repair C i (P i) + repair C i (K i) + repair C i (L i) = 0 := by
  unfold repair
  rw [sum_four i]
  unfold deficit
  ring

/-- First-order change in the weighted displacement. -/
def delta (m : Fin 4 → ℝ) (t A : ℝ) (C : Entries) : Entries :=
  fun i j ↦ A * basisDir m 1 i j + t * (edge m i j * repair C i j)

/-- Weighted direction on a two-scale perturbation of the cross matching. -/
def weighted (m : Fin 4 → ℝ) (t A : ℝ) (C : Entries) : Entries :=
  fun i j ↦ basisDir m 0 i j + t * delta m t A C i j

/-- Remove the variance weights off the diagonal, then balance the rows. -/
def displacement (m : Fin 4 → ℝ) (t A : ℝ) (C : Entries) : Entries :=
  balance (fun i j ↦ weighted m t A C i j / variance m j)

theorem displacement_linked (hm : Ordered m) (t A : ℝ) (C : Entries) :
    Linked m (displacement m t A C) (weighted m t A C) := by
  intro i j ij
  rw [displacement, balance_apply _ ij]
  exact mul_div_cancel₀ _ (hm.pos j).ne'

theorem weighted_add_swap (m : Fin 4 → ℝ) (t A : ℝ) (C : Entries) (i j) :
    weighted m t A C i j + weighted m t A C j i =
      t ^ 2 * edge m i j * (C i j - C j i) := by
  simp only [weighted, delta, basisDir, repair]
  rw [edge_swap m i j, pattern_swap 0 j i, pattern_swap 1 j i]
  ring

private theorem displacement_entry (hm : Ordered m) (t A : ℝ) (C : Entries)
    (ij : i ≠ j) :
    displacement m t A C i j * (m j - m i) =
      variance m i * (pattern 0 i j + t * (A * pattern 1 i j + t * repair C i j)) := by
  have d : m j - m i ≠ 0 := sub_ne_zero.mpr (hm.strict.injective.ne ij.symm)
  have v := (hm.pos j).ne'
  rw [displacement, balance_apply _ ij]
  simp only [weighted, delta, basisDir, edge]
  field_simp

/-- The displacement annihilates the prescribed means exactly for all
values of the free parameters. -/
theorem displacement_mean (hm : Ordered m) (t A : ℝ) (C : Entries) (i) :
    ∑ j, displacement m t A C i j * m j = 0 := by
  let E := displacement m t A C
  have one : ∑ j, E i j = 0 := sum_balance _ _
  have z : ∑ j, E i j * (m j - m i) = 0 := by
    rw [sum_four i, sub_self, mul_zero, zero_add]
    dsimp only [E]
    rw [displacement_entry hm t A C (partner_ne_self i).symm,
      displacement_entry hm t A C (across_ne_self i).symm,
      displacement_entry hm t A C (other_ne_self i).symm]
    linear_combination variance m i * pattern_sum 0 i +
      variance m i * t * A * pattern_sum 1 i + variance m i * t ^ 2 * repair_sum C i
  simpa only [mul_sub, sum_sub_distrib, ← sum_mul, one, zero_mul, sub_zero] using z

end PolicyIdentification.Hetero.Four
