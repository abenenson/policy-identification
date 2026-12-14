module

public import PolicyIdentification.SquareFree

/-!
# Four-label coordinates for the repeat-free experiment

The three perfect matchings are `partner`, `across` and `other`.
`balance` fills in the diagonal of a perturbation to keep all row sums zero.
`Data.relabel` allows construction in increasing order of the means.
-/

@[expose] public section
noncomputable section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Hetero.Four

open Matrix Finset
open scoped BigOperators

/-- Coordinate arrays for perturbations and inverse constraints. -/
abbrev Entries := Fin 4 → Fin 4 → ℝ

/-- Neighbor in the same pair of sorted labels. -/
def partner : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- Label two positions away. -/
def across : Fin 4 → Fin 4 := ![2, 3, 0, 1]

/-- The remaining label. -/
def other : Fin 4 → Fin 4 := ![3, 2, 1, 0]

local notation "P" => partner
local notation "K" => across
local notation "L" => other

@[simp] theorem partner_partner : ∀ i, P (P i) = i := by
  decide

@[simp] theorem partner_across : ∀ i, P (K i) = L i := by
  decide

@[simp] theorem partner_other : ∀ i, P (L i) = K i := by
  decide

@[simp] theorem across_partner : ∀ i, K (P i) = L i := by
  decide

@[simp] theorem across_across : ∀ i, K (K i) = i := by
  decide

@[simp] theorem across_other : ∀ i, K (L i) = P i := by
  decide

@[simp] theorem other_partner : ∀ i, L (P i) = K i := by
  decide

@[simp] theorem other_across : ∀ i, L (K i) = P i := by
  decide

@[simp] theorem other_other : ∀ i, L (L i) = i := by
  decide

@[simp] theorem partner_ne_across : ∀ i, P i ≠ K i := by
  decide

@[simp] theorem partner_ne_other : ∀ i, P i ≠ L i := by
  decide

@[simp] theorem partner_ne_self : ∀ i, P i ≠ i := by
  decide

@[simp] theorem across_ne_other : ∀ i, K i ≠ L i := by
  decide

@[simp] theorem across_ne_self : ∀ i, K i ≠ i := by
  decide

@[simp] theorem other_ne_self : ∀ i, L i ≠ i := by
  decide

/-- Enumerate the labels from any fixed column. -/
theorem cases_four : ∀ i j, j = i ∨ j = P i ∨ j = K i ∨ j = L i := by
  decide

/-- Sum over the fixed label, its partner and the two opposite labels. -/
theorem sum_four (i : Fin 4) (f : Fin 4 → ℝ) :
    ∑ j, f j = f i + f (P i) + f (K i) + f (L i) := by
  fin_cases i <;> simp [Fin.sum_univ_four, partner, across, other] <;> ring

/-- Multiply over the fixed label, its partner and the two opposite labels. -/
theorem prod_four (i : Fin 4) (f : Fin 4 → ℝ) :
    ∏ j, f j = f i * f (P i) * f (K i) * f (L i) := by
  fin_cases i <;> simp [Fin.prod_univ_four, partner, across, other] <;> ring

/-- Fill the diagonal so that each row sums to zero. -/
def balance (V : Entries) : Entries := fun i j ↦
  if i = j then -(V i (P i) + V i (K i) + V i (L i)) else V i j

@[simp] theorem balance_apply (V : Entries) {i j} (ne : i ≠ j) : balance V i j = V i j := by
  exact ite_eq_right ne

/-- A balanced direction fixes the row sums of a channel. -/
theorem sum_balance (V : Entries) (i) : ∑ j, balance V i j = 0 := by
  rw [sum_four i]
  simp only [balance, ite_true, ite_eq_right (partner_ne_self i).symm,
    ite_eq_right (across_ne_self i).symm, ite_eq_right (other_ne_self i).symm]
  ring

private theorem triple_orders : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    ∃ a, (i = a ∧ j = K a ∧ k = L a) ∨ (i = a ∧ j = L a ∧ k = K a) ∨
      (j = a ∧ i = K a ∧ k = L a) ∨ (j = a ∧ i = L a ∧ k = K a) ∨
      (k = a ∧ i = K a ∧ j = L a) ∨ (k = a ∧ i = L a ∧ j = K a) := by
  decide

/-- One ordering for each of the four triples suffices. -/
theorem all_triples (m : Fin 4 → ℝ) (B C : Matrix (Fin 4) (Fin 4) ℝ)
    (eq : ∀ i, (∑ h, m h * (1 - m h ^ 2) * B i h * B (K i) h * B (L i) h) =
      ∑ h, m h * (1 - m h ^ 2) * C i h * C (K i) h * C (L i) h)
    (i j k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (∑ h, m h * (1 - m h ^ 2) * B i h * B j h * B k h) =
      ∑ h, m h * (1 - m h ^ 2) * C i h * C j h * C k h := by
  obtain ⟨a, h⟩ := triple_orders i j k ij ik jk
  specialize eq a
  rcases h with h | h | h | h | h | h <;>
    simpa only [h.1, h.2.1, h.2.2, mul_assoc, mul_left_comm, mul_comm] using eq

/-- Transport the equalities along a simultaneous relabeling of rows,
columns and means. -/
theorem Data.relabel {m : Fin 4 → ℝ} {B C : Matrix (Fin 4) (Fin 4) ℝ}
    (eq : Data m B C) (e : Fin 4 ≃ Fin 4) :
    Data (m ∘ e) (B.submatrix e e) (C.submatrix e e) := by
  constructor
  · funext i
    have h := congrFun eq.first (e i)
    simp only [Matrix.mulVec, dotProduct] at h
    rw [← e.sum_comp, ← e.sum_comp (fun j ↦ C (e i) j * m j)] at h
    exact h
  · intro i j ij
    have h := eq.pair (e i) (e j) (e.injective.ne ij)
    conv_lhs at h => rw [← e.sum_comp]
    conv_rhs at h => rw [← e.sum_comp]
    exact h
  · intro i j k ij ik jk
    have h := eq.triple (e i) (e j) (e k) (e.injective.ne ij) (e.injective.ne ik)
      (e.injective.ne jk)
    conv_lhs at h => rw [← e.sum_comp]
    conv_rhs at h => rw [← e.sum_comp]
    exact h
  · have h := eq.fourth
    conv_lhs at h => rw [← e.sum_comp]
    conv_rhs at h => rw [← e.sum_comp]
    have perm (A : Matrix (Fin 4) (Fin 4) ℝ) (j) : ∏ i, A (e i) j = ∏ i, A i j :=
      e.prod_comp (fun i ↦ A i j)
    simpa only [submatrix_apply, Function.comp_apply, perm] using h

end PolicyIdentification.Hetero.Four
