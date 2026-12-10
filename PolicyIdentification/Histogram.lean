module

public import PolicyIdentification.Probe

/-!
# Recovering a fixed-list law from bounded moments
-/

@[expose] public section
open PolicyIdentification (sign)
namespace PolicyIdentification

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A moment written with one exponent for each label. -/
noncomputable def powerMoment (B : Matrix ι ι ℝ) (e : ι → ℕ) :=
  𝔼 s, ∏ i, mean B s i ^ e i

/-- Expand a bit sequence probability over sublists and group repeated labels. -/
theorem agree_of_powerMoments {B C : Matrix ι ι ℝ} {t r : ℕ}
    (h : ∀ e : ι → ℕ, (∑ i, e i) ≤ t → (∀ i, e i ≤ r) → powerMoment B e = powerMoment C e) :
    Agree B C t r := by
  intro k labels ha bits
  have expand (A : Matrix ι ι ℝ) : jointMass A labels bits =
      (∑ U ∈ (univ : Finset (Fin k)).powerset,
        (∏ j ∈ U, sign (bits j)) * powerMoment A (fun i ↦ #{j ∈ U | labels j = i})) / 2^k := by
    simp only [jointMass, conditionalMass, bitMass, Finset.prod_div_distrib, Finset.prod_const,
      card_univ, Fintype.card_fin, ← Finset.expect_div]
    congr 1
    simp_rw [add_comm (1 : ℝ), Finset.prod_add]
    simp only [Finset.prod_const_one, mul_one, prod_mul_distrib, Finset.expect_sum_comm,
      ← Finset.mul_expect]
    apply sum_congr rfl
    intro U _
    congr 1
    unfold powerMoment
    apply expect_congr rfl
    intro s _
    simpa only [prod_const] using (U.prod_fiberwise' labels (mean A s)).symm
  rw [expand, expand]
  congr 1
  apply sum_congr rfl
  intro U _
  congr 1
  apply h
  · rw [← card_eq_sum_card_fiberwise (f := labels) (s := U) (t := univ) (by simp)]
    exact (le_trans (by simpa using U.card_le_univ : U.card ≤ k) ha.1)
  · intro i
    exact (card_le_card (Finset.filter_subset_filter _ (subset_univ U))).trans (ha.2 i)

end PolicyIdentification
