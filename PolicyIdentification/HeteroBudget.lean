module

public import PolicyIdentification.HeteroBoundary
public import PolicyIdentification.HeteroPair
public import PolicyIdentification.TwoRunFailure

/-!
# Identification budgets for independent signs of known means

`not_identifiesAt_one_of_three_labels` rules out identification from one run on
three labels, for any repeat cap and any prescribed interior means.
The remaining results express the fair-label and two-root thresholds through
`LawAgree` and `IdentifiesAt`.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Hetero

open Matrix Finset
open scoped BigOperators

variable {n : ℕ} {p : ℝ}

/-- On three labels a single run never identifies the routing, even with all
the sign means known and an arbitrary repeat cap. -/
theorem not_identifiesAt_one_of_three_labels (hp : 0 < p) (hp' : p < 1) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (r : ℕ) :
    ¬ IdentifiesAt p m lo hi 1 r := by
  intro id
  let V := replicateRow (Fin 3) (twoRunDirection m)
  -- If the direction vanishes, the two largest means coincide.
  by_cases hz : V = 0
  · let e := Tuple.sort m
    have eq : m (e 2) = m (e 1) := by
      have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A 0 (e 0)) hz
      simpa [V, twoRunDirection, e, sub_eq_zero] using h
    obtain ⟨Q, R, diff, data⟩ := tie_counterexample hp hp' m lo hi
      ⟨e 2, e 1, e.injective.ne (by decide), eq⟩
    exact diff (id Q R (data (Or.inl le_rfl)))
  obtain ⟨B, _, rows, _, near⟩ := Routing.exists_interior_mixture hp'
    (fun _ : Fin 3 ↦ 1 / 3) (by intro; norm_num) (by norm_num [Fin.sum_univ_three])
    (half_pos hp) (half_lt_self hp)
  have one : V *ᵥ (1 : Fin 3 → ℝ) = 0 := by
    funext i
    simp [V, mulVec, dotProduct, sum_twoRunDirection]
  have vm : V *ᵥ m = 0 := funext fun _ ↦ sum_twoRunDirection_mul m
  obtain ⟨t, Q, R, _, diff, hQ, hR⟩ := Routing.exists_opposite_channels rows near V hz one
  have hv : Q.channel *ᵥ m = R.channel *ᵥ m := by
    simp only [hQ, hR, Matrix.add_mulVec, Matrix.smul_mulVec, vm, smul_zero]
  refine diff (id Q R ?_)
  intro k l ok x
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ok.1 with rfl | rfl
  · simp [HiddenLaw.episode, Execution.listReturns_eq_prod]
  · rw [episode_singleton, episode_singleton, hv]

/-- With at most two fair labels, three runs with a repeat identify the routing. -/
theorem identifiesAt_three_two_of_at_most_two_fair (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (fair : #{i | m i = 0} ≤ 2) :
    IdentifiesAt p m lo hi 3 2 := by
  exact fun Q R ↦ weight_eq_of_three_two Q R m lo hi fair

/-- Four runs with at most three at any label suffice for all interior means. -/
theorem identifiesAt_four_three (m : Fin n → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) :
    IdentifiesAt p m lo hi 4 3 := by
  exact fun Q R ↦ weight_eq_of_four_three Q R m lo hi

/-- One pair of opposite triangles on three fair labels agrees at every budget
that falls short of four runs or three uses of a label. -/
theorem exists_lawAgree_of_three_fair (hp : 0 < p) (hp' : p < 1) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (fair : 3 ≤ #{i | m i = 0}) :
    ∃ Q R : Routing (Fin n) p, Q.weight ≠ R.weight ∧
      ∀ {t r : ℕ}, t ≤ 3 ∨ r ≤ 2 → LawAgree Q R m lo hi t r := by
  exact triangle_counterexample hp hp' m lo hi fair

/-- With at least three fair labels, the exact cutoff is (4,3) for every `0 < p < 1`. -/
theorem identifiesAt_iff_of_three_fair (hp : 0 < p) (hp' : p < 1) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (fair : 3 ≤ #{i | m i = 0}) (t r : ℕ) :
    IdentifiesAt p m lo hi t r ↔ 4 ≤ t ∧ 3 ≤ r := by
  exact identification_iff_of_three_fair hp hp' m lo hi fair t r

/-- For every `0 < p < 1`, the number of fair labels decides identification at (3,2). -/
theorem identifiesAt_three_two_iff (hp : 0 < p) (hp' : p < 1) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) :
    IdentifiesAt p m lo hi 3 2 ↔ #{i | m i = 0} ≤ 2 := by
  exact three_two_iff hp hp' m lo hi

/-- With three distinct means, two distinct roots suffice at or below the threshold. -/
theorem identifiesAt_two_one_of_le_pstar (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m)
    (le : p ≤ pstar m) : IdentifiesAt p m lo hi 2 1 := by
  exact fun Q R ↦ weight_eq_of_two_one_of_le_pstar Q R m lo hi inj le

/-- Above the three-label threshold, different routings agree on all observations
from at most two distinct roots. -/
theorem exists_lawAgree_two_one_of_pstar_lt (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m)
    (above : pstar m < p) (hp' : p < 1) :
    ∃ Q R : Routing (Fin 3) p, Q.weight ≠ R.weight ∧ LawAgree Q R m lo hi 2 1 := by
  exact two_one_counterexample m lo hi inj above hp'

/-- For three distinct means the threshold for two distinct roots includes equality. -/
theorem identifiesAt_two_one_iff (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m) (hp' : p < 1) :
    IdentifiesAt p m lo hi 2 1 ↔ p ≤ pstar m := by
  exact two_one_iff m lo hi inj hp'

end PolicyIdentification.Hetero
