module

public import PolicyIdentification.Hetero

/-!
# The three-fair-label boundary

`weight_eq_of_four_three` gives a uniform upper bound for independent signs of known
interior means. A directed triangle on three fair labels gives the matching lower
bound in `identification_iff_of_three_fair`. For any number of fair labels,
`three_two_iff` characterizes identification with three runs and at most two per root.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Hetero

open Finset
open scoped BigOperators

variable {n : ℕ} {p : ℝ}

/-- Four runs with at most three at each root identify the routing for every vector of
independent sign means strictly between minus one and one. -/
theorem weight_eq_of_four_three (Q R : Routing (Fin n) p) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    (data : ∀ {k : ℕ} (l : Fin k → Fin n), Allowed l 4 3 → ∀ x,
      HiddenLaw.episode Q (law m lo hi).mass l x = HiddenLaw.episode R (law m lo hi).mass l x) :
    Q.weight = R.weight := by
  exact HiddenLaw.weight_eq_of_episode Q R (law m lo hi) (law m lo hi)
    (law_mass_pos m lo hi) data

-- Reweighting the isolated signs preserves equality. Their common answer factor can
-- vanish, for example when two runs at an isolated root request different answers.
private theorem reweight_isolated {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : (Fin n → Bool) ≃ (Fin 3 → Bool) × (κ → Bool))
    (active : Bool → (Fin 3 → Bool) → ℝ) (idle w : (κ → Bool) → ℝ)
    (hd : ∀ z, 0 ≤ idle z)
    (eq : (𝔼 s, active false (E s).1 * idle (E s).2) =
      𝔼 s, active true (E s).1 * idle (E s).2) :
    (∑ s, w (E s).2 * (active false (E s).1 * idle (E s).2)) =
      ∑ s, w (E s).2 * (active true (E s).1 * idle (E s).2) := by
  have factor (b : Bool) (v : (κ → Bool) → ℝ) :
      (∑ s, v (E s).2 * (active b (E s).1 * idle (E s).2)) =
        (∑ y, active b y) * ∑ z, v z * idle z := by
    rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv E _ _ fun s ↦ mul_left_comm ..
  have plain (b : Bool) := factor b (fun _ ↦ 1)
  simp only [one_mul] at plain
  have h := congrArg (fun v : ℝ ↦ Fintype.card (Fin n → Bool) • v) eq
  rw [Fintype.card_smul_expect, Fintype.card_smul_expect, plain, plain] at h
  rw [factor, factor]
  by_cases zero : ∑ z, idle z = 0
  · have vanish (z) := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ hd j)).mp zero z (mem_univ _)
    simp [vanish]
  · rw [mul_right_cancel₀ zero h]

/-- On a fair triangle, reversing the cycle preserves the episode law for every list
allowed at `(t, r)` below either cutoff, for arbitrary means at the isolated labels. -/
theorem triangle_agree {κ : Type*} [Fintype κ] [DecidableEq κ] (u : Fin 3 ⊕ κ ≃ Fin n)
    {a : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) (hp' : p < 1) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (fair : ∀ i, m (u (.inl i)) = 0)
    {t r : ℕ} (low : t ≤ 3 ∨ r ≤ 2) {k : ℕ} (l : Fin k → Fin n) (ok : Allowed l t r)
    (x : Fin k → Bool) :
    HiddenLaw.episode (Triangle.route u ha hap hp' false) (law m lo hi).mass l x =
      HiddenLaw.episode (Triangle.route u ha hap hp' true) (law m lo hi).mass l x := by
  let T := Triangle.route u ha hap hp'
  let E := (u.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let active (b : Bool) (y : Fin 3 → Bool) := ∏ j, Sum.elim
    (fun i ↦ bitMass (Triangle.reward a b (sign ∘ y) i) (x j)) (fun _ ↦ 1) (u.symm (l j))
  let idle (z : κ → Bool) := ∏ j, Sum.elim (fun _ ↦ 1)
    (fun h ↦ bitMass (sign (z h)) (x j)) (u.symm (l j))
  have hd (z : κ → Bool) : 0 ≤ idle z := by
    refine prod_nonneg fun j _ ↦ ?_
    cases u.symm (l j) with
    | inl i => exact zero_le_one
    | inr h =>
      change 0 ≤ bitMass (sign (z h)) (x j)
      cases z h <;> cases x j <;> norm_num [bitMass, sign]
  have factor (b : Bool) (s : Fin n → Bool) :
      conditionalMass (T b).channel s l x = active b (E s).1 * idle (E s).2 := by
    unfold conditionalMass active idle
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    obtain ⟨z, hz⟩ := u.surjective (l j)
    rw [← hz, Equiv.symm_apply_apply]
    change bitMass ((Matrix.mulVec (T b).channel (sign ∘ s)) (u z)) (x j) = _
    cases z with
    | inl i =>
      rw [Triangle.active_reward, Sum.elim_inl, Sum.elim_inl, mul_one]
      rfl
    | inr h =>
      rw [Triangle.isolated_reward, Sum.elim_inr, Sum.elim_inr, one_mul]
      rfl
  -- The probability of an installation depends only on its isolated coordinates.
  let w (z : κ → Bool) := (∏ _i : Fin 3, (1 / 2 : ℝ)) *
    ∏ h, bitMass (m (u (.inr h))) (z h)
  have mass (s : Fin n → Bool) : (law m lo hi).mass s = w (E s).2 := by
    change (∏ i, bitMass (m i) (s i)) = _
    rw [← u.prod_comp, Fintype.prod_sum_type]
    simp only [fair, bitMass, mul_zero, add_zero]
    rfl
  have eq : jointMass (T false).channel l x = jointMass (T true).channel l x :=
    Triangle.agree u ha hap hp' low l ok x
  simp only [jointMass, factor] at eq
  simp only [HiddenLaw.episode, Execution.listReturns_eq_prod, ENNReal.toReal_prod,
    Execution.root_mass, mass]
  change (∑ s, w (E s).2 * conditionalMass (T false).channel s l x) =
    ∑ s, w (E s).2 * conditionalMass (T true).channel s l x
  simp only [factor]
  exact reweight_isolated E active idle w hd eq

/-- One pair of routings on three fair labels defeats every budget below either cutoff.
The remaining labels are isolated and keep their prescribed means. -/
theorem triangle_counterexample (hp : 0 < p) (hp' : p < 1) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (fair : 3 ≤ #{i | m i = 0}) :
    ∃ Q R : Routing (Fin n) p, Q.weight ≠ R.weight ∧
      ∀ {t r : ℕ}, t ≤ 3 ∨ r ≤ 2 → ∀ {k : ℕ} (l : Fin k → Fin n), Allowed l t r → ∀ x,
        HiddenLaw.episode Q (law m lo hi).mass l x =
          HiddenLaw.episode R (law m lo hi).mass l x := by
  obtain ⟨S, sub, card⟩ := Finset.exists_subset_card_eq fair
  let e := (Finset.equivFinOfCardEq card).symm
  let u : Fin 3 ⊕ {i : Fin n // i ∉ S} ≃ Fin n :=
    (Equiv.sumCongr e (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ S))
  have zero (i : Fin 3) : m (u (.inl i)) = 0 :=
    (mem_filter.mp (sub (e i).property)).2
  refine ⟨_, _, Triangle.different u hp.le le_rfl hp' hp, ?_⟩
  intro t r low k l ok x
  exact triangle_agree u hp.le le_rfl hp' m lo hi zero low l ok x

/-- With three or more fair labels, for every 0 < p < 1 the identifying budgets are
exactly those with `4 ≤ t` and `3 ≤ r`. -/
theorem identification_iff_of_three_fair (hp : 0 < p) (hp' : p < 1) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (fair : 3 ≤ #{i | m i = 0}) (t r : ℕ) :
    (∀ Q R : Routing (Fin n) p, (∀ {k : ℕ} (l : Fin k → Fin n), Allowed l t r → ∀ x,
      HiddenLaw.episode Q (law m lo hi).mass l x = HiddenLaw.episode R (law m lo hi).mass l x) →
      Q.weight = R.weight) ↔ 4 ≤ t ∧ 3 ≤ r := by
  constructor
  · intro identify
    by_contra h
    obtain ⟨Q, R, ne, data⟩ := triangle_counterexample hp hp' m lo hi fair
    exact ne (identify Q R (data (t := t) (r := r) (by omega)))
  · rintro ⟨ht, hr⟩ Q R data
    apply weight_eq_of_four_three Q R m lo hi
    intro k l ok
    exact data l ⟨ok.1.trans ht, fun i ↦ (ok.2 i).trans hr⟩

/-- For every 0 < p < 1, three runs with at most two per root identify the routing
exactly when at most two signs are fair. -/
theorem three_two_iff (hp : 0 < p) (hp' : p < 1) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) :
    (∀ Q R : Routing (Fin n) p, (∀ {k : ℕ} (l : Fin k → Fin n), Allowed l 3 2 → ∀ x,
      HiddenLaw.episode Q (law m lo hi).mass l x = HiddenLaw.episode R (law m lo hi).mass l x) →
      Q.weight = R.weight) ↔ #{i | m i = 0} ≤ 2 := by
  constructor
  · intro identify
    by_contra h
    have hit := (identification_iff_of_three_fair hp hp' m lo hi (by omega) 3 2).mp identify
    omega
  · intro fair Q R
    exact weight_eq_of_three_two Q R m lo hi fair

end PolicyIdentification.Hetero
