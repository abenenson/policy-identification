module

public import PolicyIdentification.Skew
public import PolicyIdentification.Active.Pair

/-!
# Sharp budgets for two labels and an obstruction from a tied pair

`two_distinct_iff` and `two_equal_iff` classify all two-label budgets.
`tie_counterexample` works in any dimension, for each prescribed product law.
`common_three_iff` gives the three-label common-mean case.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Hetero

open Matrix Finset
open scoped BigOperators

variable {n : ℕ} {p : ℝ}

/-- Identification at a total and per-label budget under a fixed product law. -/
def IdentifiesAt (p : ℝ) (m : Fin n → ℝ) (lo : ∀ i, -1 < m i)
    (hi : ∀ i, m i < 1) (t r : ℕ) : Prop :=
  ∀ Q R : Routing (Fin n) p, LawAgree Q R m lo hi t r → Q.weight = R.weight

/-- Enlarging either cap preserves identification. -/
theorem IdentifiesAt.mono {m : Fin n → ℝ} {lo : ∀ i, -1 < m i} {hi : ∀ i, m i < 1}
    {s u t r : ℕ} (id : IdentifiesAt p m lo hi s u) (ht : s ≤ t) (hr : u ≤ r) :
    IdentifiesAt p m lo hi t r := by
  intro Q R data
  exact id Q R fun l ok ↦ data l ⟨ok.1.trans ht, fun i ↦ (ok.2 i).trans hr⟩

/-- Three labels with a common nonzero sign mean have the common-bias cutoff. -/
theorem common_three_iff (hp : 0 < p) (hp' : p < 1) (a : ℝ) (lo : -1 < a) (hi : a < 1)
    (ha : a ≠ 0) (t r : ℕ) :
    IdentifiesAt p (fun _ : Fin 3 ↦ a) (fun _ ↦ lo) (fun _ ↦ hi) t r ↔ 3 ≤ t ∧ 2 ≤ r := by
  exact Skew.identification_iff (n := 3) le_rfl hp hp' a lo hi ha t r

/-- On two labels, opposite one-edge routings give identical observations
whenever either budget cap is zero. -/
theorem empty_budget_counterexample (hp : 0 < p) (hp' : p < 1) (m : Fin 2 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) :
    ∃ Q R : Routing (Fin 2) p, Q.weight ≠ R.weight ∧
      ∀ {t r : ℕ}, t = 0 ∨ r = 0 → LawAgree Q R m lo hi t r := by
  let Q := Active.pairNet (0 : Fin 2) 1 (by decide) p 0 hp.le le_rfl le_rfl hp.le hp'
  let R := Active.pairNet (0 : Fin 2) 1 (by decide) 0 p le_rfl hp.le hp.le le_rfl hp'
  refine ⟨Q, R, ?_, ?_⟩
  · intro eq
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) eq
    simp only [Q, R, Active.pairNet_weight_xy] at e
    exact hp.ne' e
  · intro t r low k l ok x
    have zero : k = 0 := by
      rcases low with ht | hr
      · exact Nat.eq_zero_of_le_zero (ht ▸ ok.1)
      by_contra nz
      let j : Fin k := ⟨0, Nat.pos_of_ne_zero nz⟩
      have pos : 0 < #{i | l i = l j} := card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      exact (not_lt_of_ge (ok.2 (l j))) (hr.symm ▸ pos)
    subst k
    simp [HiddenLaw.episode, Execution.listReturns_eq_prod]

/-- With two distinct means the singleton means determine both channel rows. -/
theorem two_distinct_iff (hp : 0 < p) (hp' : p < 1) (m : Fin 2 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (h : m 0 ≠ m 1) (t r : ℕ) :
    IdentifiesAt p m lo hi t r ↔ 1 ≤ t ∧ 1 ≤ r := by
  constructor
  · intro id
    by_contra! low
    obtain ⟨Q, R, diff, data⟩ := empty_budget_counterexample hp hp' m lo hi
    exact diff (id Q R (data (by omega)))
  · rintro ⟨ht, hr⟩ Q R data
    have hv := data.means ht hr
    apply Q.weight_eq_of_channel_eq
    ext i j
    have eq := congrFun hv i
    have a := Q.row_sum_channel i
    have b := R.row_sum_channel i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at eq a b
    have same : Q.channel i 0 = R.channel i 0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr h)
      linear_combination eq - m 1 * a + m 1 * b
    fin_cases j
    · exact same
    · change Q.channel i 1 = R.channel i 1
      linarith

-- Only one return can depend on the caller's routing decision.
private theorem prod_mixture {k : ℕ} (f g : Fin k → ℝ) (q : ℝ)
    (one : ∀ i j, f i ≠ g i → f j ≠ g j → i = j) :
    (∏ i, ((1 - q) * f i + q * g i)) = (1 - q) * ∏ i, f i + q * ∏ i, g i := by
  have same (i) (h : f i = g i) : (1 - q) * f i + q * g i = f i := by rw [h]; ring
  by_cases diff : ∃ i, f i ≠ g i
  · obtain ⟨i, hi⟩ := diff
    have rest (j) (hj : j ∈ univ.erase i) : f j = g j := by
      by_contra ne
      exact (ne_of_mem_erase hj) (one j i ne hi)
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ f (mem_univ i),
      ← mul_prod_erase _ g (mem_univ i)]
    rw [prod_congr rfl (fun j hj ↦ same j (rest j hj)), ← prod_congr rfl rest]
    ring
  · push Not at diff
    rw [prod_congr rfl (fun j _ ↦ same j (diff j)), funext diff]
    ring

private noncomputable def readBits {k : ℕ} (l : Fin k → Fin n) (x : Fin k → Bool)
    (s : Fin n → Bool) := ∏ h, bitMass (sign (s (l h))) (x h)

-- In an isolated one-way pair the cross Gram entry is the probability of
-- copying. Conditional on copying, both labels read the same installed bit.
private theorem oneWay_mass (hp : 0 < p) (hp' : p < 1) {i j : Fin n} (ne : i ≠ j)
    {k : ℕ} (l : Fin k → Fin n) (inj : Function.Injective l) (x : Fin k → Bool)
    (s : Fin n → Bool) :
    let Q := Active.pairNet i j ne p 0 hp.le le_rfl le_rfl hp.le hp'
    let q := probeGram Q.channel i j
    conditionalMass Q.channel s l x =
      (1 - q) * readBits l x s + q * readBits l x (Function.update s i (s j)) := by
  intro Q q
  have gram : q = p := by simp [q, Q, Active.pairNet_gram]
  rw [gram]
  let f h := bitMass (sign (s (l h))) (x h)
  let g h := bitMass (sign ((Function.update s i (s j)) (l h))) (x h)
  have active (h) (diff : f h ≠ g h) : l h = i := by
    by_contra hh
    simp [f, g, hh] at diff
  have one (a b) (ha : f a ≠ g a) (hb : f b ≠ g b) : a = b :=
    inj ((active a ha).trans (active b hb).symm)
  change (∏ h, bitMass (mean Q.channel s (l h)) (x h)) =
    (1 - p) * ∏ h, f h + p * ∏ h, g h
  rw [← prod_mixture f g p one]
  apply prod_congr rfl
  intro h _
  change bitMass ((Q.channel *ᵥ (sign ∘ s)) (l h)) (x h) = _
  dsimp only [Q]
  rw [Active.pairNet_reward]
  by_cases a : l h = i
  · simp only [f, g, bitMass, a, ite_true, Function.comp_apply, sub_zero, mul_one, mul_zero,
      div_one, Function.update_self]
    ring
  · simp only [f, g, ite_eq_right a, Function.comp_apply, Function.update_of_ne a]
    by_cases b : l h = j
    · simp only [b, ite_true, sub_zero, one_mul, zero_mul, add_zero, mul_zero, div_one]
      ring
    · rw [ite_eq_right b]
      ring

private theorem average_copy_eq (m : Fin n → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    {i j : Fin n} (ne : i ≠ j) (same : m i = m j) (f : (Fin n → Bool) → ℝ) :
    (∑ s, (law m lo hi).mass s * f (Function.update s i (s j))) =
      ∑ s, (law m lo hi).mass s * f (Function.update s j (s i)) := by
  let e := Equiv.swap i j
  have fixed (a) : m (e a) = m a := by
    by_cases ai : a = i
    · simp [e, ai, same]
    by_cases aj : a = j
    · simp [e, aj, same]
    rw [show e a = a from Equiv.swap_apply_of_ne_of_ne ai aj]
  apply Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool))
  intro s
  change _ = (law m lo hi).mass (s ∘ e) * f (Function.update (s ∘ e) j ((s ∘ e) i))
  have mass : (law m lo hi).mass s = (law m lo hi).mass (s ∘ e) := by
    change (∏ a, bitMass (m a) (s a)) = _
    rw [← Equiv.prod_comp e]
    simp only [fixed]
    rfl
  have copy : Function.update s i (s j) = Function.update (s ∘ e) j ((s ∘ e) i) := by
    funext a
    by_cases ai : a = i
    · simp [e, ai, ne]
    by_cases aj : a = j
    · simp [e, aj, ne.symm]
    simp [e, ai, aj, Equiv.swap_apply_of_ne_of_ne ai aj]
  rw [mass, copy]

/-- With a tied pair, reversing an isolated edge defeats all repeat-free budgets.
The same pair of routings works for all total caps. -/
theorem tie_counterexample (hp : 0 < p) (hp' : p < 1) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (tie : ∃ i j, i ≠ j ∧ m i = m j) :
    ∃ Q R : Routing (Fin n) p, Q.weight ≠ R.weight ∧
      ∀ {t r : ℕ}, t ≤ 1 ∨ r ≤ 1 → LawAgree Q R m lo hi t r := by
  obtain ⟨i, j, ne, same⟩ := tie
  let Q := Active.pairNet i j ne p 0 hp.le le_rfl le_rfl hp.le hp'
  let R := Active.pairNet j i ne.symm p 0 hp.le le_rfl le_rfl hp.le hp'
  refine ⟨Q, R, ?_, ?_⟩
  · intro eq
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) eq
    simp [Q, R, Active.pairNet, ne, hp.ne'] at h
  intro t r low k l ok x
  have inj : Function.Injective l := by
    intro a b h
    have cap : #{z | l z = l b} ≤ 1 := by
      rcases low with ht | hr
      · exact (card_filter_le ..).trans (by simpa using ok.1.trans ht)
      · exact (ok.2 _).trans hr
    exact card_le_one_iff.mp cap (mem_filter.mpr ⟨mem_univ _, h⟩)
      (mem_filter.mpr ⟨mem_univ _, rfl⟩)
  have gram : probeGram Q.channel i j = probeGram R.channel j i := by
    simp [Q, R, Active.pairNet_gram]
  have mix (P : Routing (Fin n) p) (a b : Fin n)
      (e : ∀ s, conditionalMass P.channel s l x =
        (1 - probeGram Q.channel i j) * readBits l x s +
          probeGram Q.channel i j * readBits l x (Function.update s a (s b))) :
      HiddenLaw.episode P (law m lo hi).mass l x =
        (1 - probeGram Q.channel i j) * HiddenLaw.average (law m lo hi) (readBits l x) +
        probeGram Q.channel i j * ∑ s, (law m lo hi).mass s *
          readBits l x (Function.update s a (s b)) := by
    simp only [HiddenLaw.episode, Execution.listReturns_eq_prod, ENNReal.toReal_prod,
      Execution.root_mass]
    change (∑ s, (law m lo hi).mass s * conditionalMass P.channel s l x) = _
    simp only [e, HiddenLaw.average, mul_add, sum_add_distrib, mul_sum]
    congr 1 <;> exact sum_congr rfl fun _ _ ↦ mul_left_comm ..
  rw [mix Q i j (oneWay_mass hp hp' ne l inj x),
    mix R j i (by rw [gram]; exact oneWay_mass hp hp' ne.symm l inj x),
    average_copy_eq m lo hi ne same (readBits l x)]

/-- With equal means, two labels require and suffice with two runs allowing a repeat. -/
theorem two_equal_iff (hp : 0 < p) (hp' : p < 1) (m : Fin 2 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (h : m 0 = m 1) (t r : ℕ) :
    IdentifiesAt p m lo hi t r ↔ 2 ≤ t ∧ 2 ≤ r := by
  constructor
  · intro id
    by_contra! low
    obtain ⟨Q, R, diff, data⟩ := tie_counterexample hp hp' m lo hi ⟨0, 1, by decide, h⟩
    exact diff (id Q R (data (by omega)))
  · rintro ⟨ht, hr⟩ Q R data
    apply HiddenLaw.two_player_recovery Q R (law m lo hi) (law m lo hi)
    · unfold HiddenLaw.disagreement
      apply sum_pos'
      · intro s _
        split
        · exact le_rfl
        · exact (law_mass_pos m lo hi s).le
      · refine ⟨![false, true], mem_univ _, ?_⟩
        rw [ite_eq_right (by decide)]
        exact law_mass_pos m lo hi _
    · intro i j
      apply data
      exact ⟨ht, fun a ↦ (card_filter_le ..).trans (by simpa using hr)⟩

end PolicyIdentification.Hetero
