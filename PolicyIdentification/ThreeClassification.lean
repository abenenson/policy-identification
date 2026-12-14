module

public import PolicyIdentification.ThreeConstruction
public import PolicyIdentification.HeteroThree

/-!
# Identification with three distinct means

`identifiesAt_three_one_iff` gives the exact cutoff for three distinct roots.
`pstar_le_pstar2` orders the thresholds, allowing equality. `three_distinct_iff`
classifies all budgets in the three regimes, including both endpoints.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Hetero

open Matrix Finset
open scoped BigOperators

variable {p : ℝ}

/-- Strictly above the second threshold, two different routings agree on
every ordered list of at most three distinct roots and every answer. -/
theorem exists_lawAgree_three_one_of_pstar2_lt (hp : 0 < p) (hp' : p < 1) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m)
    (above : pstar2 m < p) :
    ∃ Q R : Routing (Fin 3) p, Q.weight ≠ R.weight ∧ LawAgree Q R m lo hi 3 1 := by
  obtain ⟨i, j, k, l, h, T, ij, ik, jk, ab, bc, hl, hh, small, tp, wi, wj, wk, gap, val⟩ :=
    sorted_axis m lo hi inj
  let L := endpointOdds (m i) (m j) (m k) l h
  let H := endpointOdds (m k) (m j) (m i) h l
  change pstar2 m = min L H / (1 + min L H) at val
  have nonneg : 0 ≤ min L H := le_min (endpointOdds_nonneg hl hh) (endpointOdds_nonneg hh hl)
  have cheap : min L H < min (p / (1 - p)) 2 := by
    refine lt_min ?_ (min_endpointOdds_lt_two hl hh small ab bc)
    rw [val, div_lt_iff₀ (by linarith : 0 < 1 + min L H)] at above
    rw [lt_div_iff₀ (sub_pos.mpr hp')]
    linarith
  have pp := div_pos hp (sub_pos.mpr hp')
  rcases min_lt_iff.mp cheap with left | right
  · obtain ⟨r, s, u, v, strict, rel⟩ := exists_strict_endpoint hl hh pp gap left
    apply exists_lawAgree_of_strictRow hp' m lo hi inj ij ik jk strict
    rw [wi, wj, wk, rowRelation_scale _ _ _ _ _ _ _ _ _ _ _ tp.ne']
    exact rel
  · have rev : 0 < m k * m j * l - m k * m i + m j * m i * h := by linarith only [gap]
    obtain ⟨r, s, u, v, strict, rel⟩ := exists_strict_endpoint hh hl pp rev right
    apply exists_lawAgree_of_strictRow hp' m lo hi inj jk.symm ik.symm ij.symm strict
    rw [wk, wj, wi, rowRelation_scale _ _ _ _ _ _ _ _ _ _ _ tp.ne']
    exact rel

/-- On three labels with distinct means, the second threshold is inclusive. -/
theorem identifiesAt_three_one_iff (hp : 0 < p) (hp' : p < 1) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m) :
    IdentifiesAt p m lo hi 3 1 ↔ p ≤ pstar2 m := by
  refine ⟨fun id ↦ ?_, identifiesAt_three_one_of_le_pstar2 hp hp' m lo hi inj⟩
  by_contra! above
  obtain ⟨Q, R, diff, data⟩ := exists_lawAgree_three_one_of_pstar2_lt hp hp' m lo hi inj above
  exact diff (id Q R data)

/-- Between thresholds, including the upper endpoint, the identifying
budgets are exactly the upward closure of the two incomparable minima
`(2,2)` and `(3,1)`. -/
theorem identifiesAt_iff_of_between_thresholds (hp : 0 < p) (hp' : p < 1) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m)
    (lower : pstar m < p) (upper : p ≤ pstar2 m) (t r : ℕ) :
    IdentifiesAt p m lo hi t r ↔ (2 ≤ t ∧ 2 ≤ r) ∨ (3 ≤ t ∧ 1 ≤ r) := by
  constructor
  · intro id
    have ht : 2 ≤ t := by
      by_contra! small
      exact not_identifiesAt_one_of_three_labels hp hp' m lo hi r (id.mono (by omega) le_rfl)
    have fail : ¬ IdentifiesAt p m lo hi 2 1 := fun h ↦
      lower.not_ge ((identifiesAt_two_one_iff m lo hi inj hp').mp h)
    have hr : 1 ≤ r := by
      by_contra! small
      apply fail
      intro Q R data
      apply id Q R
      intro k l ok
      have zero : k = 0 := by
        by_contra nz
        let j : Fin k := ⟨0, Nat.pos_of_ne_zero nz⟩
        have pos : 0 < #{i | l i = l j} := card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
        have bound := pos.trans_le (ok.2 (l j))
        omega
      exact data l ⟨by omega, fun i ↦ (ok.2 i).trans small.le⟩
    by_cases big : 3 ≤ t
    · exact Or.inr ⟨big, hr⟩
    refine Or.inl ⟨ht, ?_⟩
    by_contra! small
    exact fail (id.mono (by omega) (by omega))
  · rintro (⟨ht, hr⟩ | ⟨ht, hr⟩)
    · exact (identifiesAt_two_two_of_nonconstant m lo hi ⟨0, 1, inj.ne (by decide)⟩).mono ht hr
    · exact (identifiesAt_three_one_of_le_pstar2 hp hp' m lo hi inj upper).mono ht hr

/-- The first threshold never exceeds the second. The two thresholds
may coincide, leaving no intermediate regime. -/
theorem pstar_le_pstar2 (m : Fin 3 → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    (inj : Function.Injective m) : pstar m ≤ pstar2 m := by
  have bounds : 0 < pstar m ∧ pstar m < 1 / 2 := by
    obtain ⟨b, i, ne, neg, ends, eq⟩ := pstar_axis m lo hi inj
    obtain ⟨pos, small, _⟩ := ends i ne
    have den := sub_pos.mpr (neg.trans pos)
    rw [eq, div_lt_iff₀ den]
    exact ⟨div_pos pos den, by linarith⟩
  have lt : pstar m < 1 := bounds.2.trans (by norm_num)
  have pair := (identifiesAt_two_one_iff m lo hi inj lt).mpr le_rfl
  exact (identifiesAt_three_one_iff bounds.1 lt m lo hi inj).mp (pair.mono (by decide) le_rfl)

/-- The complete budget diagram for three distinct interior means and every
`0 < p < 1`. The minimal budget is `(2,1)` through the first threshold.
Strictly above it and through the second threshold the minima are `(2,2)`
and `(3,1)`. Above the second threshold only `(2,2)` is minimal. -/
theorem three_distinct_iff (hp : 0 < p) (hp' : p < 1) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m) (t r : ℕ) :
    IdentifiesAt p m lo hi t r ↔
      if p ≤ pstar m then 2 ≤ t ∧ 1 ≤ r
      else if p ≤ pstar2 m then (2 ≤ t ∧ 2 ≤ r) ∨ (3 ≤ t ∧ 1 ≤ r)
      else 2 ≤ t ∧ 2 ≤ r := by
  have two (id : IdentifiesAt p m lo hi t r) : 2 ≤ t := by
    by_contra! small
    exact not_identifiesAt_one_of_three_labels hp hp' m lo hi r (id.mono (by omega) le_rfl)
  -- Each of the three labels can occur at most r times, even when t is larger.
  have cap (id : IdentifiesAt p m lo hi t r) {s : ℕ} (bound : 3 * r ≤ s) :
      IdentifiesAt p m lo hi s r := by
    intro Q R data
    apply id Q R
    intro k l ok
    have length : k ≤ 3 * r := by
      have count := card_eq_sum_card_fiberwise (f := l) (s := univ) (t := univ) (by simp)
      simpa using count.trans_le (sum_le_sum fun i _ ↦ ok.2 i)
    exact data l ⟨length.trans bound, ok.2⟩
  split_ifs with low middle
  · constructor
    · intro id
      refine ⟨two id, ?_⟩
      by_contra! zero
      exact not_identifiesAt_one_of_three_labels hp hp' m lo hi r (cap id (by omega))
    · rintro ⟨ht, hr⟩
      exact (identifiesAt_two_one_of_le_pstar m lo hi inj low).mono ht hr
  · exact identifiesAt_iff_of_between_thresholds hp hp' m lo hi inj (lt_of_not_ge low) middle t r
  · constructor
    · intro id
      refine ⟨two id, ?_⟩
      by_contra! small
      have three : IdentifiesAt p m lo hi 3 r := cap id (by omega)
      exact middle ((identifiesAt_three_one_iff hp hp' m lo hi inj).mp
        (three.mono le_rfl (by omega)))
    · rintro ⟨ht, hr⟩
      exact (identifiesAt_two_two_of_nonconstant m lo hi ⟨0, 1, inj.ne (by decide)⟩).mono ht hr

end PolicyIdentification.Hetero
