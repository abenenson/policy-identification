module

public import PolicyIdentification.Active.FourPlayers

/-!
# Identification by isolating one unknown caller

Randomizing the substituted constants supplies the passive laws of the routing with those
rows removed. At budgets up to one third, two distinct roots then detect a single differing
row left outside the substituted set. Prefix designs can isolate the last differing row.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Active

open Finset Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- All strict initial segments in the natural order of the labels. -/
def prefixDesign (n : ℕ) : Finset (Finset (Fin n)) :=
  univ.image fun i : Fin n ↦ univ.filter (· < i)

/-- The chain on three players permits replacing player 0, or players 0 and 1 together. -/
def threeChain : Finset (Finset (Fin 3)) := {{0}, {0, 1}}

end PolicyIdentification.Active

namespace PolicyIdentification.Execution

open Active

/-- Prefix substitutions identify every finite routing at budget at most one third
exactly when two roots can be run. -/
theorem interpreter_prefix_chain {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1/3) (t r : ℕ) :
    (∀ Q R : Routing (Fin n) p, DesignRunAgree (prefixDesign n) Q R t r →
      Q.weight = R.weight) ↔ 2 ≤ t ∧ 1 ≤ r := by
  simp only [designRunAgree_iff]
  constructor
  · intro identify
    by_contra bad
    let a : Fin n := ⟨1, by omega⟩
    let b : Fin n := ⟨0, by omega⟩
    have lt : b < a := by change (0 : ℕ) < 1; decide
    have unc : ∀ J ∈ prefixDesign n, a ∈ J → b ∈ J := by
      intro J hJ ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt.trans (Finset.mem_filter.mp ha).2⟩
    obtain ⟨Q, R, diff, same⟩ := exists_uncovered_witness lt.ne' unc hp0
      (by linarith : p < 1) (t := t) (r := r) (by omega)
    exact diff (identify Q R same)
  · rintro ⟨ht, hr⟩ Q R h
    apply weight_eq_of_isolating_design h hp ht hr
    intro S nonempty
    let i := S.max' nonempty
    refine ⟨i, S.max'_mem nonempty, Finset.univ.filter (· < i),
      Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), by simp, ?_⟩
    intro j hj hji
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (S.le_max' j hj) hji⟩

/-- At call budget at most one third the three-player chain requires exactly two runs
with distinct roots allowed. -/
theorem interpreter_three_chain {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1/3) (t r : ℕ) :
    (∀ Q R : Routing (Fin 3) p, DesignRunAgree threeChain Q R t r → Q.weight = R.weight) ↔
      2 ≤ t ∧ 1 ≤ r := by
  simp only [designRunAgree_iff]
  constructor
  · intro identify
    by_contra bad
    have unc : ∀ J ∈ threeChain, (2 : Fin 3) ∈ J → (0 : Fin 3) ∈ J := by decide
    obtain ⟨Q, R, diff, same⟩ := exists_uncovered_witness (by decide : (2 : Fin 3) ≠ 0)
      unc hp0 (by linarith : p < 1) (t := t) (r := r) (by omega)
    exact diff (identify Q R same)
  · rintro ⟨ht, hr⟩ Q R h
    exact weight_eq_of_isolating_design h hp ht hr (by decide)

/-- On three labels every design with distinct membership patterns and a missing
ordered pair has the two-distinct-root cutoff at budgets up to one third. -/
theorem interpreter_three_design {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1/3)
    (𝒥 : Finset (Finset (Fin 3)))
    (separate : ∀ x y, x ≠ y → ¬ Twin 𝒥 x y)
    {a b : Fin 3} (hab : a ≠ b) (missing : ∀ J ∈ 𝒥, a ∈ J → b ∈ J) (t r : ℕ) :
    (∀ Q R : Routing (Fin 3) p, DesignRunAgree 𝒥 Q R t r → Q.weight = R.weight) ↔
      2 ≤ t ∧ 1 ≤ r := by
  have two : ¬ HasTwins 𝒥 := fun ⟨x,y,hxy,twin⟩ ↦ separate x y hxy twin
  have three : ¬ ThreeTwins 𝒥 := fun ⟨x,y,_,hxy,_,_,twin,_⟩ ↦ separate x y hxy twin
  have miss : ¬ PairCondition 𝒥 := by
    intro covered
    obtain ⟨J, hJ, ha, hb⟩ := covered b a hab.symm
    exact hb (missing J hJ ha)
  simpa only [RunIdentifies, ite_eq_right three, ite_eq_right two, ite_eq_right miss, ite_eq_left hp] using
    (classification_up_to_four (by decide) (by decide) 𝒥 hp0 (by linarith : p < 1) t r)

end PolicyIdentification.Execution
