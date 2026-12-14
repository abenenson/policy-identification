module

public import PolicyIdentification.RepeatFree
public import PolicyIdentification.ThreeClassification

/-!
# Minimal routing budgets

`routing_diagram` classifies all budgets for at least two labels.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Hetero

open Matrix Finset Filter
open scoped BigOperators Topology Classical

variable {n : ℕ} {p : ℝ}


/-- The full passive routing diagram, including both three-label threshold endpoints. -/
theorem routing_diagram (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (m : Fin n → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (t r : ℕ) :
    IdentifiesAt p m lo hi t r ↔
      if 3 ≤ #{i | m i = 0} then 4 ≤ t ∧ 3 ≤ r
      else if n = 2 then
        if Function.Injective m then 1 ≤ t ∧ 1 ≤ r else 2 ≤ t ∧ 2 ≤ r
      else if h : n = 3 then
        if Function.Injective m then
          if p ≤ pstar (h ▸ m) then 2 ≤ t ∧ 1 ≤ r
          else if p ≤ pstar2 (h ▸ m) then (2 ≤ t ∧ 2 ≤ r) ∨ (3 ≤ t ∧ 1 ≤ r)
          else 2 ≤ t ∧ 2 ≤ r
        else if ∃ i j, m i ≠ m j then 2 ≤ t ∧ 2 ≤ r else 3 ≤ t ∧ 2 ≤ r
      else 3 ≤ t ∧ 2 ≤ r := by
  by_cases fair : 3 ≤ #{i | m i = 0}
  · rw [ite_eq_left fair]
    exact identifiesAt_iff_of_three_fair hp hp' m lo hi fair t r
  rw [ite_eq_right fair]
  by_cases two : n = 2
  · rw [ite_eq_left two]
    subst n
    split_ifs with inj
    · exact two_distinct_iff hp hp' m lo hi (inj.ne (by decide)) t r
    · apply two_equal_iff hp hp' m lo hi _ t r
      obtain ⟨i, j, eq, ne⟩ := Function.not_injective_iff.mp inj
      fin_cases i <;> fin_cases j <;> first | exact eq | exact eq.symm | exact (ne rfl).elim
  rw [ite_eq_right two]
  by_cases three : n = 3
  · subst n
    rw [dite_eq_left rfl]
    by_cases inj : Function.Injective m
    · rw [ite_eq_left inj]
      exact three_distinct_iff hp hp' m lo hi inj t r
    rw [ite_eq_right inj]
    by_cases nc : ∃ i j, m i ≠ m j
    · rw [ite_eq_left nc]
      obtain ⟨i, j, eq, ne⟩ := Function.not_injective_iff.mp inj
      exact three_tie_iff hp hp' m lo hi nc ⟨i, j, ne, eq⟩ t r
    rw [ite_eq_right nc]
    push Not at nc
    obtain ⟨a, rfl⟩ : ∃ a, m = fun _ ↦ a := ⟨m 0, funext fun i ↦ nc i 0⟩
    have nz : a ≠ 0 := by
      intro z
      apply fair
      simp [z]
    exact common_three_iff hp hp' a (lo 0) (hi 0) nz t r
  rw [dite_eq_right three]
  exact four_or_more_iff (by omega) hp hp' m lo hi (by omega) t r

end PolicyIdentification.Hetero
