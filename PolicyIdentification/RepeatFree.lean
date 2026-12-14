module

public import PolicyIdentification.IsolatedBlocks
public import PolicyIdentification.FourCollision
public import PolicyIdentification.HeteroFour
public import PolicyIdentification.HeteroBudget

/-!
# The repeat-free obstruction from four labels on

`repeat_free_counterexample` gives one pair defeating every repeat-free
budget. With at most two fair labels, `four_or_more_iff` gives the exact
cutoff for every interior mean vector.
-/

@[expose] public section
noncomputable section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Hetero

open Finset
open scoped BigOperators Topology

variable {p : ℝ} {n : ℕ}

/-- With four or more labels, a single pair of different routings agrees
at every repeat-free budget. A tied pair suffices when present. Otherwise
use four distinct coordinates and let every other label stop immediately. -/
theorem repeat_free_counterexample (hn : 4 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (m : Fin n → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) :
    ∃ Q R : Routing (Fin n) p, Q.weight ≠ R.weight ∧ ∀ t, LawAgree Q R m lo hi t 1 := by
  by_cases inj : Function.Injective m
  · let e : Fin 4 ⊕ Fin (n - 4) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
    let a := fun i ↦ m (e (.inl i))
    have distinct : Function.Injective a := inj.comp (e.injective.comp Sum.inl_injective)
    obtain ⟨Q, R, _, _, diff, data⟩ := four_repeat_free_near_one hp hp' a
      (fun _ ↦ lo _) (fun _ ↦ hi _) distinct Filter.univ_mem
    let S : Routing (Fin (n - 4)) p :=
      ⟨0, by simp, by simp, by simpa using fun _ : Fin (n - 4) ↦ hp.le, hp'⟩
    refine ⟨Routing.sumAlong e Q S, Routing.sumAlong e R S, ?_, fun t ↦ ?_⟩
    · intro eq
      apply diff
      ext i j
      have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ ↦ B (e (.inl i)) (e (.inl j))) eq
      simpa [Routing.sumAlong] using h
    · exact LawAgree.sumAlong e m lo hi (data t) (fun _ _ _ ↦ rfl)
  · obtain ⟨i, j, eq, ne⟩ := Function.not_injective_iff.mp inj
    obtain ⟨Q, R, diff, data⟩ := tie_counterexample hp hp' m lo hi ⟨i, j, ne, eq⟩
    exact ⟨Q, R, diff, fun _ ↦ data (Or.inr le_rfl)⟩

/-- For every `0 < p < 1` and every interior mean vector on at least
four labels, no total number of runs suffices without repeats. -/
theorem not_identifiesAt_repeat_free (hn : 4 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (m : Fin n → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (t : ℕ) :
    ¬ IdentifiesAt p m lo hi t 1 := by
  obtain ⟨Q, R, diff, data⟩ := repeat_free_counterexample hn hp hp' m lo hi
  exact fun id ↦ diff (id Q R (data t))

/-- For every `0 < p < 1`, four or more labels with at most two fair
coordinates have the single minimal identifying budget `(3,2)`. -/
theorem four_or_more_iff (hn : 4 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (m : Fin n → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    (fair : #{i | m i = 0} ≤ 2) (t r : ℕ) :
    IdentifiesAt p m lo hi t r ↔ 3 ≤ t ∧ 2 ≤ r := by
  constructor
  · intro id
    constructor
    · by_contra! low
      obtain ⟨Q, R, diff, data⟩ := second_order_counterexample hn hp hp' m lo hi
      apply diff
      apply id Q R
      intro k l ok
      have hk : k ≤ 2 := ok.1.trans (by omega)
      exact data l ⟨hk, fun i ↦ (card_filter_le ..).trans (by simpa using hk)⟩
    · by_contra! low
      exact not_identifiesAt_repeat_free hn hp hp' m lo hi t (id.mono le_rfl (by omega))
  · rintro ⟨ht, hr⟩
    exact (identifiesAt_three_two_of_at_most_two_fair m lo hi fair).mono ht hr

end PolicyIdentification.Hetero
