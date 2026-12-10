module

public import PolicyIdentification.Active.Ladder

/-!
# The ladder for actual stack executions

The abstract substituted law is the law of real interpreter runs. The library's
`Execution.replace_profile` shows that substituting the constant program at `k` in the installed
profile is the compiled profile of the row-zeroed routing with the sign at `k` overwritten.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Execution

open ProgramEquilibrium Finset
open scoped ENNReal BigOperators

variable {n : ℕ} {p : ℝ}

/-- Install fair signs once, substitute the constant program `c` for the code of player `k`,
then execute the labelled list with fresh machines. -/
noncomputable def doEpisode (Q : PolicyIdentification.Routing (Fin n) p) (k : Fin n) (c : Bool)
    {J : Type*} [Fintype J] (labels : J → Fin n) (bits : J → Bool) : ℝ :=
  𝔼 s, (listReturns (ProgramEquilibrium.replace (profile Q s) k (constant k c)) labels bits).toReal

/-- The operational substituted experiment realizes the abstract substituted law. -/
theorem doEpisode_eq_doMass (Q : PolicyIdentification.Routing (Fin n) p) (k : Fin n) (c : Bool)
    {J : Type*} [Fintype J] (labels : J → Fin n) (bits : J → Bool) :
    doEpisode Q k c labels bits = Active.doMass Q k c labels bits := by
  unfold doEpisode Active.doMass conditionalMass
  simp only [replace_profile, listReturns_eq_prod, ENNReal.toReal_prod, root_mass]

/-- Exact single-episode laws of all budgeted interpreter runs: passive lists, and lists run
after substituting a constant program at one player of `I`. -/
def ActiveRunAgree (I : Finset (Fin n)) (Q R : PolicyIdentification.Routing (Fin n) p)
    (t r : ℕ) : Prop :=
  RunAgree Q R t r ∧
    ∀ k ∈ I, ∀ (c : Bool) {m : ℕ} (labels : Fin m → Fin n), Allowed labels t r →
      ∀ bits, doEpisode Q k c labels bits = doEpisode R k c labels bits

theorem activeRunAgree_iff (I : Finset (Fin n)) (Q R : PolicyIdentification.Routing (Fin n) p)
    (t r : ℕ) : ActiveRunAgree I Q R t r ↔ Active.SingleAgree I Q R t r := by
  simp only [ActiveRunAgree, Active.SingleAgree, runAgree_iff, doEpisode_eq_doMass]

/-- **Intervention ladder for interpreter runs.** Let `u = #Iᶜ` count the players whose code
cannot be substituted. The exact laws of all experiments with at most `t` runs per episode and
at most `r` at one player identify the routing if and only if: `1 ≤ t ∧ 1 ≤ r` at `u = 0`;
`2 ≤ t` and (`2 ≤ r`, or `1 ≤ r` and `p ≤ 1/3`) at `u = 1`; `2 ≤ t ∧ 2 ≤ r` at `u = 2`;
and the passive `4 ≤ t ∧ 3 ≤ r` at every `u ≥ 3`. -/
theorem interpreter_ladder (I : Finset (Fin n)) (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p < 1)
    (t r : ℕ) :
    (∀ Q R : PolicyIdentification.Routing (Fin n) p,
      ActiveRunAgree I Q R t r → Q.weight = R.weight) ↔
      if #Iᶜ = 0 then 1 ≤ t ∧ 1 ≤ r
      else if #Iᶜ = 1 then 2 ≤ t ∧ (2 ≤ r ∨ (1 ≤ r ∧ p ≤ 1/3))
      else if #Iᶜ = 2 then 2 ≤ t ∧ 2 ≤ r
      else 4 ≤ t ∧ 3 ≤ r := by
  simp only [activeRunAgree_iff]
  exact Active.ladder I (by rw [Fintype.card_fin]; omega) hp0 hp1 t r

/-- If every player's code can be substituted, one run per episode suffices. -/
theorem every_target (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p < 1) (t r : ℕ) :
    (∀ Q R : PolicyIdentification.Routing (Fin n) p,
      ActiveRunAgree univ Q R t r → Q.weight = R.weight) ↔ 1 ≤ t ∧ 1 ≤ r := by
  have h := interpreter_ladder (univ : Finset (Fin n)) hn hp0 hp1 t r
  simpa using h

/-- One substitutable player among three: two runs with a repeat, down from four with three. -/
theorem one_target_of_three (k : Fin 3) (hp0 : 0 < p) (hp1 : p < 1) (t r : ℕ) :
    (∀ Q R : PolicyIdentification.Routing (Fin 3) p,
      ActiveRunAgree {k} Q R t r → Q.weight = R.weight) ↔ 2 ≤ t ∧ 2 ≤ r := by
  have card : #({k} : Finset (Fin 3))ᶜ = 2 := by simp [Finset.card_compl]
  have h := interpreter_ladder {k} (by norm_num) hp0 hp1 t r
  rw [card] at h
  simpa using h

/-- One substitutable player among four or more leaves the passive cutoff in place. -/
theorem one_target_of_many (hn : 4 ≤ n) (k : Fin n) (hp0 : 0 < p) (hp1 : p < 1) (t r : ℕ) :
    (∀ Q R : PolicyIdentification.Routing (Fin n) p,
      ActiveRunAgree {k} Q R t r → Q.weight = R.weight) ↔ 4 ≤ t ∧ 3 ≤ r := by
  have card : #({k} : Finset (Fin n))ᶜ = n - 1 := by simp [Finset.card_compl]
  have h := interpreter_ladder {k} (by omega) hp0 hp1 t r
  rw [card] at h
  have h0 : ¬(n - 1 = 0) := by omega
  have h1 : ¬(n - 1 = 1) := by omega
  have h2 : ¬(n - 1 = 2) := by omega
  simpa [h0, h1, h2] using h

/-- Substitutions at all players but one: a repeat is needed exactly above one third. -/
theorem all_but_one_target (hn : 2 ≤ n) (z : Fin n) (hp0 : 0 < p) (hp1 : p < 1) (t r : ℕ) :
    (∀ Q R : PolicyIdentification.Routing (Fin n) p,
      ActiveRunAgree {z}ᶜ Q R t r → Q.weight = R.weight) ↔
        2 ≤ t ∧ (2 ≤ r ∨ (1 ≤ r ∧ p ≤ 1/3)) := by
  have h := interpreter_ladder ({z}ᶜ : Finset (Fin n)) hn hp0 hp1 t r
  simpa using h

end PolicyIdentification.Execution
