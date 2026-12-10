module

public import PolicyIdentification.Active.PairCondition
public import PolicyIdentification.Active.Interpreter

/-!
# The design ladder for actual stack executions

Substituting constant programs for the code of every player in `J` is, in the compiled
interpreter, the profile of the cut routing with the signs on `J` overwritten. The design ladder
therefore holds for the exact laws of real substituted runs.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Execution

open ProgramEquilibrium Finset
open scoped ENNReal BigOperators

variable {n : ℕ} {p : ℝ}

/-- Replace the code of every player in `J` by the constant program returning `c`. -/
noncomputable def substitute (P : Profile (OpenCalls n)) (J : Finset (Fin n))
    (c : Fin n → Bool) : Profile (OpenCalls n) :=
  fun j ↦ if j ∈ J then constant j (c j) else P j

/-- A one-player substitution is the library's code replacement. -/
theorem substitute_singleton (P : Profile (OpenCalls n)) (k : Fin n) (c : Fin n → Bool) :
    substitute P {k} c = ProgramEquilibrium.replace P k (constant k (c k)) := by
  funext j
  by_cases hj : j = k
  · subst hj
    simp [substitute, ProgramEquilibrium.replace]
  · simp [substitute, ProgramEquilibrium.replace, hj]

/-- Zeroing the rows of `J` and installing its bits compiles to code substitution on `J`. -/
theorem substitute_profile (Q : PolicyIdentification.Routing (Fin n) p) (s : Fin n → Bool)
    (J : Finset (Fin n)) (c : Fin n → Bool) :
    substitute (profile Q s) J c = profile (Active.cut Q J) (Active.mix J c s) := by
  classical
  funext j
  by_cases hj : j ∈ J
  · have hz : choice (Active.cut Q J) j = PMF.pure none := by
      apply PMF.ext
      intro o
      cases o <;> simp [choice, Active.cut, hj, PMF.pure_apply]
    simp only [substitute, hj, ↓reduceIte]
    apply install_congr_at
    simp only [policies, hz, PMF.pure_map, plan, Active.mix, hj, ↓reduceIte]
  · have hw : choice (Active.cut Q J) j = choice Q j := by
      apply PMF.ext
      intro o
      cases o <;> simp [choice, Active.cut, hj]
    have hs : plan (Active.mix J c s) j = plan s j := by
      funext o
      cases o <;> simp [plan, Active.mix, hj]
    simp only [substitute, hj, ↓reduceIte]
    apply install_congr_at
    simp only [policies, hw, hs]

/-- Install fair signs once, substitute constant programs on `J`, then execute the labelled
list with fresh machines. -/
noncomputable def designEpisode (Q : PolicyIdentification.Routing (Fin n) p) (J : Finset (Fin n))
    (c : Fin n → Bool) {K : Type*} [Fintype K] (labels : K → Fin n) (bits : K → Bool) : ℝ :=
  𝔼 s, (listReturns (substitute (profile Q s) J c) labels bits).toReal

/-- The operational experiment realizes the abstract substituted law. -/
theorem designEpisode_eq_setMass (Q : PolicyIdentification.Routing (Fin n) p)
    (J : Finset (Fin n)) (c : Fin n → Bool) {K : Type*} [Fintype K] (labels : K → Fin n)
    (bits : K → Bool) : designEpisode Q J c labels bits = Active.setMass Q J c labels bits := by
  unfold designEpisode Active.setMass conditionalMass
  simp only [substitute_profile, listReturns_eq_prod, ENNReal.toReal_prod, root_mass]

/-- Exact single-episode laws of all budgeted interpreter runs under a design: passive lists,
and lists run after substituting constant programs on one set of the design. -/
def DesignRunAgree (𝒥 : Finset (Finset (Fin n))) (Q R : PolicyIdentification.Routing (Fin n) p)
    (t r : ℕ) : Prop :=
  RunAgree Q R t r ∧
    ∀ J ∈ 𝒥, ∀ (c : Fin n → Bool) {m : ℕ} (labels : Fin m → Fin n), Allowed labels t r →
      ∀ bits, designEpisode Q J c labels bits = designEpisode R J c labels bits

theorem designRunAgree_iff (𝒥 : Finset (Finset (Fin n)))
    (Q R : PolicyIdentification.Routing (Fin n) p) (t r : ℕ) :
    DesignRunAgree 𝒥 Q R t r ↔ Active.DesignAgree 𝒥 Q R t r := by
  simp only [DesignRunAgree, Active.DesignAgree, runAgree_iff, designEpisode_eq_setMass]

/-- Uniform identification from interpreter root lists for this design and these budgets. -/
def RunIdentifies (𝒥 : Finset (Finset (Fin n))) (p : ℝ) (t r : ℕ) : Prop :=
  ∀ Q R : PolicyIdentification.Routing (Fin n) p, DesignRunAgree 𝒥 Q R t r → Q.weight = R.weight

/-- **The design ladder for interpreter runs.** For any design `𝒥` of simultaneous code
substitutions on `n ≥ 2` players:
* if three players are mutual twins, the passive cutoff `(4,3)` stands;
* if some two players are twins but no three are, `(2,2)` is sharp;
* if every ordered pair is covered, `(1,1)` is sharp;
* otherwise two runs are necessary and `(2,2)` suffices. -/
theorem interpreter_design_ladder (𝒥 : Finset (Finset (Fin n))) (hn : 2 ≤ n) (hp0 : 0 < p)
    (hp1 : p < 1) (t r : ℕ) :
    (Active.ThreeTwins 𝒥 → (RunIdentifies 𝒥 p t r ↔ 4 ≤ t ∧ 3 ≤ r)) ∧
    (¬Active.ThreeTwins 𝒥 → Active.HasTwins 𝒥 → (RunIdentifies 𝒥 p t r ↔ 2 ≤ t ∧ 2 ≤ r)) ∧
    (Active.PairCondition 𝒥 → (RunIdentifies 𝒥 p t r ↔ 1 ≤ t ∧ 1 ≤ r)) ∧
    (¬Active.HasTwins 𝒥 → ¬Active.PairCondition 𝒥 → ((2 ≤ t ∧ 2 ≤ r → RunIdentifies 𝒥 p t r) ∧ (RunIdentifies 𝒥 p t r → 2 ≤ t ∧ 1 ≤ r))) := by
  simp only [RunIdentifies, designRunAgree_iff]
  exact Active.design_ladder 𝒥 (by rw [Fintype.card_fin]; omega) hp0 hp1 t r

/-- **Pair condition for interpreter runs.** One run per episode identifies the routing exactly
when, for every ordered pair, some substitution replaces the second player while the first is
observed. -/
theorem interpreter_pair_condition (𝒥 : Finset (Finset (Fin n))) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ Q R : PolicyIdentification.Routing (Fin n) p,
      DesignRunAgree 𝒥 Q R 1 1 → Q.weight = R.weight) ↔
      Active.PairCondition 𝒥 := by
  rw [Active.pairCondition_iff]
  simp only [designRunAgree_iff]
  exact Active.pair_condition_iff 𝒥 hp0 hp1

end PolicyIdentification.Execution
