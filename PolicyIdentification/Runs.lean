module

public import PolicyIdentification.Compile
public import PolicyIdentification.Boundary
public import ProgramEquilibrium.IndependentRoots

/-! # Repeated interpreter runs at a shared hidden installation -/

@[expose] public section
namespace PolicyIdentification.Execution

open ProgramEquilibrium Finset
open scoped ENNReal BigOperators

variable {n : ℕ} {p : ℝ} (Q : PolicyIdentification.Routing (Fin n) p)

open MeasureTheory

local instance : MeasurableSpace (Config n) := ⊤

variable {J : Type*} [Fintype J]

/-- Independent machine configurations at time t, one factor per invocation. The list
may request one player several times. All factors execute the same installed profile. -/
noncomputable def listAtTime {G : Network n} (P : Profile G) (labels : J → Fin n)
    (bits : J → Bool) (t : ℕ) : ℝ≥0∞ :=
  Measure.pi (fun j ↦ (atTime P (enter (labels j) []) t).toMeasure)
    (Set.univ.pi fun j ↦ {Config.done (bits j)})

/-- Product-measure evaluation at a common finite horizon. -/
theorem listAtTime_eq_prod {G : Network n} (P : Profile G) (labels : J → Fin n)
    (bits : J → Bool) (t : ℕ) :
    listAtTime P labels bits t = ∏ j, atTime P (enter (labels j) []) t (.done (bits j)) := by
  rw [listAtTime, Measure.pi_pi]
  exact prod_congr rfl fun j _ ↦ PMF.toMeasure_apply_singleton _ _ trivial

/-- Eventual mass of simultaneous prescribed returns from independent fresh machines. -/
noncomputable def listReturns {G : Network n} (P : Profile G) (labels : J → Fin n)
    (bits : J → Bool) : ℝ≥0∞ := ⨆ t, listAtTime P labels bits t

/-- A finite family of returns has a common horizon, also when several roots share a label. -/
theorem listReturns_eq_prod {G : Network n} (P : Profile G) (labels : J → Fin n)
    (bits : J → Bool) : listReturns P labels bits = ∏ j, mass P (labels j) (bits j) := by
  classical
  simp only [listReturns, listAtTime_eq_prod]
  generalize (univ : Finset J) = U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert j U hj ih =>
    simp only [prod_insert hj]
    rw [← ih, ← result_mass_enter, resultMass, ENNReal.iSup_mul]
    simp_rw [ENNReal.mul_iSup]
    apply le_antisymm
    · exact iSup_le fun t ↦ le_iSup_of_le t (le_iSup_of_le t le_rfl)
    · refine iSup_le fun t ↦ iSup_le fun u ↦ le_iSup_of_le (max t u) ?_
      apply mul_le_mul'
      · exact at_time_mono P _ _ (le_max_left ..)
      · exact prod_le_prod fun k _ ↦ at_time_mono P _ _ (le_max_right ..)

/-- Draw the fair installation once for the whole episode, then execute the labelled list. -/
noncomputable def episode (labels : J → Fin n) (bits : J → Bool) : ℝ :=
  𝔼 s, (listReturns (profile Q s) labels bits).toReal

/-- The operational experiment realizes the abstract joint law, including all repetitions. -/
theorem episode_eq_jointMass (labels : J → Fin n) (bits : J → Bool) :
    episode Q labels bits = PolicyIdentification.jointMass Q.channel labels bits := by
  unfold episode PolicyIdentification.jointMass conditionalMass
  simp only [listReturns_eq_prod, ENNReal.toReal_prod, root_mass]

/-- Passive observations are the exact single-episode laws of all budgeted interpreter runs. -/
def RunAgree (R : PolicyIdentification.Routing (Fin n) p) (t r : ℕ) : Prop :=
  ∀ {k : ℕ} (labels : Fin k → Fin n), Allowed labels t r → ∀ bits,
    episode Q labels bits = episode R labels bits

/-- The interpreter and probe model induce identical observational equivalence relations. -/
theorem runAgree_iff (R : PolicyIdentification.Routing (Fin n) p) (t r : ℕ) :
    RunAgree Q R t r ↔ Agree Q.channel R.channel t r := by
  simp only [RunAgree, Agree, episode_eq_jointMass]

/-- Sufficient budgets identify the weights directly from interpreter observations. -/
theorem weight_eq_of_runAgree (R : PolicyIdentification.Routing (Fin n) p) {t r : ℕ}
    (ht : 4 ≤ t) (hr : 3 ≤ r) (h : RunAgree Q R t r) : Q.weight = R.weight :=
  weight_eq_of_agree Q R ht hr ((runAgree_iff Q R t r).mp h)

/-- All fixed-list interpreter laws identify the labelled routing precisely when the
observer can run four roots with up to three runs at a label, for independent fair signs. -/
theorem interpreter_identification_iff (hn : 3 ≤ n) (hp : 0 < p) (hp' : p < 1) (t r : ℕ) :
    (∀ Q R : PolicyIdentification.Routing (Fin n) p,
      RunAgree Q R t r → Q.weight = R.weight) ↔ 4 ≤ t ∧ 3 ≤ r := by
  simpa only [runAgree_iff] using identification_iff hn hp hp' t r

/-- Restricting to rational edge weights gives the same interpreter cutoff. -/
theorem interpreter_identification_iff_rational (hn : 3 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (t r : ℕ) :
    (∀ Q R : PolicyIdentification.Routing (Fin n) p, (∀ i j, ∃ w : ℚ, Q.weight i j = w) →
      (∀ i j, ∃ w : ℚ, R.weight i j = w) → RunAgree Q R t r → Q.weight = R.weight) ↔
      4 ≤ t ∧ 3 ≤ r := by
  simpa only [runAgree_iff] using identification_iff_rational hn hp hp' t r

end PolicyIdentification.Execution
