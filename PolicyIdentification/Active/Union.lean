module

public import PolicyIdentification.Active.Chain

/-!
# A four-player design with two singleton substitutions

The general classification specializes to the two cuts at 0 and 1 and the joint cut at
0, 1 and 2. The inferred cut at 0 and 1 is the missing prefix.
-/

@[expose] public section
namespace PolicyIdentification.Execution

open Active Finset

/-- Two individual replacements and one simultaneous replacement on four labels. -/
def fourDesign : Finset (Finset (Fin 4)) := {{0}, {1}, {0,1,2}}

/-- Two different roots suffice for the four-label design: the first two singleton
experiments supply the missing pair cut in the prefix chain. -/
theorem interpreter_four_design {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1/3) (t r : ℕ) :
    RunIdentifies fourDesign p t r ↔ 2 ≤ t ∧ 1 ≤ r := by
  have three : ¬ ThreeTwins fourDesign := by unfold ThreeTwins Twin fourDesign; decide
  have two : ¬ HasTwins fourDesign := by unfold HasTwins Twin fourDesign; decide
  have miss : ¬ PairCondition fourDesign := by unfold PairCondition Covers fourDesign; decide
  simpa only [RunIdentifies, ite_eq_right three, ite_eq_right two, ite_eq_right miss, ite_eq_left hp] using
    (four_player_classification fourDesign hp0 (by linarith : p < 1) t r)

end PolicyIdentification.Execution
