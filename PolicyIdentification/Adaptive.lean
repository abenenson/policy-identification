module

public import PolicyIdentification.Probe
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Adaptive leaf observations from fixed-list laws
-/

@[expose] public section
namespace PolicyIdentification

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An observer can stop, or choose the next root and branch on its returned bit. -/
inductive Experiment (ι : Type*) where
  | stop
  | query (i : ι) (child : Bool → Experiment ι)

namespace Experiment

/-- The requested answers determine a single labelled list if they reach an exact leaf. -/
def trace : Experiment ι → List Bool → Option (List (ι × Bool))
  | .stop, [] => some []
  | .stop, _ :: _ => none
  | .query _ _, [] => none
  | .query i child, b :: bs => ((child b).trace bs).map ((i, b) :: ·)

/-- Execute an adaptive tree at a fixed installation. Each query has fresh randomness. -/
noncomputable def conditionalLeaf (B : Matrix ι ι ℝ) (s : ι → Bool) :
    Experiment ι → List Bool → ℝ
  | .stop, [] => 1
  | .stop, _ :: _ => 0
  | .query _ _, [] => 0
  | .query i child, b :: bs => bitMass (mean B s i) b * conditionalLeaf B s (child b) bs

omit [DecidableEq ι] in
private theorem conditional_trace (B : Matrix ι ι ℝ) (s : ι → Bool)
    (T : Experiment ι) (bs : List Bool) :
    conditionalLeaf B s T bs = (T.trace bs).elim 0 (fun l ↦ conditionalMass B s
      (fun j ↦ (l.get j).1) (fun j ↦ (l.get j).2)) := by
  induction T generalizing bs with
  | stop => cases bs <;> simp [conditionalLeaf, trace, conditionalMass]
  | query i child ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [conditionalLeaf, trace, ih]
      cases (child b).trace bs with
      | none => simp
      | some l => simp [conditionalMass, Fin.prod_univ_succ]

/-- Admissibility holds on every leaf, including leaves of zero probability. -/
def Capped (T : Experiment ι) (t r : ℕ) : Prop :=
  ∀ bs l, T.trace bs = some l → Allowed (fun j ↦ (l.get j).1) t r

/-- Draw private coins independently of the installation. The seed chooses the
contingent tree before any answers arrive. A bounded experiment on finitely many
labels has finitely many possible such trees, even for a continuous original seed. -/
noncomputable def leafMass {Ω : Type*} (μ : PMF Ω) (plan : Ω → Experiment ι)
    (B : Matrix ι ι ℝ) (bs : List Bool) : ℝ :=
  ∑' c, (μ c).toReal * (𝔼 s, conditionalLeaf B s (plan c) bs)

/-- A randomized adaptive leaf is a private-coin mixture of fixed-list joint masses.
A requested answer sequence that misses the leaf contributes zero. -/
theorem leafMass_eq_mixture {Ω : Type*} (μ : PMF Ω) (plan : Ω → Experiment ι)
    (B : Matrix ι ι ℝ) (bs : List Bool) :
    leafMass μ plan B bs = ∑' c, (μ c).toReal * ((plan c).trace bs).elim 0
      (fun l ↦ jointMass B (fun j ↦ (l.get j).1) (fun j ↦ (l.get j).2)) := by
  unfold leafMass
  apply tsum_congr
  intro c
  simp_rw [conditional_trace]
  cases (plan c).trace bs <;> simp [jointMass]

/-- The same reduction transfers fixed-list agreement at any pair of budgets. -/
theorem leafMass_eq_of_agree {Ω : Type*} (μ : PMF Ω) (plan : Ω → Experiment ι)
    {B C : Matrix ι ι ℝ} {t r : ℕ} (hc : ∀ c, (plan c).Capped t r)
    (h : Agree B C t r) (bs : List Bool) : leafMass μ plan B bs = leafMass μ plan C bs := by
  rw [leafMass_eq_mixture, leafMass_eq_mixture]
  apply tsum_congr
  intro c
  cases ht : (plan c).trace bs with
  | none => rfl
  | some l => exact congrArg ((μ c).toReal * ·) (h _ (hc c bs l ht) _)

end Experiment

end PolicyIdentification
