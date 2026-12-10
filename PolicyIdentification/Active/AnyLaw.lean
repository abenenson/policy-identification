module

public import PolicyIdentification.Active.DesignInterpreter
public import PolicyIdentification.HiddenLaw

/-!
# Substitutions do not need to know the installation law

Passive identification depends on the law of the hidden signs: the fair cutoff is `(4,3)`, a
common known bias lowers it, and an unknown correlated law can destroy it. Single substituted
runs are different. Changing the substituted constants shifts each answer mean by a signed sum
of absorption probabilities, whatever the law of the untouched signs. Under the pair condition
these shifts identify the routing, even when the two candidate networks carry different,
unknown, correlated installation laws.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Active

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Substituted law of a fixed root list when the hidden signs follow the weights `w`. -/
noncomputable def setMassLaw (Q : Routing ι p) (w : (ι → Bool) → ℝ) (J : Finset ι)
    (c : ι → Bool) {K : Type*} [Fintype K] (labels : K → ι) (bits : K → Bool) : ℝ :=
  ∑ s, w s * conditionalMass (cut Q J).channel (mix J c s) labels bits

/-- Under any installation law, one substituted run reads the signed absorption sum plus an
offset that does not depend on the substituted constants. -/
theorem setMassLaw_single (Q : Routing ι p) (w : (ι → Bool) → ℝ) (hw : ∑ s, w s = 1)
    (J : Finset ι) (c : ι → Bool) (j : ι) :
    setMassLaw Q w J c ![j] ![true] =
      (1 + ∑ h, (cut Q J).channel j h * (if h ∈ J then sign (c h) else 0) +
        ∑ s, w s * ∑ h, (cut Q J).channel j h * (if h ∈ J then 0 else sign (s h))) / 2 := by
  have split (s : ι → Bool) : mean (cut Q J).channel (mix J c s) j =
      ∑ h, (cut Q J).channel j h * (if h ∈ J then sign (c h) else 0) +
        ∑ h, (cut Q J).channel j h * (if h ∈ J then 0 else sign (s h)) := by
    unfold mean mix
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hh : h ∈ J <;> simp [hh]
  have one (s : ι → Bool) :
      conditionalMass (cut Q J).channel (mix J c s) ![j] ![true] =
        (1 + mean (cut Q J).channel (mix J c s) j) / 2 := by
    simp [conditionalMass, bitMass, sign]
  unfold setMassLaw
  simp only [one, split]
  have term (s : ι → Bool) (a b : ℝ) : w s * ((1 + (a + b)) / 2) =
      (w s * (1 + a) + w s * b) / 2 := by ring
  simp only [term, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]

/-- Two constant patterns isolate one absorption probability. -/
theorem absorb_diff (P : Routing ι p) (J : Finset ι) (j : ι) {k : ι} (hk : k ∈ J) :
    (∑ h, (cut P J).channel j h * (if h ∈ J then sign (decide (h = k)) else 0)) -
      ∑ h, (cut P J).channel j h * (if h ∈ J then sign false else 0) =
        2 * (cut P J).channel j k := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · simp [hk, sign]
    ring
  · intro h _ hh
    by_cases hJ' : h ∈ J <;> simp [hJ', hh, sign]
  · simp

/-- **Law-free identification.** Under the pair condition, the laws of single substituted runs
identify the routing for arbitrary, possibly different, installation laws on the two sides. -/
theorem weight_eq_of_covered_any_law {𝒥 : Finset (Finset ι)} {Q R : Routing ι p}
    (w w' : (ι → Bool) → ℝ) (hw : ∑ s, w s = 1) (hw' : ∑ s, w' s = 1)
    (h : ∀ J ∈ 𝒥, ∀ (c : ι → Bool) (j : ι),
      setMassLaw Q w J c ![j] ![true] = setMassLaw R w' J c ![j] ![true])
    (hcov : ∀ a b, a ≠ b → ∃ J ∈ 𝒥, a ∈ J ∧ b ∉ J) : Q.weight = R.weight := by
  apply Q.weight_eq_of_hit_eq
  apply hit_eq_of_covered _ hcov
  intro J hJ j k hk
  have e1 := h J hJ (fun i ↦ decide (i = k)) j
  have e0 := h J hJ (fun _ ↦ false) j
  rw [setMassLaw_single Q w hw, setMassLaw_single R w' hw'] at e1 e0
  have dq := absorb_diff Q J j hk
  have dr := absorb_diff R J j hk
  linarith

end PolicyIdentification.Active

namespace PolicyIdentification.Execution

open ProgramEquilibrium Finset
open scoped ENNReal BigOperators

variable {n : ℕ} {p : ℝ}

/-- Install the signs once from the law `w`, substitute constant programs on `J`, then execute
the labelled list with fresh machines. -/
noncomputable def lawDesignEpisode (Q : PolicyIdentification.Routing (Fin n) p)
    (w : (Fin n → Bool) → ℝ) (J : Finset (Fin n)) (c : Fin n → Bool) {K : Type*} [Fintype K]
    (labels : K → Fin n) (bits : K → Bool) : ℝ :=
  ∑ s, w s * (listReturns (substitute (profile Q s) J c) labels bits).toReal

theorem lawDesignEpisode_eq (Q : PolicyIdentification.Routing (Fin n) p)
    (w : (Fin n → Bool) → ℝ) (J : Finset (Fin n)) (c : Fin n → Bool) {K : Type*} [Fintype K]
    (labels : K → Fin n) (bits : K → Bool) :
    lawDesignEpisode Q w J c labels bits = Active.setMassLaw Q w J c labels bits := by
  unfold lawDesignEpisode Active.setMassLaw conditionalMass
  simp only [substitute_profile, listReturns_eq_prod, ENNReal.toReal_prod, root_mass]

/-- **Law-free pair condition for interpreter runs.** If every ordered pair is covered by the
design, the laws of single substituted runs identify the routing, whatever the installation
laws of the two candidate networks. -/
theorem interpreter_pair_condition_any_law (𝒥 : Finset (Finset (Fin n)))
    (hcov : Active.PairCondition 𝒥)
    (Q R : PolicyIdentification.Routing (Fin n) p) (v v' : HiddenLaw.Law n)
    (h : ∀ J ∈ 𝒥, ∀ (c : Fin n → Bool) (j : Fin n),
      lawDesignEpisode Q v.mass J c ![j] ![true] = lawDesignEpisode R v'.mass J c ![j] ![true]) :
    Q.weight = R.weight := by
  simp only [lawDesignEpisode_eq] at h
  exact Active.weight_eq_of_covered_any_law v.mass v'.mass v.total v'.total h ((Active.pairCondition_iff 𝒥).mp hcov)

end PolicyIdentification.Execution
