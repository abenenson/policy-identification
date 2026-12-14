module

public import PolicyIdentification.FourFeasibility
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Distinct routings near the identity with equal repeat-free laws

`four_repeat_free_near_one` realizes the four-label construction at each
positive call budget for any four distinct interior means.
-/

@[expose] public section
noncomputable section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Hetero

open Matrix Filter
open scoped Topology BigOperators

open Four

variable {p : ℝ}

-- First fix a small positive t, hence v = t². Only then choose z,
-- hence the radial scale u = t² z, from the corresponding neighborhood.
private theorem choose_parameters {good : ℝ × ℝ → Prop}
    (event : ∀ᶠ s in 𝓝 (0 : ℝ × ℝ), good s) :
    ∃ t z : ℝ, 0 < t ∧ 0 < z ∧ good (t, z) := by
  have step : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ z in 𝓝 (0 : ℝ), good (t, z) :=
    Filter.Eventually.curry_nhds event
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, next⟩ := (pos.and (step.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨z, hz, done⟩ := (pos.and (next.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t, z, ht, hz, done⟩

private theorem proposal_data {m h : Fin 4 → ℝ} (e : Fin 4 ≃ Fin 4)
    (hm : Ordered (m ∘ e)) (nz : pivot (m ∘ e) h ≠ 0)
    (t z : ℝ) (y : Controls) (sol : system (m ∘ e) h ((t, z), y) = 0) :
    Data m (proposal (m ∘ e) h e.symm 1 ((t, z), y))
      (proposal (m ∘ e) h e.symm (-1) ((t, z), y)) := by
  have eq := (system_data hm nz t z y sol).relabel e.symm
  have same : (m ∘ e) ∘ e.symm = m := by funext i; simp
  rw [same] at eq
  simpa only [proposal, one_mul, neg_one_mul] using eq

/-- For four distinct interior means there are distinct feasible channels
arbitrarily close to the identity with equal answer laws on every list
without repeats. The same pair works at every total budget. -/
theorem four_repeat_free_near_one (hp : 0 < p) (hp' : p < 1) (m : Fin 4 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m)
    {U : Set (Matrix (Fin 4) (Fin 4) ℝ)} (near : U ∈ 𝓝 1) :
    ∃ Q R : Routing (Fin 4) p, Q.channel ∈ U ∧ R.channel ∈ U ∧ Q.weight ≠ R.weight ∧
      ∀ t, LawAgree Q R m lo hi t 1 := by
  let e := Tuple.sort m
  let a := m ∘ e
  have hm : Ordered a := by
    refine ⟨(Tuple.monotone_sort m).strictMono_of_injective (inj.comp e.injective), fun i ↦ ?_⟩
    have l : 0 < 1 + a i := by dsimp [a]; linarith [lo (e i)]
    have r : 0 < 1 - a i := sub_pos.mpr (hi (e i))
    unfold Four.variance
    nlinarith [mul_pos l r]
  obtain ⟨h, hh, nz⟩ := exists_pivot hm
  obtain ⟨ψ, lim, sol⟩ := exists_controls hm nz
  have along : Tendsto (fun s ↦ (s, ψ s)) (𝓝 0) (𝓝 (0 : Parameters)) :=
    tendsto_id.prodMk_nhds lim
  have plus := along.eventually (eventually_feasible hm hh hp hp' e.symm 1 near)
  have minus := along.eventually (eventually_feasible hm hh hp hp' e.symm (-1) near)
  have sep := along.eventually (eventually_different hm h e.symm)
  obtain ⟨t, z, ht, hz, ok, left, right, diff⟩ :=
    choose_parameters (sol.and (plus.and (minus.and sep)))
  obtain ⟨l, Q, q⟩ := left ht hz
  obtain ⟨r, R, w⟩ := right ht hz
  refine ⟨Q, R, q.symm ▸ l, w.symm ▸ r, ?_, ?_⟩
  · intro eq
    apply diff ht hz
    rw [← q, ← w, Routing.ext eq]
  · have data : Data m Q.channel R.channel := by
      rw [q, w]
      exact proposal_data e hm nz t z _ ok
    exact data.lawAgree lo hi

end PolicyIdentification.Hetero
