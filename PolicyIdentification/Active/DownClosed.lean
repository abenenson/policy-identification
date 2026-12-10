module

public import PolicyIdentification.Active.OneSource

/-! # The exact budget for a design closed under subsets

Every available target can be forced alone. Thus two different labels can be twins only
if neither can be forced. In the separating, incompletely covering case there is exactly
one such label and every uncovered pair points to it.
-/

@[expose] public section
namespace PolicyIdentification.Execution
open Active Finset
open scoped Classical in
/-- The routing cutoff for every down-closed design in every finite size at least two. -/
theorem down_closed_classification {n : ℕ} (hn : 2 ≤ n) (𝒥 : Finset (Finset (Fin n)))
    (down : ∀ J ∈ 𝒥, ∀ K ⊆ J, K ∈ 𝒥) {p : ℝ} (hp : 0 < p) (hp' : p < 1) (t r : ℕ) :
    RunIdentifies 𝒥 p t r ↔
      if ThreeTwins 𝒥 then 4 ≤ t ∧ 3 ≤ r
      else if HasTwins 𝒥 then 2 ≤ t ∧ 2 ≤ r
      else if PairCondition 𝒥 then 1 ≤ t ∧ 1 ≤ r
      else 2 ≤ t ∧ (2 ≤ r ∨ (1 ≤ r ∧ p ≤ 1/3)) := by
  classical
  obtain ⟨three, two, full, _⟩ := interpreter_design_ladder 𝒥 hn hp hp' t r
  split_ifs with h3 h2 hc
  · exact three h3
  · exact two h3 h2
  · exact full hc
  · rw [pairCondition_iff] at hc
    push Not at hc
    obtain ⟨z, b, zb, unc⟩ := hc
    have single {x : Fin n} {J : Finset (Fin n)} (avail : J ∈ 𝒥) (mem : x ∈ J) :
        {x} ∈ 𝒥 := down J avail _ (singleton_subset_iff.mpr mem)
    have never : ∀ J ∈ 𝒥, z ∉ J := fun J hJ hz ↦
      zb.symm (mem_singleton.mp (unc _ (single hJ hz) (mem_singleton_self z)))
    apply interpreter_design_one_target 𝒥 z _ zb unc hp hp' t r
    intro caller target ne tz
    by_cases avail : {target} ∈ 𝒥
    · exact ⟨{target}, avail, by simp, by simpa using ne⟩
    · exact False.elim (h2 ⟨target,z,tz, fun J hJ ↦
        ⟨fun mem ↦ (avail (single hJ mem)).elim, fun mem ↦ (never J hJ mem).elim⟩⟩)

end PolicyIdentification.Execution
