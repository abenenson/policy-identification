module

public import PolicyIdentification.Active.Peeling

/-!
# Peeling separating families of substitution sets

A minimal membership pattern gives a caller covered against every other label. In a family
closed under unions, all other remaining rows can be forced together while leaving a minimal
one free. Thus the peeling theorem applies in every finite dimension.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Active

open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} {𝒥 : Finset (Finset ι)}

omit [Fintype ι] in
/-- Below the pattern of any label in a separating family there is a minimal one.
The last conclusion says that its caller is covered against every other target in `S`. -/
theorem exists_minimal_below (separates : ¬ HasTwins 𝒥) (S : Finset ι) {x : ι} (hx : x ∈ S) :
    ∃ i ∈ S, (∀ J ∈ 𝒥, i ∈ J → x ∈ J) ∧ ∀ k ∈ S, k ≠ i → Covers 𝒥 i k := by
  classical
  let pattern (i : ι) := 𝒥.filter fun J ↦ i ∈ J
  let lower := S.filter fun i ↦ pattern i ⊆ pattern x
  have xlow : x ∈ lower := mem_filter.mpr ⟨hx, Subset.rfl⟩
  obtain ⟨i, hil, least⟩ := exists_min_image lower (fun k ↦ (pattern k).card) ⟨x, xlow⟩
  obtain ⟨hiS, hix⟩ := mem_filter.mp hil
  refine ⟨i, hiS, fun J hJ hiJ ↦ (mem_filter.mp (hix (mem_filter.mpr ⟨hJ, hiJ⟩))).2, ?_⟩
  intro k hkS hki
  by_contra missing
  have sub : pattern k ⊆ pattern i := by
    intro J hJ
    obtain ⟨avail, hk⟩ := mem_filter.mp hJ
    exact mem_filter.mpr ⟨avail, by_contra fun hi ↦ missing ⟨J, avail, hk, hi⟩⟩
  have eq := eq_of_subset_of_card_le sub (least k (mem_filter.mpr ⟨hkS, sub.trans hix⟩))
  apply separates ⟨k, i, hki, ?_⟩
  intro J hJ
  have same : J ∈ pattern k ↔ J ∈ pattern i := eq ▸ Iff.rfl
  simpa [pattern, hJ] using same

/-- Any family that isolates one row of each nonempty set admits a full peeling certificate. -/
theorem peel_of_isolating
    (isolate : ∀ S : Finset ι, S.Nonempty → ∃ i ∈ S, ∃ J : Finset ι,
      (J = ∅ ∨ J ∈ 𝒥) ∧ i ∉ J ∧ ∀ j ∈ S, j ≠ i → j ∈ J) : Peel 𝒥 univ := by
  classical
  let known := univ.filter fun K ↦ Peel 𝒥 K
  have empty : ∅ ∈ known := mem_filter.mpr ⟨mem_univ _, Peel.base _ (by simp)⟩
  obtain ⟨K, hK, largest⟩ := exists_max_image known card ⟨∅, empty⟩
  have cert := (mem_filter.mp hK).2
  by_contra incomplete
  have some : Kᶜ.Nonempty := by
    by_contra! none
    have : K = univ := by simpa using congrArg (fun T : Finset ι ↦ Tᶜ) none
    exact incomplete (this ▸ cert)
  obtain ⟨i, hi, J, avail, free, force⟩ := isolate Kᶜ some
  have more := Peel.step K J i cert avail fun k hk hki ↦
    by_contra fun h ↦ hk (force k (mem_compl.mpr h) hki)
  have inKnown : K ∪ Jᶜ ∈ known := mem_filter.mpr ⟨mem_univ _, more⟩
  have eq := eq_of_subset_of_card_le (subset_union_left : K ⊆ K ∪ Jᶜ) (largest _ inKnown)
  exact (mem_compl.mp hi) (eq ▸ mem_union_right K (mem_compl.mpr free))

/-- Suppose every nonempty set of possibly differing rows can be reduced to one free row
by an available substitution (or left alone if it is a singleton). Two distinct roots
identify the routing whenever the call budget is at most one third. -/
theorem weight_eq_of_isolating_design {𝒥 : Finset (Finset ι)} {Q R : Routing ι p}
    {t r : ℕ} (h : DesignAgree 𝒥 Q R t r) (hp : p ≤ 1/3) (ht : 2 ≤ t) (hr : 1 ≤ r)
    (isolate : ∀ S : Finset ι, S.Nonempty → ∃ i ∈ S, ∃ J : Finset ι,
      (J = ∅ ∨ J ∈ 𝒥) ∧ i ∉ J ∧ ∀ j ∈ S, j ≠ i → j ∈ J) : Q.weight = R.weight :=
  weight_eq_of_peel (peel_of_isolating isolate) h ht hr hp

/-- Every union-closed design with distinct membership patterns is peelable. -/
theorem peel_of_union_closed (separates : ¬ HasTwins 𝒥)
    (closed : ∀ A ∈ 𝒥, ∀ B ∈ 𝒥, A ∪ B ∈ 𝒥) : Peel 𝒥 univ := by
  classical
  apply peel_of_isolating
  intro S nonempty
  obtain ⟨x, hx⟩ := nonempty
  obtain ⟨i, hi, _, cover⟩ := exists_minimal_below separates S hx
  let free := (insert ∅ 𝒥).filter fun J ↦ i ∉ J
  have empty : ∅ ∈ free := by simp [free]
  obtain ⟨J, hJ, largest⟩ := exists_max_image free card ⟨∅, empty⟩
  obtain ⟨avail, hiJ⟩ := mem_filter.mp hJ
  refine ⟨i, hi, J, mem_insert.mp avail, hiJ, ?_⟩
  intro k hk hki
  obtain ⟨A, hA, hkA, hiA⟩ := cover k hk hki
  have both : J ∪ A ∈ free := by
    apply mem_filter.mpr
    refine ⟨?_, fun h ↦ (mem_union.mp h).elim hiJ hiA⟩
    rcases mem_insert.mp avail with rfl | avail
    · simp [hA]
    · exact mem_insert_of_mem (closed J avail A hA)
  have eq := eq_of_subset_of_card_le (subset_union_left : J ⊆ J ∪ A) (largest _ both)
  exact eq ▸ mem_union_right J hkA

end PolicyIdentification.Active
