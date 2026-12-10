module

public import PolicyIdentification.Active.Separating
public import PolicyIdentification.Active.PairCut

/-!
# Complete classification of substitution designs on four players

At least one inclusion-minimal membership pattern gives a known row. If three rows differ,
the fourth player is the unique minimal pattern and occurs in no proper cut. Any proper cut
of two differing rows isolates the third. Without such a cut, separation forces two actual
singleton cuts; their joint cut has observable cross moments by `pair_cut_cross`.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Active

open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Distinct patterns suffice at (2,1) in every size up to four, including at one third. -/
theorem weight_eq_of_at_most_four {𝒥 : Finset (Finset ι)} (size : Fintype.card ι ≤ 4)
    (separates : ¬ HasTwins 𝒥) {Q R : Routing ι p} {t r : ℕ} (h : DesignAgree 𝒥 Q R t r)
    (ht : 2 ≤ t) (hr : 1 ≤ r) (hp : p ≤ 1/3) : Q.weight = R.weight := by
  classical
  let S := univ.filter fun i ↦ Q.weight i ≠ R.weight i
  have diff (i : ι) : i ∈ S ↔ Q.weight i ≠ R.weight i := by simp [S]
  by_contra unequal
  obtain ⟨x, hdiff⟩ := Function.ne_iff.mp unequal
  have hx := (diff x).mpr hdiff
  have impossible {J : Finset ι} (cross : ∀ j k, j ≠ k →
      probeGram (cut Q J).channel j k = probeGram (cut R J).channel j k) :
      (S \ J).card ≠ 1 := by
    intro one
    obtain ⟨i, only⟩ := card_eq_one.mp one
    have hi := mem_sdiff.mp (show i ∈ S \ J by simp [only])
    have eq := cut_eq_of_rows J i hp (fun k hk hki l ↦ by
      have same : Q.weight k = R.weight k := by
        by_contra different
        exact hki (mem_singleton.mp (only ▸ mem_sdiff.mpr ⟨(diff k).mpr different, hk⟩))
      exact congrFun same l) cross
    exact (diff i).mp hi.1 (by
      simpa [cut, hi.2] using congrArg (fun P : Routing ι p ↦ P.weight i) eq)
  have direct {J : Finset ι} (avail : J = ∅ ∨ J ∈ 𝒥) : (S \ J).card ≠ 1 :=
    impossible fun _ _ hne ↦ h.cut_gram ht hr avail hne
  have splitPair {a b : ι} (ab : a ≠ b) :
      ∃ J ∈ 𝒥, (a ∈ J ∧ b ∉ J) ∨ (b ∈ J ∧ a ∉ J) := by
    have apart : ¬ Twin 𝒥 a b := fun same ↦ separates ⟨a,b,ab,same⟩
    unfold Twin at apart
    push Not at apart
    obtain ⟨J,hJ,hmem⟩ := apart
    exact ⟨J, hJ, hmem.imp_right And.symm⟩
  have three : 3 ≤ S.card := by
    have pos := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
    have one : S.card ≠ 1 := by simpa using direct (J := ∅) (Or.inl rfl)
    by_contra small
    obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (show S.card = 2 by omega)
    obtain ⟨J, hJ, orient⟩ := splitPair ab
    apply direct (Or.inr hJ)
    rcases orient with ⟨ha,hb⟩ | ⟨hb,ha⟩ <;> simp [eq, sdiff_eq_filter, filter_insert, filter_singleton, ha, hb]
  have below (k : ι) : ∃ m ∉ S, ∀ J ∈ 𝒥, m ∈ J → k ∈ J := by
    obtain ⟨m, _, le, covered⟩ := exists_minimal_below separates univ (mem_univ k)
    refine ⟨m, fun hm ↦ (diff m).mp hm (funext fun l ↦ ?_), le⟩
    exact h.row_eq_of_minimal (by omega) hr (fun j hj ↦ covered j (mem_univ j) hj) l
  obtain ⟨d, hd, _⟩ := below x
  have sub : S ⊆ univ.erase d := fun i hi ↦ mem_erase.mpr ⟨fun e ↦ hd (e ▸ hi), mem_univ _⟩
  have small : (univ.erase d).card ≤ 3 := by
    rw [card_erase_of_mem (mem_univ d), card_univ]
    omega
  have eqS := eq_of_subset_of_card_le sub (small.trans three)
  have sizeS : S.card = 3 := by have := card_le_card sub; omega
  have full {J : Finset ι} (hJ : J ∈ 𝒥) (hdJ : d ∈ J) : J = univ := by
    apply eq_univ_of_forall
    intro k
    obtain ⟨m, hm, le⟩ := below k
    have md : m = d := by simpa [eqS] using hm
    exact le J hJ (md ▸ hdJ)
  have single {a b : ι} (aS : a ∈ S) (bS : b ∈ S) (ab : a ≠ b) :
      {a} ∈ 𝒥 ∨ {b} ∈ 𝒥 := by
    obtain ⟨J, hJ, orient⟩ := splitPair ab
    have singleton {k l : ι} (hk : k ∈ J) (hl : l ∉ J) (hlS : l ∈ S) : {k} ∈ 𝒥 := by
      have hdJ : d ∉ J := fun mem ↦ hl (full hJ mem ▸ mem_univ l)
      have incl : J ⊆ S := by
        rw [eqS]
        exact fun j hj ↦ mem_erase.mpr ⟨fun e ↦ hdJ (e ▸ hj), mem_univ _⟩
      have lt := card_lt_card (ssubset_of_subset_of_ne incl (fun eq ↦ hl (eq ▸ hlS)))
      have pos := card_pos.mpr (show J.Nonempty from ⟨k,hk⟩)
      have gap := direct (Or.inr hJ)
      rw [card_sdiff_of_subset incl] at gap
      obtain ⟨v, eq⟩ := card_eq_one.mp (show J.card = 1 by omega)
      have kv := mem_singleton.mp (eq ▸ hk)
      simpa [eq, kv] using hJ
    rcases orient with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact Or.inl (singleton ha hb bS)
    · exact Or.inr (singleton hb ha aS)
  obtain ⟨a,b,c,ab,ac,bc,abc⟩ := card_eq_three.mp sizeS
  have twoSingles {i j : ι} (ij : i ≠ j) (hi : i ∈ S) (hj : j ∈ S)
      (aI : {i} ∈ 𝒥) (aJ : {j} ∈ 𝒥) : False := by
    have incl : {i,j} ⊆ S := by simp [insert_subset_iff, hi, hj]
    apply impossible (J := {i,j}) (fun _ _ ne ↦ pair_cut_cross h ht hr ij aI aJ ne)
    rw [card_sdiff_of_subset incl, sizeS]
    simp [ij]
  have ha : a ∈ S := by simp [abc]
  have hb : b ∈ S := by simp [abc]
  have hc : c ∈ S := by simp [abc]
  rcases single ha hb ab with hA | hB
  · exact (single hb hc bc).elim (twoSingles ab ha hb hA) (twoSingles ac ha hc hA)
  · exact (single ha hc ac).elim (fun hA ↦ twoSingles ab ha hb hA hB) (twoSingles bc hb hc hB)

end PolicyIdentification.Active

namespace PolicyIdentification.Execution

open Active
open scoped Classical in
/-- The routing classification for two, three or four labels at any subcritical row budget. -/
theorem classification_up_to_four {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 4)
    (𝒥 : Finset (Finset (Fin n))) {p : ℝ} (hp : 0 < p)
    (hp' : p < 1) (t r : ℕ) : RunIdentifies 𝒥 p t r ↔
      if ThreeTwins 𝒥 then 4 ≤ t ∧ 3 ≤ r
      else if HasTwins 𝒥 then 2 ≤ t ∧ 2 ≤ r
      else if PairCondition 𝒥 then 1 ≤ t ∧ 1 ≤ r
      else 2 ≤ t ∧ (if p ≤ 1/3 then 1 ≤ r else 2 ≤ r) := by
  classical
  obtain ⟨triple, twins, covered, rest⟩ := interpreter_design_ladder 𝒥 hn hp hp' t r
  split_ifs with h3 h2 hc small
  · exact triple h3
  · exact twins h3 h2
  · exact covered hc
  · refine ⟨(rest h2 hc).2, fun ⟨ht,hr⟩ Q R agree ↦ ?_⟩
    exact weight_eq_of_at_most_four (by simpa using hn') h2 ((designRunAgree_iff ..).mp agree) ht hr small
  · exact (interpreter_design_ladder_above_third 𝒥 hn (lt_of_not_ge small)
      hp' t r).2.2 h3 hc

open scoped Classical in
/-- The sharp routing budget for every four-player design, at every subcritical row budget. -/
theorem four_player_classification (𝒥 : Finset (Finset (Fin 4))) {p : ℝ} (hp : 0 < p)
    (hp' : p < 1) (t r : ℕ) : RunIdentifies 𝒥 p t r ↔
      if ThreeTwins 𝒥 then 4 ≤ t ∧ 3 ≤ r
      else if HasTwins 𝒥 then 2 ≤ t ∧ 2 ≤ r
      else if PairCondition 𝒥 then 1 ≤ t ∧ 1 ≤ r
      else 2 ≤ t ∧ (if p ≤ 1/3 then 1 ≤ r else 2 ≤ r) :=
  classification_up_to_four (by decide) (by decide) 𝒥 hp hp' t r

end PolicyIdentification.Execution
