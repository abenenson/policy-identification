module

public import PolicyIdentification.Active.Basic

/-!
# From passive agreement to agreement under substitutions

A substitution at a player who neither calls nor is called only fixes that player's own answers.
Its list laws are therefore products of a constant factor and a passive law of a sublist.
Passive agreement at a budget thus extends to every such target, and trivially to a target
whose substitution produces the same network on both sides.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Active

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Nobody calls `k` and `k` calls nobody. -/
def Isolated (Q : Routing ι p) (k : ι) : Prop := ∀ j, Q.weight k j = 0 ∧ Q.weight j k = 0

namespace Isolated

variable {Q : Routing ι p} {k : ι}

theorem replace_eq (h : Isolated Q k) : Q.replace k = Q := by
  apply Routing.ext
  funext j l
  by_cases hj : j = k
  · simp [Routing.replace, hj, (h l).1]
  · simp [Routing.replace, hj]

/-- Only an isolated player itself ever enters it. -/
theorem hit (h : Isolated Q k) (j : ι) : Q.hit j k = if j = k then 1 else 0 := by
  have fix : Q.channel *ᵥ (Pi.single k 1 : ι → ℝ) = Pi.single k 1 := by
    apply Q.reward_unique
    funext i
    rw [Pi.add_apply, Matrix.mulVec_diagonal]
    have col : (Q.weight *ᵥ (Pi.single k 1 : ι → ℝ)) i = 0 := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, (h i).2]
    rw [col, add_zero]
    by_cases hi : i = k
    · have row : ∀ j, Q.weight i j = 0 := fun j ↦ hi ▸ (h j).1
      have stop : Q.stop i = 1 := by simp [Routing.stop, row]
      rw [stop, one_mul]
    · rw [Pi.single_eq_of_ne hi, mul_zero]
  change (Q.replace k).channel j k = _
  rw [h.replace_eq]
  have e := congrFun fix j
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using e

/-- Substituting an isolated player changes only that player's own answer. -/
theorem doMean (h : Isolated Q k) (c : Bool) (s : ι → Bool) (j : ι) :
    doMean Q k c s j = if j = k then sign c else mean Q.channel s j := by
  rw [doMean_eq, h.hit]
  split_ifs with hj
  · rw [hj]
    ring
  · ring

/-- The substituted law splits into the constant answers at `k` and a passive law of the
remaining runs. -/
theorem doMass (h : Isolated Q k) (c : Bool) {m : ℕ} (labels : Fin m → ι) (bits : Fin m → Bool) :
    doMass Q k c labels bits =
      (∏ j ∈ univ.filter (fun j ↦ labels j = k), bitMass (sign c) (bits j)) *
        𝔼 s, ∏ j ∈ univ.filter (fun j ↦ ¬ labels j = k),
          bitMass (mean Q.channel s (labels j)) (bits j) := by
  rw [doMass_eq, Finset.mul_expect]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j ↦ labels j = k)]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [h.doMean, ite_eq_left (Finset.mem_filter.mp hj).2]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [h.doMean, ite_eq_right (Finset.mem_filter.mp hj).2]

end Isolated

/-- Passive agreement at a budget covers every sublist of a permitted list. -/
theorem sub_agree {B C : Matrix ι ι ℝ} {t r m : ℕ} (h : PolicyIdentification.Agree B C t r)
    (labels : Fin m → ι) (cap : Allowed labels t r) (bits : Fin m → Bool) (F : Finset (Fin m)) :
    (𝔼 s, ∏ j ∈ F, bitMass (mean B s (labels j)) (bits j)) =
      𝔼 s, ∏ j ∈ F, bitMass (mean C s (labels j)) (bits j) := by
  let e := F.orderIsoOfFin rfl
  have re (A : Matrix ι ι ℝ) : (𝔼 s, ∏ j ∈ F, bitMass (mean A s (labels j)) (bits j)) =
      jointMass A (fun i ↦ labels (e i)) (fun i ↦ bits (e i)) := by
    unfold jointMass conditionalMass
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    rw [← Finset.prod_coe_sort F]
    exact (Equiv.prod_comp e.toEquiv (fun j : F ↦ bitMass (mean A s (labels j)) (bits j))).symm
  rw [re B, re C]
  apply h
  refine ⟨(Finset.card_le_univ F).trans (by simpa using cap.1), fun x ↦ le_trans ?_ (cap.2 x)⟩
  apply Finset.card_le_card_of_injOn (fun i ↦ (e i : Fin m))
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro a _ b _ hab
    exact e.injective (Subtype.ext hab)

/-- Passive agreement extends to substitutions at players that are isolated on both sides, or
whose substitution yields the same network on both sides. -/
theorem agree_of_passive {I : Finset ι} {Q R : Routing ι p} {t r : ℕ}
    (h : PolicyIdentification.Agree Q.channel R.channel t r)
    (hI : ∀ k ∈ I, Q.replace k = R.replace k ∨ (Isolated Q k ∧ Isolated R k)) :
    SingleAgree I Q R t r := by
  refine ⟨h, fun k hk c m labels cap bits ↦ ?_⟩
  rcases hI k hk with heq | ⟨hq, hr⟩
  · simp only [doMass, heq]
  · rw [hq.doMass, hr.doMass, sub_agree h labels cap bits]

/-- A list of length at most one has the same law in every network: a single fresh answer is a
fair coin. -/
theorem passive_agree_low (Q R : Routing ι p) {t r : ℕ} (low : t ≤ 1 ∨ r = 0) :
    PolicyIdentification.Agree Q.channel R.channel t r := by
  intro m labels cap bits
  have hm : m ≤ 1 := by
    rcases low with ht | hr
    · exact cap.1.trans ht
    · by_contra hlt
      have pos : 0 < m := by omega
      have cnt := cap.2 (labels ⟨0, pos⟩)
      rw [hr, Nat.le_zero, Finset.card_eq_zero] at cnt
      have mem : (⟨0, pos⟩ : Fin m) ∈ univ.filter (fun j ↦ labels j = labels ⟨0, pos⟩) := by simp
      rw [cnt] at mem
      exact Finset.notMem_empty _ mem
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · simp [jointMass, conditionalMass]
  · simp [jointMass, conditionalMass, proposal_fair]

/-- With no permitted run there is nothing to compare. -/
theorem agree_of_no_runs (I : Finset ι) (Q R : Routing ι p) {t r : ℕ} (low : t = 0 ∨ r = 0) :
    SingleAgree I Q R t r := by
  have empty {m : ℕ} {labels : Fin m → ι} (cap : Allowed labels t r) : m = 0 := by
    rcases low with ht | hr
    · have := cap.1
      omega
    · by_contra hlt
      have pos : 0 < m := by omega
      have cnt := cap.2 (labels ⟨0, pos⟩)
      rw [hr, Nat.le_zero, Finset.card_eq_zero] at cnt
      have mem : (⟨0, pos⟩ : Fin m) ∈ univ.filter (fun j ↦ labels j = labels ⟨0, pos⟩) := by simp
      rw [cnt] at mem
      exact Finset.notMem_empty _ mem
  refine ⟨fun labels cap bits ↦ ?_, fun k _ c m labels cap bits ↦ ?_⟩
  · obtain rfl := empty cap
    simp [jointMass, conditionalMass]
  · obtain rfl := empty cap
    simp [doMass, conditionalMass]

private theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]

/-- An odd exponent at an isolated player kills the moment: its sign can be reversed alone. -/
theorem powerMoment_isolated_odd {Q : Routing ι p} {i : ι} (h : Isolated Q i) {e : ι → ℕ}
    (ho : Odd (e i)) : powerMoment Q.channel e = 0 := by
  unfold powerMoment
  let flip (s : ι → Bool) : ι → Bool := Function.update s i (!(s i))
  have inv : Function.Involutive flip := by
    intro s
    ext j
    by_cases hj : j = i <;> simp [flip, hj]
  have mean_flip (s : ι → Bool) (j : ι) : mean Q.channel (flip s) j =
      (if j = i then (-1 : ℝ) else 1) * mean Q.channel s j := by
    have e1 := h.doMean (!(s i)) s j
    have e2 := h.doMean (s i) s i
    simp only [Active.doMean, h.replace_eq] at e1 e2
    simp only [↓reduceIte, Function.update_eq_self] at e2
    change mean Q.channel (Function.update s i (!(s i))) j = _
    rw [e1]
    split_ifs with hj
    · rw [hj, e2, sign_not]
      ring
    · ring
  have neg (s : ι → Bool) : ∏ j, mean Q.channel (flip s) j ^ e j =
      -∏ j, mean Q.channel s j ^ e j := by
    simp only [mean_flip, mul_pow, Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp [ho.neg_one_pow]
  have he := Fintype.expect_bijective flip inv.bijective
    (fun s ↦ -∏ j, mean Q.channel s j ^ e j) (fun s ↦ ∏ j, mean Q.channel s j ^ e j)
    (fun s ↦ (neg s).symm)
  rw [Finset.expect_neg_distrib] at he
  linarith

/-- Two networks whose players outside `{x, y}` are isolated, with the same cross covariance,
have the same laws on every list of distinct labels. -/
theorem agree_of_pair {Q R : Routing ι p} {x y : ι} (hxy : x ≠ y)
    (hQ : ∀ i, i ≠ x → i ≠ y → Isolated Q i) (hR : ∀ i, i ≠ x → i ≠ y → Isolated R i)
    (hg : probeGram Q.channel x y = probeGram R.channel x y) {t r : ℕ} (hr : r ≤ 1) :
    PolicyIdentification.Agree Q.channel R.channel t r := by
  apply agree_of_powerMoments
  intro e _ he
  by_cases hout : ∃ i, i ≠ x ∧ i ≠ y ∧ e i ≠ 0
  · obtain ⟨i, hix, hiy, hei⟩ := hout
    have odd : Odd (e i) := by
      have hi := he i
      have one : e i = 1 := by omega
      rw [one]
      exact odd_one
    rw [powerMoment_isolated_odd (hQ i hix hiy) odd, powerMoment_isolated_odd (hR i hix hiy) odd]
  · have hzero : ∀ i, i ≠ x → i ≠ y → e i = 0 := fun i hx hy ↦ by
      by_contra hne
      exact hout ⟨i, hx, hy, hne⟩
    have form (P : Routing ι p) : powerMoment P.channel e =
        𝔼 s, mean P.channel s x ^ e x * mean P.channel s y ^ e y := by
      unfold powerMoment
      refine Finset.expect_congr rfl fun s _ ↦ ?_
      exact Finset.prod_eq_mul x y hxy (fun i _ hi ↦ by rw [hzero i hi.1 hi.2, pow_zero])
        (by simp) (by simp)
    rw [form Q, form R]
    have hx := he x
    have hy := he y
    have cx : e x = 0 ∨ e x = 1 := by omega
    have cy : e y = 0 ∨ e y = 1 := by omega
    rcases cx with cx | cx <;> rcases cy with cy | cy <;>
      simp [cx, cy, mean_centered, mean_pair, hg]

end PolicyIdentification.Active
