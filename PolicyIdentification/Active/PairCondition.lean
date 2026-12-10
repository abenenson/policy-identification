module

public import PolicyIdentification.Active.DesignData

/-!
# One run per episode: the pair condition

An ordered pair `(b, a)` is covered when some set of the design contains `a` and not `b`, so
that `a` is substituted while `b` is observed. If every ordered pair is covered, the first-entry
probabilities into each player solve a contracting linear system whose coefficients are
absorption probabilities, all read from single substituted runs. If some pair is uncovered,
a call from `b` into `a` is invisible to single runs. This is the pair condition of Hyttinen,
Eberhardt and Hoyer for linear cyclic models, in the copy-network model.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Active

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- The experiment forces the target while leaving the caller free. -/
def Covers (𝒥 : Finset (Finset ι)) (caller target : ι) : Prop :=
  ∃ J ∈ 𝒥, target ∈ J ∧ caller ∉ J

/-- Complete separation of all ordered pairs of distinct labels. -/
def PairCondition (𝒥 : Finset (Finset ι)) : Prop :=
  ∀ caller target, caller ≠ target → Covers 𝒥 caller target

omit [Fintype ι] [DecidableEq ι] in
theorem pairCondition_iff (𝒥 : Finset (Finset ι)) :
    PairCondition 𝒥 ↔ ∀ a b, a ≠ b → ∃ J ∈ 𝒥, a ∈ J ∧ b ∉ J :=
  ⟨fun h a b hab ↦ h b a hab.symm, fun h a b hab ↦ h b a hab.symm⟩

/-- At least three labels have identical membership patterns. -/
def ThreeTwins (𝒥 : Finset (Finset ι)) : Prop :=
  ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Twin 𝒥 x y ∧ Twin 𝒥 x z

/-- Some two distinct labels have identical membership patterns. -/
def HasTwins (𝒥 : Finset (Finset ι)) : Prop := ∃ x y, x ≠ y ∧ Twin 𝒥 x y

/-- Uniform recovery of the routing from the given substituted and passive laws. -/
def Identifies (𝒥 : Finset (Finset ι)) (p : ℝ) (t r : ℕ) : Prop :=
  ∀ Q R : Routing ι p, DesignAgree 𝒥 Q R t r → Q.weight = R.weight

theorem hit_self (Q : Routing ι p) (a : ι) : Q.hit a a = 1 := by
  change (Q.replace a).channel a a = 1
  rw [(Q.replace a).channel_entry a a]
  simp [Routing.replace, Routing.stop]

theorem cut_replace (Q : Routing ι p) {J : Finset ι} {a : ι} (ha : a ∈ J) :
    cut (Q.replace a) J = cut Q J := by
  apply Routing.ext
  funext i j
  by_cases hi : i ∈ J
  · simp [cut, hi]
  · have hia : i ≠ a := fun e ↦ hi (e ▸ ha)
    simp [cut, hi, Routing.replace, hia]

/-- To enter `a`, a root first enters the substituted set somewhere and continues from there. -/
theorem hit_first_entry (Q : Routing ι p) (J : Finset ι) {a : ι} (ha : a ∈ J) (x : ι) :
    Q.hit x a = ∑ i, (cut Q J).channel x i * (if i ∈ J then Q.hit i a else 0) := by
  have e := first_entry (Q.replace a) J ha x
  rw [cut_replace Q ha] at e
  exact e

/-- A root outside `J` is absorbed in `J` only after a first call. -/
theorem absorb_le (Q : Routing ι p) (J : Finset ι) {x : ι} (hx : x ∉ J) :
    ∑ i, (cut Q J).channel x i * (if i ∈ J then 1 else 0) ≤ p := by
  have term (i : ι) : (cut Q J).channel x i * (if i ∈ J then 1 else 0) =
      ∑ j, Q.weight x j * ((cut Q J).channel j i * (if i ∈ J then 1 else 0)) := by
    by_cases hi : i ∈ J
    · have hxi : x ≠ i := fun e ↦ hx (e ▸ hi)
      have e := (cut Q J).channel_entry x i
      rw [ite_eq_right hxi, zero_add] at e
      simp only [cut_weight_of_notMem Q hx] at e
      simp only [hi, ↓reduceIte, mul_one]
      exact e
    · simp [hi]
  have bound (j : ι) : ∑ i, (cut Q J).channel j i * (if i ∈ J then 1 else 0) ≤ 1 := by
    calc ∑ i, (cut Q J).channel j i * (if i ∈ J then 1 else 0)
        ≤ ∑ i, (cut Q J).channel j i := Finset.sum_le_sum fun i _ ↦ by
          have h0 := (cut Q J).channel_nonneg j i
          by_cases hi : i ∈ J <;> simp [hi, h0]
      _ = 1 := (cut Q J).row_sum_channel j
  calc ∑ i, (cut Q J).channel x i * (if i ∈ J then 1 else 0)
      = ∑ i, ∑ j, Q.weight x j * ((cut Q J).channel j i * (if i ∈ J then 1 else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ term i
    _ = ∑ j, Q.weight x j * ∑ i, (cut Q J).channel j i * (if i ∈ J then 1 else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j, Q.weight x j * 1 := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (bound j) (Q.nonneg x j)
    _ ≤ p := by simpa using Q.budget x

/-- Under the pair condition, absorption probabilities determine every first-entry
probability. -/
theorem hit_eq_of_covered {𝒥 : Finset (Finset ι)} {Q R : Routing ι p}
    (hA : ∀ J ∈ 𝒥, ∀ j, ∀ k ∈ J, (cut Q J).channel j k = (cut R J).channel j k)
    (hcov : ∀ a b, a ≠ b → ∃ J ∈ 𝒥, a ∈ J ∧ b ∉ J) : Q.hit = R.hit := by
  ext x a
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ι → ℝ, ∀ y, Δ y = Q.hit y a - R.hit y a := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨m, -, hmax⟩ := Finset.exists_max_image univ (fun y ↦ |Δ y|) ⟨a, mem_univ a⟩
  have top : |Δ m| = 0 := by
    by_cases hma : m = a
    · rw [hma, hΔ a, hit_self, hit_self, sub_self, abs_zero]
    · obtain ⟨J, hJ, haJ, hmJ⟩ := hcov a m (Ne.symm hma)
      have eqm : Δ m = ∑ i, (cut Q J).channel m i * (if i ∈ J then Δ i else 0) := by
        rw [hΔ m, hit_first_entry Q J haJ m, hit_first_entry R J haJ m, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ J
        · rw [← hA J hJ m i hi, hΔ i]
          simp only [hi, ↓reduceIte]
          ring
        · simp [hi]
      have le : |Δ m| ≤ p * |Δ m| := by
        calc |Δ m| = |∑ i, (cut Q J).channel m i * (if i ∈ J then Δ i else 0)| := by rw [← eqm]
          _ ≤ ∑ i, |(cut Q J).channel m i * (if i ∈ J then Δ i else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, (cut Q J).channel m i * (if i ∈ J then 1 else 0) * |Δ m| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h0 := (cut Q J).channel_nonneg m i
            by_cases hi : i ∈ J
            · simp only [hi, ↓reduceIte, mul_one, abs_mul, abs_of_nonneg h0]
              exact mul_le_mul_of_nonneg_left (hmax i (mem_univ i)) h0
            · simp [hi]
          _ = (∑ i, (cut Q J).channel m i * (if i ∈ J then 1 else 0)) * |Δ m| :=
            (Finset.sum_mul _ _ _).symm
          _ ≤ p * |Δ m| := mul_le_mul_of_nonneg_right (absorb_le Q J hmJ) (abs_nonneg _)
      have h1 := Q.subcritical
      have h2 := abs_nonneg (Δ m)
      nlinarith
  have hx : |Δ x| ≤ 0 := top ▸ hmax x (mem_univ x)
  have zero : Δ x = 0 := abs_eq_zero.mp (le_antisymm hx (abs_nonneg _))
  rw [hΔ x] at zero
  linarith

/-- Under the pair condition one run per episode identifies the routing. -/
theorem weight_eq_of_covered {𝒥 : Finset (Finset ι)} {Q R : Routing ι p} {t r : ℕ}
    (h : DesignAgree 𝒥 Q R t r) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hcov : ∀ a b, a ≠ b → ∃ J ∈ 𝒥, a ∈ J ∧ b ∉ J) : Q.weight = R.weight :=
  Q.weight_eq_of_hit_eq (hit_eq_of_covered (fun _ hJ j _ hk ↦ h.cut_eq ht hr hJ j hk) hcov)

/-- With no permitted run there is nothing to compare. -/
theorem designAgree_of_no_runs (𝒥 : Finset (Finset ι)) (Q R : Routing ι p) {t r : ℕ}
    (low : t = 0 ∨ r = 0) : DesignAgree 𝒥 Q R t r := by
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
  refine ⟨fun labels cap bits ↦ ?_, fun J _ c m labels cap bits ↦ ?_⟩
  · obtain rfl := empty cap
    simp [jointMass, conditionalMass]
  · obtain rfl := empty cap
    simp [setMass, conditionalMass]

/-- If `a` is never substituted while `b` is observed, single runs cannot see whether `b`
calls `a`. -/
theorem exists_uncovered_witness {𝒥 : Finset (Finset ι)} {a b : ι} (hab : a ≠ b)
    (hunc : ∀ J ∈ 𝒥, a ∈ J → b ∈ J) (hp0 : 0 < p) (hp1 : p < 1) {t r : ℕ} (low : t ≤ 1 ∨ r = 0) :
    ∃ Q R : Routing ι p, Q.weight ≠ R.weight ∧ DesignAgree 𝒥 Q R t r := by
  have hba : b ≠ a := Ne.symm hab
  refine ⟨pairNet b a hba p 0 hp0.le le_rfl le_rfl hp0.le hp1,
    pairNet b a hba 0 0 le_rfl le_rfl hp0.le hp0.le hp1, fun h ↦ ?_,
    designAgree_of_passive (passive_agree_low _ _ low) fun J hJ ↦ ?_⟩
  · have e := congrFun (congrFun h b) a
    rw [pairNet_weight_xy, pairNet_weight_xy] at e
    exact hp0.ne' e
  · by_cases hb : b ∈ J
    · left
      apply Routing.ext
      funext i j
      by_cases hi : i ∈ J
      · simp [cut, hi]
      · have hib : i ≠ b := fun e ↦ hi (e ▸ hb)
        simp [cut, hi, pairNet, hib]
    · right
      have ha : a ∉ J := fun ha ↦ hb (hunc J hJ ha)
      intro k hk
      have hkb : k ≠ b := fun e ↦ hb (e ▸ hk)
      have hka : k ≠ a := fun e ↦ ha (e ▸ hk)
      exact ⟨pairNet_isolated b a hba _ _ _ _ _ _ hp1 hkb hka,
        pairNet_isolated b a hba _ _ _ _ _ _ hp1 hkb hka⟩

/-- **Pair condition.** One run per episode identifies the routing exactly when every ordered
pair is covered by the design. -/
theorem pair_condition_iff (𝒥 : Finset (Finset ι)) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ Q R : Routing ι p, DesignAgree 𝒥 Q R 1 1 → Q.weight = R.weight) ↔
      ∀ a b, a ≠ b → ∃ J ∈ 𝒥, a ∈ J ∧ b ∉ J := by
  constructor
  · intro identify a b hab
    by_contra hno
    have hunc : ∀ J ∈ 𝒥, a ∈ J → b ∈ J := by
      intro J hJ ha
      by_contra hb
      exact hno ⟨J, hJ, ha, hb⟩
    obtain ⟨Q, R, hne, hagree⟩ := exists_uncovered_witness hab hunc hp0 hp1 (t := 1) (r := 1)
      (Or.inl le_rfl)
    exact hne (identify Q R hagree)
  · intro hcov Q R h
    exact weight_eq_of_covered h le_rfl le_rfl hcov

/-- **The design ladder.** For any design of simultaneous substitutions:
* three mutual twins: the passive cutoff `(4,3)` stands;
* some twins, but no three: `(2,2)` is sharp;
* every ordered pair covered: `(1,1)` is sharp;
* no twins, some pair uncovered: two runs are necessary and `(2,2)` suffices. -/
theorem design_ladder (𝒥 : Finset (Finset ι)) (hn : 1 < Fintype.card ι) (hp0 : 0 < p)
    (hp1 : p < 1) (t r : ℕ) :
    (ThreeTwins 𝒥 → (Identifies 𝒥 p t r ↔ 4 ≤ t ∧ 3 ≤ r)) ∧
    (¬ThreeTwins 𝒥 → HasTwins 𝒥 → (Identifies 𝒥 p t r ↔ 2 ≤ t ∧ 2 ≤ r)) ∧
    (PairCondition 𝒥 → (Identifies 𝒥 p t r ↔ 1 ≤ t ∧ 1 ≤ r)) ∧
    (¬HasTwins 𝒥 → ¬PairCondition 𝒥 → ((2 ≤ t ∧ 2 ≤ r → Identifies 𝒥 p t r) ∧ (Identifies 𝒥 p t r → 2 ≤ t ∧ 1 ≤ r))) := by
  rw [pairCondition_iff]
  classical
  have noThree (h3 : ¬ThreeTwins 𝒥) : ∀ x y z, Twin 𝒥 x y → Twin 𝒥 x z → x = y ∨ x = z ∨ y = z := by
    intro x y z hxy hxz
    by_contra hne
    exact h3 ⟨x, y, z, fun e ↦ hne (Or.inl e), fun e ↦ hne (Or.inr (Or.inl e)),
      fun e ↦ hne (Or.inr (Or.inr e)), hxy, hxz⟩
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hn
  have noRuns (low : t = 0 ∨ r = 0) : ¬Identifies 𝒥 p t r := by
    intro identify
    have h := identify (pairNet u v huv p 0 hp0.le le_rfl le_rfl hp0.le hp1)
      (pairNet u v huv 0 0 le_rfl le_rfl hp0.le hp0.le hp1) (designAgree_of_no_runs 𝒥 _ _ low)
    have e := congrFun (congrFun h u) v
    rw [pairNet_weight_xy, pairNet_weight_xy] at e
    exact hp0.ne' e
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z, hxy, hxz, hyz, txy, txz⟩
    exact design_three hxy hxz hyz txy txz hp0 hp1 t r
  · rintro h3 ⟨x, y, hxy, txy⟩
    exact design_two hxy txy (noThree h3) hp0 hp1 t r
  · intro hcov
    constructor
    · intro identify
      by_contra hbad
      exact noRuns (by omega) identify
    · rintro ⟨ht, hr⟩ Q R h
      exact weight_eq_of_covered h ht hr hcov
  · intro h2 hcov
    have h3 : ¬ThreeTwins 𝒥 := fun ⟨x, y, _, hxy, _, _, txy, _⟩ ↦ h2 ⟨x, y, hxy, txy⟩
    constructor
    · rintro ⟨ht, hr⟩ Q R h
      exact weight_eq_of_design h ht hr (noThree h3)
    · intro identify
      obtain ⟨a, b, hab, hunc⟩ : ∃ a b, a ≠ b ∧ ∀ J ∈ 𝒥, a ∈ J → b ∈ J := by
        by_contra hno
        apply hcov
        intro a b hab
        by_contra hnone
        apply hno
        refine ⟨a, b, hab, fun J hJ ha ↦ ?_⟩
        by_contra hb
        exact hnone ⟨J, hJ, ha, hb⟩
      by_contra hbad
      have low : t ≤ 1 ∨ r = 0 := by omega
      obtain ⟨Q, R, hne, hagree⟩ := exists_uncovered_witness hab hunc hp0 hp1 low
      exact hne (identify Q R hagree)

end PolicyIdentification.Active
