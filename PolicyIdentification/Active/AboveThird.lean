module

public import PolicyIdentification.Active.LawFreeInterpreter

/-!
# Above one third the design classification is complete

Whenever some ordered pair `(b, a)` is uncovered, the two-rate witness of the one-third threshold
lives on `a` and `b` alone: `a` calls `b` at a rate above one third and `b` calls `a` at one of
two rates with the same cross covariance. Substituting `b` erases the difference, and `a` is
never substituted without `b`. Lists of distinct labels therefore cannot identify the routing
when the budget exceeds one third. Hence, above one third, every design falls in one of exactly
three regimes: `(4,3)`, `(2,2)` or `(1,1)`.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Active

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Above one third, an uncovered ordered pair defeats every list of distinct labels. -/
theorem exists_third_design_witness {𝒥 : Finset (Finset ι)} {a b : ι} (hab : a ≠ b)
    (hunc : ∀ J ∈ 𝒥, a ∈ J → b ∈ J) (hp3 : 1/3 < p) (hp1 : p < 1) {t r : ℕ} (hr : r ≤ 1) :
    ∃ Q R : Routing ι p, Q.weight ≠ R.weight ∧ DesignAgree 𝒥 Q R t r := by
  have hba : b ≠ a := Ne.symm hab
  obtain ⟨β, hβ3, hβp, hβ25⟩ : ∃ β : ℝ, 1/3 < β ∧ β ≤ p ∧ β ≤ 2/5 :=
    ⟨min p (2/5), lt_min hp3 (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hβ0 : 0 < β := by linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (3 * β - 1) / (β * (1 + β)) := ⟨_, rfl⟩
  have hden : 0 < β * (1 + β) := by positivity
  have key : α * (β * (1 + β)) = 3 * β - 1 := by
    rw [hα, div_mul_cancel₀ _ hden.ne']
  have hα0 : 0 < α := by
    rw [hα]
    exact div_pos (by linarith) hden
  have hαβ : α ≤ β := by
    rw [hα, div_le_iff₀ hden]
    have h1 : 0 ≤ 1 - 2 * β - β * β := by nlinarith
    have h2 : 0 ≤ (1 - β) * (1 - 2 * β - β * β) := mul_nonneg (by linarith) h1
    nlinarith
  refine ⟨pairNet b a hba 0 β le_rfl hβ0.le (hβ0.le.trans hβp) hβp hp1,
    pairNet b a hba α β hα0.le hβ0.le (hαβ.trans hβp) hβp hp1, fun h ↦ ?_,
    designAgree_of_passive (agree_of_pair hba
      (fun i hx hy ↦ pairNet_isolated b a hba _ _ _ _ _ _ hp1 hx hy)
      (fun i hx hy ↦ pairNet_isolated b a hba _ _ _ _ _ _ hp1 hx hy) ?_ hr) fun J hJ ↦ ?_⟩
  · have e := congrFun (congrFun h b) a
    rw [pairNet_weight_xy, pairNet_weight_xy] at e
    exact hα0.ne e
  · rw [pairNet_gram, pairNet_gram]
    have hab1 : 1 - α * β ≠ 0 := by nlinarith
    rw [eq_div_iff (pow_ne_zero 2 hab1)]
    simp only [zero_mul, sub_zero, one_pow, add_zero, div_one, mul_one]
    linear_combination (-(α * (1 - β))) * key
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

/-- **Three regimes above one third.** When rows may call with probability above one third,
every design of simultaneous substitutions has cutoff `(4,3)` if three players are mutual
twins, `(1,1)` if every ordered pair is covered, and `(2,2)` otherwise. -/
theorem design_ladder_above_third (𝒥 : Finset (Finset ι)) (hn : 1 < Fintype.card ι)
    (hp3 : 1/3 < p) (hp1 : p < 1) (t r : ℕ) :
    (ThreeTwins 𝒥 → (Identifies 𝒥 p t r ↔ 4 ≤ t ∧ 3 ≤ r)) ∧
    (PairCondition 𝒥 → (Identifies 𝒥 p t r ↔ 1 ≤ t ∧ 1 ≤ r)) ∧
    (¬ThreeTwins 𝒥 → ¬PairCondition 𝒥 → (Identifies 𝒥 p t r ↔ 2 ≤ t ∧ 2 ≤ r)) := by
  classical
  have hp0 : 0 < p := by linarith
  obtain ⟨h3, -, h1, -⟩ := design_ladder 𝒥 hn hp0 hp1 t r
  refine ⟨h3, h1, fun hno3 hncov ↦ ⟨fun identify ↦ ?_, ?_⟩⟩
  · obtain ⟨a, b, hab, hunc⟩ : ∃ a b, a ≠ b ∧ ∀ J ∈ 𝒥, a ∈ J → b ∈ J := by
      by_contra hno
      apply hncov
      apply (pairCondition_iff 𝒥).2
      intro a b hab
      by_contra hnone
      apply hno
      refine ⟨a, b, hab, fun J hJ ha ↦ ?_⟩
      by_contra hb
      exact hnone ⟨J, hJ, ha, hb⟩
    by_contra hbad
    by_cases low : t ≤ 1 ∨ r = 0
    · obtain ⟨Q, R, hne, hagree⟩ := exists_uncovered_witness hab hunc hp0 hp1 low
      exact hne (identify Q R hagree)
    · obtain ⟨Q, R, hne, hagree⟩ :=
        exists_third_design_witness hab hunc hp3 hp1 (t := t) (r := r) (by omega)
      exact hne (identify Q R hagree)
  · rintro ⟨ht, hr⟩ Q R h
    refine weight_eq_of_design h ht hr fun x y z hxy hxz ↦ ?_
    by_contra hne
    exact hno3 ⟨x, y, z, fun e ↦ hne (Or.inl e), fun e ↦ hne (Or.inr (Or.inl e)),
      fun e ↦ hne (Or.inr (Or.inr e)), hxy, hxz⟩

end PolicyIdentification.Active

namespace PolicyIdentification.Execution

open ProgramEquilibrium Finset
open scoped ENNReal BigOperators

variable {n : ℕ} {p : ℝ}

/-- **Three regimes above one third, for interpreter runs.** -/
theorem interpreter_design_ladder_above_third (𝒥 : Finset (Finset (Fin n))) (hn : 2 ≤ n)
    (hp3 : 1/3 < p) (hp1 : p < 1) (t r : ℕ) :
    (Active.ThreeTwins 𝒥 → (RunIdentifies 𝒥 p t r ↔ 4 ≤ t ∧ 3 ≤ r)) ∧
    (Active.PairCondition 𝒥 → (RunIdentifies 𝒥 p t r ↔ 1 ≤ t ∧ 1 ≤ r)) ∧
    (¬Active.ThreeTwins 𝒥 → ¬Active.PairCondition 𝒥 → (RunIdentifies 𝒥 p t r ↔ 2 ≤ t ∧ 2 ≤ r)) := by
  simp only [RunIdentifies, designRunAgree_iff]
  exact Active.design_ladder_above_third 𝒥 (by rw [Fintype.card_fin]; omega) hp3 hp1 t r

end PolicyIdentification.Execution
