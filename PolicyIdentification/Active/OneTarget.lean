module

public import PolicyIdentification.Active.AboveThird

/-!
# Designs whose uncovered pairs share their target

Suppose every ordered pair `(b, a)` with `a ≠ z` is covered: only substitutions of `z` can be
missing. The first-entry probabilities into every player other than `z` then solve the same
contracting system as under the pair condition, and the one-third argument for a single
untouched player applies. This extends the `u = 1` rung of the single-player ladder to arbitrary
designs of simultaneous substitutions.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Active

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- If every ordered pair into `a` is covered, absorption probabilities determine the
first-entry probabilities into `a`. -/
theorem hit_col_eq_of_covered {𝒥 : Finset (Finset ι)} {Q R : Routing ι p}
    (hA : ∀ J ∈ 𝒥, ∀ j, ∀ k ∈ J, (cut Q J).channel j k = (cut R J).channel j k) (a : ι)
    (hcov : ∀ b, a ≠ b → ∃ J ∈ 𝒥, a ∈ J ∧ b ∉ J) (x : ι) : Q.hit x a = R.hit x a := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ι → ℝ, ∀ y, Δ y = Q.hit y a - R.hit y a := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨m, -, hmax⟩ := Finset.exists_max_image univ (fun y ↦ |Δ y|) ⟨a, mem_univ a⟩
  have top : |Δ m| = 0 := by
    by_cases hma : m = a
    · rw [hma, hΔ a, hit_self, hit_self, sub_self, abs_zero]
    · obtain ⟨J, hJ, haJ, hmJ⟩ := hcov m (Ne.symm hma)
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

/-- If only substitutions of `z` can be missing and no row calls with probability above one
third, two runs at distinct labels identify the routing. -/
theorem weight_eq_of_one_target {𝒥 : Finset (Finset ι)} {Q R : Routing ι p} {t r : ℕ}
    (h : DesignAgree 𝒥 Q R t r) (ht : 2 ≤ t) (hr : 1 ≤ r) (hp : p ≤ 1/3) (z : ι)
    (hcov : ∀ a b, a ≠ b → a ≠ z → ∃ J ∈ 𝒥, a ∈ J ∧ b ∉ J) : Q.weight = R.weight := by
  apply Q.weight_eq_of_channel_eq
  have passive : PolicyIdentification.Agree Q.channel R.channel t r := h.1
  exact channel_eq_of_cross_of_hit Q R z hp (fun i hi ↦ gram_off_eq passive ht hr hi)
    (fun k hk j ↦ hit_col_eq_of_covered (fun J hJ j k hk ↦ h.cut_eq (by omega) hr hJ j hk) k
      (fun b hb ↦ hcov k b hb hk) j)

/-- **One missing target.** For a design in which every ordered pair into a player other than
`z` is covered, while some pair into `z` is not, the routing is identified exactly when two
runs are allowed, with a repeat unless no row calls with probability above one third. -/
theorem design_one_target_iff (𝒥 : Finset (Finset ι)) (z : ι)
    (hcov : ∀ a b, a ≠ b → a ≠ z → ∃ J ∈ 𝒥, a ∈ J ∧ b ∉ J)
    {b : ι} (hbz : z ≠ b) (hunc : ∀ J ∈ 𝒥, z ∈ J → b ∈ J) (hp0 : 0 < p) (hp1 : p < 1)
    (t r : ℕ) :
    (∀ Q R : Routing ι p, DesignAgree 𝒥 Q R t r → Q.weight = R.weight) ↔
      2 ≤ t ∧ (2 ≤ r ∨ (1 ≤ r ∧ p ≤ 1/3)) := by
  constructor
  · intro identify
    by_contra hbad
    by_cases low : t ≤ 1 ∨ r = 0
    · obtain ⟨Q, R, hne, hagree⟩ := exists_uncovered_witness hbz hunc hp0 hp1 low
      exact hne (identify Q R hagree)
    · have ht : 2 ≤ t := by omega
      have hr1 : r ≤ 1 := by
        by_contra hr
        exact hbad ⟨ht, Or.inl (by omega)⟩
      have hp3 : 1/3 < p := by
        by_contra hp
        exact hbad ⟨ht, Or.inr ⟨by omega, not_lt.mp hp⟩⟩
      obtain ⟨Q, R, hne, hagree⟩ := exists_third_design_witness hbz hunc hp3 hp1 (t := t) hr1
      exact hne (identify Q R hagree)
  · rintro ⟨ht, hr | ⟨hr, hp⟩⟩ Q R h
    · refine weight_eq_of_design h ht hr fun x y w hxy hxw ↦ ?_
      by_contra hne
      have hyx : x ≠ y := fun e ↦ hne (Or.inl e)
      -- twins are mutually uncovered, so both would have to be `z`
      have hy : y = z := by
        by_contra hyz
        obtain ⟨J, hJ, hyJ, hxJ⟩ := hcov y x (Ne.symm hyx) hyz
        exact hxJ ((hxy J hJ).mpr hyJ)
      have hx : x = z := by
        by_contra hxz
        obtain ⟨J, hJ, hxJ, hyJ⟩ := hcov x y hyx hxz
        exact hyJ ((hxy J hJ).mp hxJ)
      exact hyx (hx.trans hy.symm)
    · exact weight_eq_of_one_target h ht hr hp z hcov

end PolicyIdentification.Active
