module

public import PolicyIdentification.Active.OneTarget

/-!
# Designs whose uncovered pairs share their source

Suppose every ordered pair `(b, a)` with `b ≠ i₀` is covered: only the calls made by `i₀` can be
hidden from single substituted runs. Two networks with the same data then differ in row `i₀`
only, so their channels differ by a rank-one term `b wᵀ`, where `b` is the stopping column of
`i₀` and `w` sums to zero. The covariances of distinct labels give
`b_l u_j + b_j u_l = |w|² b_j b_l` with `u = B w`. If two other players reach `i₀` these force
`w = 0` at every budget. If exactly one does, the problem is the two-player one and needs a
budget above one third. If none does, `w = 0` again.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Active

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- A caller of `k` reaches every endpoint that `k` reaches. -/
theorem channel_pos_of_call (P : Routing ι p) {j k h : ι} (hjk : 0 < P.weight j k)
    (hk : 0 < P.channel k h) : 0 < P.channel j h := by
  rw [P.channel_entry j h]
  have term : 0 < P.weight j k * P.channel k h := mul_pos hjk hk
  have rest : P.weight j k * P.channel k h ≤ ∑ l, P.weight j l * P.channel l h :=
    Finset.single_le_sum (f := fun l ↦ P.weight j l * P.channel l h)
      (fun l _ ↦ mul_nonneg (P.nonneg j l) (P.channel_nonneg l h)) (mem_univ k)
  have ind : 0 ≤ (if j = h then P.stop j else 0) := by
    split_ifs
    · exact (P.stop_pos j).le
    · exact le_rfl
  linarith

/-- Stopping elsewhere requires a first call. -/
theorem channel_off_le (P : Routing ι p) {j i : ι} (h : j ≠ i) : P.channel j i ≤ p := by
  rw [channel_entry_hit P j i]
  calc P.hit j i * P.channel i i ≤ p * 1 :=
        mul_le_mul (hit_le P h) (channel_le_one P i i) (P.channel_nonneg i i)
          ((hit_nonneg P j i).trans (hit_le P h))
    _ = p := mul_one p

section OneSource

variable (Q R : Routing ι p) (i₀ : ι)

local notation "B" => Routing.channel Q
local notation "C" => Routing.channel R

/-- If the change of sources is trivial in every row but `i₀`, and no row calls with probability
above one third, the covariances of distinct labels determine the channel. -/
theorem channel_eq_of_one_source (hp : p ≤ 1/3)
    (hrow : ∀ i, i ≠ i₀ → ∀ k, k ≠ i → (B⁻¹ * C) i k = 0)
    (hg : ∀ j l, j ≠ l → probeGram B j l = probeGram C j l) : B = C := by
  have hdet : IsUnit (B).det := (Matrix.isUnit_iff_isUnit_det _).mp Q.channel_unit
  obtain ⟨M, hM⟩ : ∃ M : Matrix ι ι ℝ, M = B⁻¹ * C := ⟨_, rfl⟩
  have hBM : B * M = C := by
    rw [hM]
    exact Matrix.mul_nonsing_inv_cancel_left _ _ hdet
  have rowsum (i : ι) : ∑ k, M i k = 1 := by
    have rs : M *ᵥ (1 : ι → ℝ) = 1 := by
      calc M *ᵥ (1 : ι → ℝ) = B⁻¹ *ᵥ (C *ᵥ 1) := by rw [hM, Matrix.mulVec_mulVec]
        _ = B⁻¹ *ᵥ (B *ᵥ 1) := by rw [R.channel_mul_one, Q.channel_mul_one]
        _ = 1 := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using congrFun rs i
  have offrow (i : ι) (hi : i ≠ i₀) (k : ι) : M i k = (1 : Matrix ι ι ℝ) i k := by
    by_cases hk : k = i
    · rw [hk, Matrix.one_apply_eq]
      have h := rowsum i
      rw [Finset.sum_eq_single i (fun l _ hl ↦ by rw [hM]; exact hrow i hi l hl) (by simp)] at h
      exact h
    · rw [Matrix.one_apply_ne (Ne.symm hk), hM]
      exact hrow i hi k hk
  obtain ⟨w, hw⟩ : ∃ w : ι → ℝ, ∀ k, w k = (1 : Matrix ι ι ℝ) i₀ k - M i₀ k := ⟨_, fun _ ↦ rfl⟩
  have one_sum : ∑ k, (1 : Matrix ι ι ℝ) i₀ k = 1 := by simp [Matrix.one_apply]
  have wsum : ∑ k, w k = 0 := by
    simp only [hw, Finset.sum_sub_distrib, rowsum, one_sum, sub_self]
  obtain ⟨β, hβ⟩ : ∃ β : ι → ℝ, ∀ j, β j = B j i₀ := ⟨_, fun _ ↦ rfl⟩
  have centry (j k : ι) : C j k = B j k - β j * w k := by
    rw [← hBM, Matrix.mul_apply, ← Finset.add_sum_erase univ _ (mem_univ i₀)]
    have rest : ∑ i ∈ univ.erase i₀, B j i * M i k =
        ∑ i ∈ univ.erase i₀, B j i * (1 : Matrix ι ι ℝ) i k :=
      Finset.sum_congr rfl fun i hi ↦ by rw [offrow i (Finset.ne_of_mem_erase hi) k]
    rw [rest]
    have full : ∑ i, B j i * (1 : Matrix ι ι ℝ) i k = B j k := by simp [Matrix.one_apply]
    rw [← Finset.add_sum_erase univ _ (mem_univ i₀)] at full
    rw [hw k, hβ j]
    linear_combination full
  obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, ∀ j, u j = ∑ k, B j k * w k := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ k, w k * w k := ⟨_, rfl⟩
  have key (j l : ι) (hjl : j ≠ l) : β l * u j + β j * u l = β j * β l * W := by
    have h := hg j l hjl
    simp only [probeGram, Matrix.mul_apply, Matrix.transpose_apply] at h
    have expand : ∑ k, C j k * C l k =
        ∑ k, B j k * B l k - β l * u j - β j * u l + β j * β l * W := by
      rw [hu j, hu l, hW, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [centry j k, centry l k]
      ring
    linarith
  have βpos : 0 < β i₀ := by
    rw [hβ]
    exact Q.channel_diag_pos i₀
  have βnn (j : ι) : 0 ≤ β j := by
    rw [hβ]
    exact Q.channel_nonneg j i₀
  have recover : w = B⁻¹ *ᵥ u := by
    have hu' : u = B *ᵥ w := by
      funext j
      rw [hu j]
      rfl
    rw [hu', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have invEntry (k j : ι) : B⁻¹ k j = ((1 : Matrix ι ι ℝ) k j - Q.weight k j) / Q.stop k := by
    rw [eq_div_iff (Q.stop_pos k).ne', mul_comm]
    exact Q.inverse_entry k j
  have nocall (k j : ι) (hβj : 0 < β j) (hβk : β k = 0) : Q.weight k j = 0 := by
    by_contra hne
    have pos : 0 < Q.weight k j := lt_of_le_of_ne (Q.nonneg k j) (Ne.symm hne)
    have hj : 0 < B j i₀ := by
      rw [← hβ]
      exact hβj
    have reach := channel_pos_of_call Q pos hj
    rw [← hβ, hβk] at reach
    exact lt_irrefl 0 reach
  have wzero_suffices (h : ∀ k, w k = 0) : B = C := by
    ext j k
    rw [centry, h k, mul_zero, sub_zero]
  apply wzero_suffices
  by_cases hA : ∃ j₁ j₂, j₁ ≠ i₀ ∧ j₂ ≠ i₀ ∧ j₁ ≠ j₂ ∧ 0 < β j₁ ∧ 0 < β j₂
  · -- two other players reach `i₀`: the three pair equations force `u = (W/2) β`
    obtain ⟨j₁, j₂, h1, h2, h12, b1, b2⟩ := hA
    have e1 := key i₀ j₁ (Ne.symm h1)
    have e2 := key i₀ j₂ (Ne.symm h2)
    have e3 := key j₁ j₂ h12
    have ui₀ : 2 * u i₀ = β i₀ * W := by
      have hprod : 0 < β j₁ * β j₂ := mul_pos b1 b2
      have e : (β j₁ * β j₂) * (2 * u i₀) = (β j₁ * β j₂) * (β i₀ * W) := by
        linear_combination β j₂ * e1 + β j₁ * e2 - β i₀ * e3
      exact mul_left_cancel₀ hprod.ne' e
    have uall (j : ι) : 2 * u j = β j * W := by
      by_cases hj : j = i₀
      · rw [hj]
        exact ui₀
      · have e := key i₀ j (Ne.symm hj)
        have e' : β i₀ * (2 * u j) = β i₀ * (β j * W) := by
          linear_combination 2 * e - β j * ui₀
        exact mul_left_cancel₀ βpos.ne' e'
    have wform (k : ι) : w k = W / 2 * (1 : Matrix ι ι ℝ) k i₀ := by
      have hvec : u = B *ᵥ (fun k ↦ W / 2 * (1 : Matrix ι ι ℝ) k i₀) := by
        funext j
        have hj := uall j
        simp only [Matrix.mulVec, dotProduct, Matrix.one_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← hβ j]
        linarith
      rw [recover, hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have hW0 : W = 0 := by
      have h := wsum
      simp only [wform, ← Finset.mul_sum] at h
      simp [Matrix.one_apply] at h
      linarith
    intro k
    rw [wform, hW0]
    ring
  · by_cases hB : ∃ j₁, j₁ ≠ i₀ ∧ 0 < β j₁
    · -- exactly one other player reaches `i₀`: the two-player problem
      obtain ⟨j₁, h1, b1⟩ := hB
      have others (j : ι) (hj0 : j ≠ i₀) (hj1 : j ≠ j₁) : β j = 0 := by
        by_contra hne
        exact hA ⟨j₁, j, h1, hj0, Ne.symm hj1, b1, lt_of_le_of_ne (βnn j) (Ne.symm hne)⟩
      have uzero (j : ι) (hj0 : j ≠ i₀) (hj1 : j ≠ j₁) : u j = 0 := by
        have e := key i₀ j (Ne.symm hj0)
        rw [others j hj0 hj1] at e
        simp only [zero_mul, mul_zero, zero_add] at e
        exact (mul_eq_zero.mp e).resolve_left βpos.ne'
      have wzero (k : ι) (hk0 : k ≠ i₀) (hk1 : k ≠ j₁) : w k = 0 := by
        rw [recover]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj0 : j = i₀
        · rw [hj0, invEntry, Matrix.one_apply_ne hk0, nocall k i₀ βpos (others k hk0 hk1)]
          simp
        · by_cases hj1 : j = j₁
          · rw [hj1, invEntry, Matrix.one_apply_ne hk1, nocall k j₁ b1 (others k hk0 hk1)]
            simp
          · rw [uzero j hj0 hj1, mul_zero]
      obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = w i₀ := ⟨_, rfl⟩
      have twosum (f : ι → ℝ) : ∑ k, f k * w k = f i₀ * w i₀ + f j₁ * w j₁ :=
        Finset.sum_eq_add i₀ j₁ (Ne.symm h1)
          (fun k _ hk ↦ by rw [wzero k hk.1 hk.2, mul_zero]) (by simp) (by simp)
      have wj : w j₁ = -ω := by
        have h := wsum
        rw [Finset.sum_eq_add i₀ j₁ (Ne.symm h1) (fun k _ hk ↦ wzero k hk.1 hk.2) (by simp)
          (by simp)] at h
        rw [hω]
        linarith
      have ui : u i₀ = ω * (B i₀ i₀ - B i₀ j₁) := by
        rw [hu, twosum, wj, ← hω]
        ring
      have uj : u j₁ = ω * (B j₁ i₀ - B j₁ j₁) := by
        rw [hu, twosum, wj, ← hω]
        ring
      have hWω : W = 2 * ω * ω := by
        rw [hW, twosum, wj, ← hω]
        ring
      have ω0 : ω = 0 := by
        by_contra hne
        have e := key i₀ j₁ (Ne.symm h1)
        rw [ui, uj, hWω, hβ i₀, hβ j₁] at e
        -- cancel `ω`
        have F : B j₁ i₀ * (B i₀ i₀ - B i₀ j₁) + B i₀ i₀ * (B j₁ i₀ - B j₁ j₁) =
            2 * ω * (B i₀ i₀ * B j₁ i₀) := by
          have e' : ω * (B j₁ i₀ * (B i₀ i₀ - B i₀ j₁) + B i₀ i₀ * (B j₁ i₀ - B j₁ j₁)) =
              ω * (2 * ω * (B i₀ i₀ * B j₁ i₀)) := by linear_combination e
          exact mul_left_cancel₀ hne e'
        have apos : 0 < B i₀ i₀ := Q.channel_diag_pos i₀
        have bpos : 0 < B j₁ i₀ := by
          rw [← hβ]
          exact b1
        have cnn : 0 ≤ B i₀ j₁ := Q.channel_nonneg i₀ j₁
        have dlow : 1 - p ≤ B j₁ j₁ := diag_ge Q j₁
        have bup : B j₁ i₀ ≤ p := channel_off_le Q h1
        have cdlow : 1 - p ≤ C j₁ j₁ := diag_ge R j₁
        have cbup : C j₁ i₀ ≤ p := channel_off_le R h1
        rw [centry j₁ j₁, hβ j₁, wj] at cdlow
        rw [centry j₁ i₀, hβ j₁, ← hω] at cbup
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · -- `ω < 0`: read the bounds off the second network
          have h1' : B i₀ i₀ * (B j₁ j₁ + B j₁ i₀ * ω) ≤ (2 - ω) * (B i₀ i₀ * B j₁ i₀) := by
            nlinarith [mul_nonneg bpos.le cnn]
          have h2' : B j₁ j₁ + B j₁ i₀ * ω ≤ (2 - ω) * B j₁ i₀ := by
            by_contra hcon
            have hlt : (2 - ω) * B j₁ i₀ < B j₁ j₁ + B j₁ i₀ * ω := lt_of_not_ge hcon
            nlinarith [mul_lt_mul_of_pos_left hlt apos]
          nlinarith [mul_pos (neg_pos.mpr hneg) bpos]
        · -- `ω > 0`: read the bounds off the first network
          have h1' : B i₀ i₀ * B j₁ j₁ < 2 * (B i₀ i₀ * B j₁ i₀) := by
            nlinarith [mul_pos (mul_pos hpos apos) bpos, mul_nonneg bpos.le cnn]
          have h2' : B j₁ j₁ < 2 * B j₁ i₀ := by
            by_contra hcon
            have hge : 2 * B j₁ i₀ ≤ B j₁ j₁ := not_lt.mp hcon
            nlinarith [mul_le_mul_of_nonneg_left hge apos.le]
          linarith
      intro k
      by_cases hk0 : k = i₀
      · rw [hk0, ← hω, ω0]
      · by_cases hk1 : k = j₁
        · rw [hk1, wj, ω0, neg_zero]
        · exact wzero k hk0 hk1
    · -- nobody else reaches `i₀`
      have others (j : ι) (hj0 : j ≠ i₀) : β j = 0 := by
        by_contra hne
        exact hB ⟨j, hj0, lt_of_le_of_ne (βnn j) (Ne.symm hne)⟩
      have uzero (j : ι) (hj0 : j ≠ i₀) : u j = 0 := by
        have e := key i₀ j (Ne.symm hj0)
        rw [others j hj0] at e
        simp only [zero_mul, mul_zero, zero_add] at e
        exact (mul_eq_zero.mp e).resolve_left βpos.ne'
      have wzero (k : ι) (hk0 : k ≠ i₀) : w k = 0 := by
        rw [recover]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj0 : j = i₀
        · rw [hj0, invEntry, Matrix.one_apply_ne hk0, nocall k i₀ βpos (others k hk0)]
          simp
        · rw [uzero j hj0, mul_zero]
      intro k
      by_cases hk : k = i₀
      · have h := wsum
        rw [Finset.sum_eq_single i₀ (fun l _ hl ↦ wzero l hl) (by simp)] at h
        rw [hk]
        exact h
      · exact wzero k hk

end OneSource

/-- If only the calls made by `i₀` can be hidden and no row calls with probability above one
third, two runs at distinct labels identify the routing. -/
theorem weight_eq_of_one_source {𝒥 : Finset (Finset ι)} {Q R : Routing ι p} {t r : ℕ}
    (h : DesignAgree 𝒥 Q R t r) (ht : 2 ≤ t) (hr : 1 ≤ r) (hp : p ≤ 1/3) (i₀ : ι)
    (hcov : ∀ a b, a ≠ b → b ≠ i₀ → ∃ J ∈ 𝒥, a ∈ J ∧ b ∉ J) : Q.weight = R.weight := by
  apply Q.weight_eq_of_channel_eq
  have passive : PolicyIdentification.Agree Q.channel R.channel t r := h.1
  refine channel_eq_of_one_source Q R i₀ hp (fun i hi k hk ↦ ?_)
    (fun j l hjl ↦ gram_off_eq passive ht hr hjl)
  obtain ⟨J, hJ, hkJ, hiJ⟩ := hcov k i hk hi
  exact sep_entry Q R J (fun j k hk ↦ h.cut_eq (by omega) hr hJ j hk) hiJ hkJ

/-- **One hidden caller.** For a design in which every ordered pair with source other than `i₀`
is covered, while some pair with source `i₀` is not, the routing is identified exactly when two
runs are allowed, with a repeat unless no row calls with probability above one third. -/
theorem design_one_source_iff (𝒥 : Finset (Finset ι)) (i₀ : ι)
    (hcov : ∀ a b, a ≠ b → b ≠ i₀ → ∃ J ∈ 𝒥, a ∈ J ∧ b ∉ J)
    {a : ι} (hai : a ≠ i₀) (hunc : ∀ J ∈ 𝒥, a ∈ J → i₀ ∈ J) (hp0 : 0 < p) (hp1 : p < 1)
    (t r : ℕ) :
    (∀ Q R : Routing ι p, DesignAgree 𝒥 Q R t r → Q.weight = R.weight) ↔
      2 ≤ t ∧ (2 ≤ r ∨ (1 ≤ r ∧ p ≤ 1/3)) := by
  constructor
  · intro identify
    by_contra hbad
    by_cases low : t ≤ 1 ∨ r = 0
    · obtain ⟨Q, R, hne, hagree⟩ := exists_uncovered_witness hai hunc hp0 hp1 low
      exact hne (identify Q R hagree)
    · have ht : 2 ≤ t := by omega
      have hr1 : r ≤ 1 := by
        by_contra hr
        exact hbad ⟨ht, Or.inl (by omega)⟩
      have hp3 : 1/3 < p := by
        by_contra hp
        exact hbad ⟨ht, Or.inr ⟨by omega, not_lt.mp hp⟩⟩
      obtain ⟨Q, R, hne, hagree⟩ := exists_third_design_witness hai hunc hp3 hp1 (t := t) hr1
      exact hne (identify Q R hagree)
  · rintro ⟨ht, hr | ⟨hr, hp⟩⟩ Q R h
    · refine weight_eq_of_design h ht hr fun x y w hxy hxw ↦ ?_
      by_contra hne
      have hyx : x ≠ y := fun e ↦ hne (Or.inl e)
      -- twins are mutually uncovered, so both would have to be `i₀`
      have hx : x = i₀ := by
        by_contra hxi
        obtain ⟨J, hJ, hyJ, hxJ⟩ := hcov y x (Ne.symm hyx) hxi
        exact hxJ ((hxy J hJ).mpr hyJ)
      have hy : y = i₀ := by
        by_contra hyi
        obtain ⟨J, hJ, hxJ, hyJ⟩ := hcov x y hyx hyi
        exact hyJ ((hxy J hJ).mp hxJ)
      exact hyx (hx.trans hy.symm)
    · exact weight_eq_of_one_source h ht hr hp i₀ hcov

end PolicyIdentification.Active

namespace PolicyIdentification.Execution

open ProgramEquilibrium Finset
open scoped ENNReal BigOperators

variable {n : ℕ} {p : ℝ}

/-- **One missing target, for interpreter runs.** -/
theorem interpreter_design_one_target (𝒥 : Finset (Finset (Fin n))) (z : Fin n)
    (hcov : ∀ caller target, caller ≠ target → target ≠ z → Active.Covers 𝒥 caller target)
    {b : Fin n} (hbz : z ≠ b) (hunc : ∀ J ∈ 𝒥, z ∈ J → b ∈ J) (hp0 : 0 < p) (hp1 : p < 1)
    (t r : ℕ) :
    (∀ Q R : PolicyIdentification.Routing (Fin n) p,
      DesignRunAgree 𝒥 Q R t r → Q.weight = R.weight) ↔
        2 ≤ t ∧ (2 ≤ r ∨ (1 ≤ r ∧ p ≤ 1/3)) := by
  simp only [designRunAgree_iff]
  exact Active.design_one_target_iff 𝒥 z (fun a b hab ↦ hcov b a hab.symm) hbz hunc hp0 hp1 t r

/-- **One hidden caller, for interpreter runs.** -/
theorem interpreter_design_one_source (𝒥 : Finset (Finset (Fin n))) (i₀ : Fin n)
    (hcov : ∀ caller target, caller ≠ target → caller ≠ i₀ → Active.Covers 𝒥 caller target)
    {a : Fin n} (hai : a ≠ i₀) (hunc : ∀ J ∈ 𝒥, a ∈ J → i₀ ∈ J) (hp0 : 0 < p) (hp1 : p < 1)
    (t r : ℕ) :
    (∀ Q R : PolicyIdentification.Routing (Fin n) p,
      DesignRunAgree 𝒥 Q R t r → Q.weight = R.weight) ↔
        2 ≤ t ∧ (2 ≤ r ∨ (1 ≤ r ∧ p ≤ 1/3)) := by
  simp only [designRunAgree_iff]
  exact Active.design_one_source_iff 𝒥 i₀ (fun a b hab ↦ hcov b a hab.symm) hai hunc hp0 hp1 t r

end PolicyIdentification.Execution
