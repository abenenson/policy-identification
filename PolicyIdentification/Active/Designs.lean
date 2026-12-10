module

public import PolicyIdentification.Active.Ladder

/-!
# Designs of simultaneous substitutions: twins

A design is a family `𝒥` of player sets. In an episode the observer may replace the programs of
all players of one set `J ∈ 𝒥` by constants of her choice. Two players are twins when no set of
the design separates them. Single substituted runs give the absorption probabilities into each
`J`, which force the orthogonal change of sources to respect every `J` and hence every twin class.
Twin classes of size at most two then leave no freedom.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Active

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Replace the programs of all players in `J` by immediate returns. -/
def cut (Q : Routing ι p) (J : Finset ι) : Routing ι p where
  weight j k := if j ∈ J then 0 else Q.weight j k
  nonneg j k := by split <;> simp [Q.nonneg]
  loopless j := by simp [Q.loopless]
  budget j := by
    by_cases hj : j ∈ J
    · simp [hj, le_trans (sum_nonneg fun k _ ↦ Q.nonneg j k) (Q.budget j)]
    · simpa [hj] using Q.budget j
  subcritical := Q.subcritical

theorem cut_weight_of_mem (Q : Routing ι p) {J : Finset ι} {j : ι} (hj : j ∈ J) (k : ι) :
    (cut Q J).weight j k = 0 := by simp [cut, hj]

theorem cut_weight_of_notMem (Q : Routing ι p) {J : Finset ι} {j : ι} (hj : j ∉ J) (k : ι) :
    (cut Q J).weight j k = Q.weight j k := by simp [cut, hj]

theorem cut_stop_of_mem (Q : Routing ι p) {J : Finset ι} {j : ι} (hj : j ∈ J) :
    (cut Q J).stop j = 1 := by simp [Routing.stop, cut, hj]

/-- First-entry decomposition into a set: to stop at a member `k` of `J`, a root first enters
`J` somewhere and continues from there. -/
theorem first_entry (Q : Routing ι p) (J : Finset ι) {k : ι} (hk : k ∈ J) (j : ι) :
    Q.channel j k = ∑ i, (cut Q J).channel j i * (if i ∈ J then Q.channel i k else 0) := by
  have key : (cut Q J).channel *ᵥ (fun i ↦ if i ∈ J then Q.channel i k else 0) =
      fun i ↦ Q.channel i k := by
    apply (cut Q J).reward_unique
    funext i
    rw [Pi.add_apply, Matrix.mulVec_diagonal]
    by_cases hi : i ∈ J
    · simp [Matrix.mulVec, dotProduct, cut_weight_of_mem Q hi, cut_stop_of_mem Q hi, hi]
    · have hik : i ≠ k := fun h ↦ hi (h ▸ hk)
      have e := Q.channel_entry i k
      rw [ite_eq_right hik, zero_add] at e
      simp only [Matrix.mulVec, dotProduct, cut_weight_of_notMem Q hi, hi, ↓reduceIte, mul_zero,
        zero_add]
      exact e
  exact (congrFun key j).symm

/-- Rows of the inverse channel outside `J` annihilate the absorption columns of the cut
network. -/
theorem inv_mul_cut (Q : Routing ι p) (J : Finset ι) {i l : ι} (hi : i ∉ J) (hl : l ∈ J) :
    ∑ j, Q.channel⁻¹ i j * (cut Q J).channel j l = 0 := by
  have hil : i ≠ l := fun h ↦ hi (h ▸ hl)
  have e := (cut Q J).channel_entry i l
  rw [ite_eq_right hil, zero_add] at e
  simp only [cut_weight_of_notMem Q hi] at e
  have s : Q.stop i * ∑ j, Q.channel⁻¹ i j * (cut Q J).channel j l = 0 := by
    rw [Finset.mul_sum]
    have term : ∀ j, Q.stop i * (Q.channel⁻¹ i j * (cut Q J).channel j l) =
        ((1 : Matrix ι ι ℝ) i j - Q.weight i j) * (cut Q J).channel j l := by
      intro j
      rw [← mul_assoc, Q.inverse_entry]
    simp only [term, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    linarith
  exact (mul_eq_zero.mp s).resolve_left (Q.stop_pos i).ne'

/-- If the absorption columns into `J` agree, the change of sources maps the coordinates of
`J` into themselves. -/
theorem sep_entry (Q R : Routing ι p) (J : Finset ι)
    (hA : ∀ j, ∀ k ∈ J, (cut Q J).channel j k = (cut R J).channel j k)
    {i k : ι} (hi : i ∉ J) (hk : k ∈ J) : (Q.channel⁻¹ * R.channel) i k = 0 := by
  have step : ∀ j, R.channel j k =
      ∑ l, (cut Q J).channel j l * (if l ∈ J then R.channel l k else 0) := by
    intro j
    rw [first_entry R J hk j]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l ∈ J
    · rw [hA j l hl]
    · rw [ite_eq_right hl, mul_zero, mul_zero]
  rw [Matrix.mul_apply]
  calc ∑ j, Q.channel⁻¹ i j * R.channel j k
      = ∑ j, ∑ l, Q.channel⁻¹ i j *
          ((cut Q J).channel j l * (if l ∈ J then R.channel l k else 0)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [step j, Finset.mul_sum]
    _ = ∑ l, (∑ j, Q.channel⁻¹ i j * (cut Q J).channel j l) *
          (if l ∈ J then R.channel l k else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hl : l ∈ J
        · rw [inv_mul_cut Q J hi hl, zero_mul]
        · rw [ite_eq_right hl, mul_zero]

/-- No set of the design separates `x` from `y`. -/
def Twin (𝒥 : Finset (Finset ι)) (x y : ι) : Prop := ∀ J ∈ 𝒥, (x ∈ J ↔ y ∈ J)

omit [Fintype ι] [DecidableEq ι] in
theorem Twin.symm {𝒥 : Finset (Finset ι)} {x y : ι} (h : Twin 𝒥 x y) : Twin 𝒥 y x :=
  fun J hJ ↦ (h J hJ).symm

omit [Fintype ι] [DecidableEq ι] in
theorem Twin.trans {𝒥 : Finset (Finset ι)} {x y z : ι} (h : Twin 𝒥 x y) (h' : Twin 𝒥 y z) :
    Twin 𝒥 x z := fun J hJ ↦ (h J hJ).trans (h' J hJ)

/-- Two axes that an orthogonal, row-stochastic change of sources keeps to themselves are
fixed: the swap would exchange two stopping columns, against their strict maxima. -/
theorem pair_block (Q R : Routing ι p) {O : Matrix ι ι ℝ} (ho : O * O.transpose = 1)
    (hBO : Q.channel * O = R.channel) (rowsum : ∀ i, ∑ j, O i j = 1) {x y : ι} (hxy : x ≠ y)
    (off : ∀ k, k ≠ x → k ≠ y → O x k = 0 ∧ O y k = 0 ∧ O k x = 0 ∧ O k y = 0) :
    O x x = 1 ∧ O x y = 0 ∧ O y x = 0 ∧ O y y = 1 := by
  have yx : y ≠ x := Ne.symm hxy
  have sumx (f : ι → ℝ) (hf : ∀ l, l ≠ x → l ≠ y → f l = 0) : ∑ l, f l = f x + f y :=
    Finset.sum_eq_add x y hxy (fun l _ hl ↦ hf l hl.1 hl.2) (by simp) (by simp)
  have dot (i j : ι) : ∑ l, O i l * O j l = (1 : Matrix ι ι ℝ) i j := by
    have h := congrFun (congrFun ho i) j
    rw [Matrix.mul_apply] at h
    simpa only [Matrix.transpose_apply] using h
  have rx : O x x + O x y = 1 := by
    have h := rowsum x
    rwa [sumx (fun l ↦ O x l) (fun l hl1 hl2 ↦ (off l hl1 hl2).1)] at h
  have ry : O y x + O y y = 1 := by
    have h := rowsum y
    rwa [sumx (fun l ↦ O y l) (fun l hl1 hl2 ↦ (off l hl1 hl2).2.1)] at h
  have nx : O x x * O x x + O x y * O x y = 1 := by
    have h := dot x x
    rwa [sumx (fun l ↦ O x l * O x l) (fun l hl1 hl2 ↦ by
      rw [(off l hl1 hl2).1, mul_zero]), Matrix.one_apply_eq] at h
  have oxy : O x x * O y x + O x y * O y y = 0 := by
    have h := dot x y
    rwa [sumx (fun l ↦ O x l * O y l) (fun l hl1 hl2 ↦ by
      rw [(off l hl1 hl2).1, zero_mul]), Matrix.one_apply_ne hxy] at h
  have ax : O x x = 1 ∨ O x x = 0 := by
    have h : O x x * (O x x - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)
  rcases ax with a1 | a0
  · have b0 : O x y = 0 := by linarith
    have g0 : O y x = 0 := by
      rw [a1, b0] at oxy
      linarith
    exact ⟨a1, b0, g0, by linarith⟩
  · exfalso
    have b1 : O x y = 1 := by linarith
    have d0 : O y y = 0 := by
      rw [a0, b1] at oxy
      linarith
    have g1 : O y x = 1 := by linarith
    have cx (i : ι) : R.channel i x = Q.channel i y := by
      rw [← hBO, Matrix.mul_apply, sumx (fun l ↦ Q.channel i l * O l x) (fun l hl1 hl2 ↦ by
        rw [(off l hl1 hl2).2.2.1, mul_zero]), a0, g1]
      ring
    have h1 := R.channel_lt_diag yx
    have h2 := Q.channel_lt_diag hxy
    rw [cx y, cx x] at h1
    exact lt_asymm h1 h2

/-- **Twin rigidity.** Covariances together with the absorption probabilities into every set
of the design determine the stopping channel as soon as no three players are mutual twins. -/
theorem channel_eq_of_twins (Q R : Routing ι p) (𝒥 : Finset (Finset ι))
    (hg : probeGram Q.channel = probeGram R.channel)
    (hA : ∀ J ∈ 𝒥, ∀ j, ∀ k ∈ J, (cut Q J).channel j k = (cut R J).channel j k)
    (hm : ∀ x y z, Twin 𝒥 x y → Twin 𝒥 x z → x = y ∨ x = z ∨ y = z) :
    Q.channel = R.channel := by
  have hdetQ : IsUnit Q.channel.det := (Matrix.isUnit_iff_isUnit_det _).mp Q.channel_unit
  have hdetR : IsUnit R.channel.det := (Matrix.isUnit_iff_isUnit_det _).mp R.channel_unit
  set O := Q.channel⁻¹ * R.channel with hO
  have ho : O * O.transpose = 1 := orthogonal_of_gram Q.channel_unit hg
  have ho' : O.transpose * O = 1 := mul_eq_one_comm.mp ho
  have hBO : Q.channel * O = R.channel := Matrix.mul_nonsing_inv_cancel_left _ _ hdetQ
  have hT : O.transpose = R.channel⁻¹ * Q.channel := by
    have e : O * (R.channel⁻¹ * Q.channel) = 1 := by
      rw [hO, Matrix.mul_assoc, ← Matrix.mul_assoc R.channel, Matrix.mul_nonsing_inv _ hdetR,
        Matrix.one_mul, Matrix.nonsing_inv_mul _ hdetQ]
    calc O.transpose = O.transpose * (O * (R.channel⁻¹ * Q.channel)) := by
          rw [e, Matrix.mul_one]
      _ = (O.transpose * O) * (R.channel⁻¹ * Q.channel) := (Matrix.mul_assoc _ _ _).symm
      _ = R.channel⁻¹ * Q.channel := by rw [ho', Matrix.one_mul]
  have sep (J : Finset ι) (hJ : J ∈ 𝒥) {i k : ι} (hi : i ∉ J) (hk : k ∈ J) :
      O i k = 0 ∧ O k i = 0 := by
    refine ⟨sep_entry Q R J (hA J hJ) hi hk, ?_⟩
    have h := sep_entry R Q J (fun j k hk ↦ (hA J hJ j k hk).symm) hi hk
    rw [← hT] at h
    exact h
  have offtwin (i k : ι) (h : ¬Twin 𝒥 i k) : O i k = 0 := by
    obtain ⟨J, hJ, hne⟩ : ∃ J ∈ 𝒥, ¬(i ∈ J ↔ k ∈ J) := by
      by_contra hcon
      apply h
      intro J hJ
      by_contra hne
      exact hcon ⟨J, hJ, hne⟩
    by_cases hi : i ∈ J
    · have hk : k ∉ J := fun hk ↦ hne ⟨fun _ ↦ hk, fun _ ↦ hi⟩
      exact (sep J hJ hk hi).2
    · have hk : k ∈ J := by
        by_contra hk
        exact hne ⟨fun h ↦ absurd h hi, fun h ↦ absurd h hk⟩
      exact (sep J hJ hi hk).1
  have rowsum (i : ι) : ∑ j, O i j = 1 := by
    have rs : O *ᵥ (1 : ι → ℝ) = 1 := by
      calc O *ᵥ (1 : ι → ℝ) = Q.channel⁻¹ *ᵥ (R.channel *ᵥ 1) := by
            rw [hO, Matrix.mulVec_mulVec]
        _ = Q.channel⁻¹ *ᵥ (Q.channel *ᵥ 1) := by rw [R.channel_mul_one, Q.channel_mul_one]
        _ = 1 := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetQ, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using congrFun rs i
  have rowid (x k : ι) : O x k = (1 : Matrix ι ι ℝ) x k := by
    by_cases hx : ∃ y, y ≠ x ∧ Twin 𝒥 x y
    · obtain ⟨y, hyx, hxy⟩ := hx
      have nottwin (k : ι) (hkx : k ≠ x) (hky : k ≠ y) : ¬Twin 𝒥 x k ∧ ¬Twin 𝒥 y k := by
        constructor
        · intro h
          rcases hm x y k hxy h with e | e | e
          · exact hyx e.symm
          · exact hkx e.symm
          · exact hky e.symm
        · intro h
          rcases hm x y k hxy (hxy.trans h) with e | e | e
          · exact hyx e.symm
          · exact hkx e.symm
          · exact hky e.symm
      have blk := pair_block Q R ho hBO rowsum (Ne.symm hyx) (fun k hkx hky ↦
        ⟨offtwin x k (nottwin k hkx hky).1, offtwin y k (nottwin k hkx hky).2,
          offtwin k x (fun h ↦ (nottwin k hkx hky).1 h.symm),
          offtwin k y (fun h ↦ (nottwin k hkx hky).2 h.symm)⟩)
      by_cases hkx : k = x
      · rw [hkx, blk.1, Matrix.one_apply_eq]
      · by_cases hky : k = y
        · rw [hky, blk.2.1, Matrix.one_apply_ne (Ne.symm hyx)]
        · rw [offtwin x k (nottwin k hkx hky).1, Matrix.one_apply_ne (Ne.symm hkx)]
    · have alone (k : ι) (hk : k ≠ x) : O x k = 0 := offtwin x k (fun h ↦ hx ⟨k, hk, h⟩)
      by_cases hkx : k = x
      · rw [hkx, Matrix.one_apply_eq]
        have h := rowsum x
        rw [Finset.sum_eq_single x (fun l _ hl ↦ alone l hl) (by simp)] at h
        exact h
      · rw [alone k hkx, Matrix.one_apply_ne (Ne.symm hkx)]
  have hO1 : O = 1 := by
    ext x k
    exact rowid x k
  rw [← hBO, hO1, Matrix.mul_one]

end PolicyIdentification.Active
