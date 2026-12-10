module

public import PolicyIdentification.Completion

/-!
# Identification from four probes with three allowed at a label

Recovering the labelled routing identifies every causal and evidential policy value
derived from the copy model. The proof first uses the classical fourth-power rigidity
of an orthogonal change of independent components, then labels each stopping column.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem fourth_power_transform (L B : Matrix ι ι ℝ) (i : ι) :
    ∑ h, ((L * B) i h)^4 =
      ∑ u : Fin 4 → ι, (∏ j, L i (u j)) * fourth B (u 0) (u 1) (u 2) (u 3) := by
  simp only [Matrix.mul_apply, Fintype.sum_pow, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.mul_sum]
  simp [fourth, Fin.prod_univ_succ, mul_assoc]

/-- A row with both squared norm and fourth-power sum one has a single signed unit entry. -/
theorem signed_axis {v : ι → ℝ} (h2 : ∑ j, v j ^ 2 = 1) (h4 : ∑ j, v j ^ 4 = 1) :
    ∃ j, (v j = 1 ∨ v j = -1) ∧ ∀ k, k ≠ j → v k = 0 := by
  have bound (j : ι) : v j ^ 2 ≤ 1 := h2 ▸ single_le_sum (f := fun j ↦ v j ^ 2)
    (fun i _ ↦ sq_nonneg _) (mem_univ j)
  have diff (j : ι) : 0 ≤ v j ^ 2 - v j ^ 4 := by
    nlinarith [mul_nonneg (sq_nonneg (v j)) (sub_nonneg.mpr (bound j))]
  have zeroSum : ∑ j, (v j ^ 2 - v j ^ 4) = 0 := by rw [sum_sub_distrib, h2, h4, sub_self]
  have zero := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ diff j)).mp zeroSum
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! hn
    simp [hn] at h2
  have hprod : v j ^ 2 * (1 - v j ^ 2) = 0 := by nlinarith only [zero j (mem_univ j)]
  have hone : v j ^ 2 = 1 := by
    have := (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ hj)
    linarith
  refine ⟨j, ?_, ?_⟩
  · have h : (v j - 1) * (v j + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · intro k hk
    have hz : ∑ l ∈ univ.erase j, v l ^ 2 = 0 := by
      rw [sum_erase_eq_sub (mem_univ j), h2, hone]
      norm_num
    have hk' := (sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg (v l))).mp hz k
      (mem_erase.mpr ⟨hk, mem_univ _⟩)
    exact by_contra fun h ↦ pow_ne_zero 2 h hk'

/-- Equal probe covariances give an orthogonal change of coordinates. -/
theorem orthogonal_of_gram {B C : Matrix ι ι ℝ} (hb : IsUnit B)
    (hg : probeGram B = probeGram C) : (B⁻¹ * C) * (B⁻¹ * C).transpose = 1 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hb
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B⁻¹ C, ← show B * B.transpose =
    C * C.transpose from hg, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul,
    ← transpose_mul, Matrix.nonsing_inv_mul _ hu, transpose_one]

private theorem transformed_axis {B C : Matrix ι ι ℝ} (hb : IsUnit B) (hg : probeGram B = probeGram C)
    (hf : fourth B = fourth C) (i : ι) :
    ∃ j, ((B⁻¹ * C) i j = 1 ∨ (B⁻¹ * C) i j = -1) ∧
      ∀ k, k ≠ j → (B⁻¹ * C) i k = 0 := by
  apply signed_axis
  · simpa [Matrix.mul_apply, pow_two, mul_comm] using
      congrArg (fun A : Matrix ι ι ℝ ↦ A i i) (orthogonal_of_gram hb hg)
  · rw [fourth_power_transform, ← hf, ← fourth_power_transform,
      Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det _).mp hb)]
    simp [Matrix.one_apply, ite_pow]

/-- The classical ICA ambiguity for fair independent signs. Equal covariance and fourth
tensors force the change of sources to be a signed permutation of the axes. -/
theorem signed_permutation {B C : Matrix ι ι ℝ} (hb : IsUnit B) (hg : probeGram B = probeGram C)
    (hf : fourth B = fourth C) :
    ∃ σ : Equiv.Perm ι, ∀ i, ((B⁻¹ * C) i (σ i) = 1 ∨ (B⁻¹ * C) i (σ i) = -1) ∧
      ∀ k, k ≠ σ i → (B⁻¹ * C) i k = 0 := by
  let O := B⁻¹ * C
  choose f unit zero using transformed_axis hb hg hf
  have nonzero (i) : O i (f i) ≠ 0 := by rcases unit i with h | h <;> simp [O, h]
  have inj : Function.Injective f := by
    intro i j he
    by_contra hij
    have dot := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) (orthogonal_of_gram hb hg)
    change (∑ k, O i k * O j k) = (1 : Matrix ι ι ℝ) i j at dot
    rw [Matrix.one_apply_ne hij, sum_eq_single (f i)] at dot
    · exact mul_ne_zero (nonzero i) (he.symm ▸ nonzero j) dot
    · intro k _ hk
      rw [show O i k = 0 from zero i k hk, zero_mul]
    · simp
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun i ↦ ⟨unit i, zero i⟩⟩

/-- At total budget four and coordinate budget three the joint laws determine every
routing weight, hence every causal and evidential policy value in the copy model. -/
theorem weight_eq_of_agree {p : ℝ} (Q R : Routing ι p) {t r : ℕ} (ht : 4 ≤ t) (hr : 3 ≤ r)
    (h : Agree Q.channel R.channel t r) : Q.weight = R.weight := by
  apply Q.weight_eq_of_channel_eq
  let O := Q.channel⁻¹ * R.channel
  have hg := h.gram_eq (by omega) (by omega)
  have hf := h.fourth_eq Q.channel_unit R.channel_unit ht hr
  have ho : O * O.transpose = 1 := orthogonal_of_gram Q.channel_unit hg
  have hR : Q.channel * O = R.channel :=
    Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.channel_unit)
  have hQ : R.channel * O.transpose = Q.channel := by rw [← hR, Matrix.mul_assoc, ho, mul_one]
  obtain ⟨σ, hσ⟩ := signed_permutation Q.channel_unit hg hf
  ext x i
  let j := σ i
  obtain ⟨hunit, hzero⟩ := hσ i
  have col (y : ι) : Q.channel y i = R.channel y j * O i j := by
    calc
      _ = (R.channel * O.transpose) y i := congrArg (fun M : Matrix ι ι ℝ ↦ M y i) hQ.symm
      _ = _ := Finset.sum_eq_single j (fun k _ hk ↦ by
          change R.channel y k * O i k = 0
          rw [show O i k = 0 from hzero k hk, mul_zero]) (by simp)
  rcases hunit with hp | hn
  · have same (y : ι) : Q.channel y i = R.channel y j := by
      simpa only [show O i j = 1 from hp, mul_one] using col y
    have hij : i = j := by
      by_contra hne
      have h₁ := Q.channel_lt_diag (Ne.symm hne)
      have h₂ := R.channel_lt_diag hne
      linarith [same i, same j]
    simpa only [hij] using same x
  · have hneg := col i
    rw [show O i j = -1 from hn] at hneg
    linarith [Q.channel_diag_pos i, R.channel_nonneg i j]

/-- Every policy valuation that is a function of the routing weights is identified. -/
theorem value_eq_of_agree {p : ℝ} (Q R : Routing ι p) {t r : ℕ} (ht : 4 ≤ t) (hr : 3 ≤ r)
    (h : Agree Q.channel R.channel t r) {α : Type*} (value : Matrix ι ι ℝ → α) :
    value Q.weight = value R.weight := congrArg value (weight_eq_of_agree Q R ht hr h)

end PolicyIdentification
