module

public import PolicyIdentification.Active.Basic

/-!
# Two untouched players: covariances suffice

Equal covariances make the change of sources `O = B⁻¹ C` orthogonal. A known first-entry column
pins the corresponding axis of `O`. Row sums of a stopping channel are one, so `O` also fixes the
all-ones vector. On at most two remaining axes an orthogonal matrix fixing the all-ones vector is
the identity or the swap, and the swap contradicts the strict column maxima.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Active

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Each channel entry is the first-entry probability times the diagonal stopping mass. -/
theorem channel_entry_hit (P : Routing ι p) (j k : ι) :
    P.channel j k = P.hit j k * P.channel k k := by
  have h := congrFun (congrFun P.channel_eq_hit_mul_diag j) k
  rwa [Matrix.mul_diagonal] at h

/-- Covariances together with the first-entry columns of all players other than `x` and `y`
determine the stopping channel. -/
theorem channel_eq_of_gram_of_hit (Q R : Routing ι p) (x y : ι)
    (hg : probeGram Q.channel = probeGram R.channel)
    (hh : ∀ k, k ≠ x → k ≠ y → ∀ j, Q.hit j k = R.hit j k) : Q.channel = R.channel := by
  have hdet : IsUnit Q.channel.det := (Matrix.isUnit_iff_isUnit_det _).mp Q.channel_unit
  set O := Q.channel⁻¹ * R.channel with hO
  have ho : O * O.transpose = 1 := orthogonal_of_gram Q.channel_unit hg
  have ho' : O.transpose * O = 1 := mul_eq_one_comm.mp ho
  have hBO : Q.channel * O = R.channel := Matrix.mul_nonsing_inv_cancel_left _ _ hdet
  have col (k : ι) (hx : k ≠ x) (hy : k ≠ y) (i : ι) : O i k = (1 : Matrix ι ι ℝ) i k := by
    set lam := R.channel k k / Q.channel k k with hlam
    have qne : Q.channel k k ≠ 0 := (Q.channel_diag_pos k).ne'
    have lpos : 0 < lam := div_pos (R.channel_diag_pos k) (Q.channel_diag_pos k)
    have scaled (j : ι) : R.channel j k = lam * Q.channel j k := by
      rw [channel_entry_hit R j k, channel_entry_hit Q j k, ← hh k hx hy j, hlam]
      field_simp
    have form (i : ι) : O i k = lam * (1 : Matrix ι ι ℝ) i k := by
      calc O i k = ∑ j, Q.channel⁻¹ i j * R.channel j k := by rw [hO, Matrix.mul_apply]
        _ = ∑ j, lam * (Q.channel⁻¹ i j * Q.channel j k) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [scaled]
          ring
        _ = lam * (Q.channel⁻¹ * Q.channel) i k := by rw [← Finset.mul_sum, Matrix.mul_apply]
        _ = lam * (1 : Matrix ι ι ℝ) i k := by rw [Matrix.nonsing_inv_mul _ hdet]
    have unit : lam * lam = 1 := by
      have h := congrFun (congrFun ho' k) k
      rw [Matrix.mul_apply, Finset.sum_eq_single k] at h
      · simpa [form, Matrix.transpose_apply] using h
      · intro j _ hj
        rw [form j, Matrix.one_apply_ne hj]
        ring
      · simp
    have lam_one : lam = 1 := by
      rcases mul_self_eq_one_iff.mp unit with h | h
      · exact h
      · linarith
    rw [form, lam_one, one_mul]
  have row (k : ι) (hx : k ≠ x) (hy : k ≠ y) (j : ι) : O k j = (1 : Matrix ι ι ℝ) k j := by
    have h := congrFun (congrFun ho k) k
    rw [Matrix.mul_apply] at h
    simp only [Matrix.transpose_apply, Matrix.one_apply_eq] at h
    have diag : O k k = 1 := by rw [col k hx hy k, Matrix.one_apply_eq]
    by_cases hj : j = k
    · rw [hj, diag, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne (Ne.symm hj)]
      have rest : ∑ l ∈ univ.erase k, O k l * O k l = 0 := by
        rw [Finset.sum_erase_eq_sub (mem_univ k), h, diag]
        norm_num
      have z := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ mul_self_nonneg (O k l))).mp rest j
        (mem_erase.mpr ⟨hj, mem_univ _⟩)
      exact mul_self_eq_zero.mp z
  have rowsum (i : ι) : ∑ j, O i j = 1 := by
    have rs : O *ᵥ (1 : ι → ℝ) = 1 := by
      calc O *ᵥ (1 : ι → ℝ) = Q.channel⁻¹ *ᵥ (R.channel *ᵥ 1) := by
            rw [hO, Matrix.mulVec_mulVec]
        _ = Q.channel⁻¹ *ᵥ (Q.channel *ᵥ 1) := by rw [R.channel_mul_one, Q.channel_mul_one]
        _ = 1 := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using congrFun rs i
  have hO1 : O = 1 := by
    by_cases hxy : x = y
    · subst hxy
      ext i j
      by_cases hj : j = x
      · by_cases hi : i = x
        · have h := rowsum x
          rw [Finset.sum_eq_single x] at h
          · rw [hi, hj, h, Matrix.one_apply_eq]
          · intro l _ hl
            rw [col l hl hl x, Matrix.one_apply_ne (Ne.symm hl)]
          · simp
        · exact row i hi hi j
      · exact col j hj hj i
    · have yx : y ≠ x := Ne.symm hxy
      have off (i j : ι) (h : (i ≠ x ∧ i ≠ y) ∨ (j ≠ x ∧ j ≠ y)) :
          O i j = (1 : Matrix ι ι ℝ) i j := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact row i h1 h2 j
        · exact col j h1 h2 i
      have sumx (f : ι → ℝ) (hf : ∀ l, l ≠ x → l ≠ y → f l = 0) : ∑ l, f l = f x + f y :=
        Finset.sum_eq_add x y hxy (fun l _ hl ↦ hf l hl.1 hl.2) (by simp) (by simp)
      have dot (i j : ι) : ∑ l, O i l * O j l = (1 : Matrix ι ι ℝ) i j := by
        have h := congrFun (congrFun ho i) j
        rw [Matrix.mul_apply] at h
        simpa only [Matrix.transpose_apply] using h
      have rx : O x x + O x y = 1 := by
        have h := rowsum x
        rwa [sumx (fun l ↦ O x l) (fun l hl1 hl2 ↦ by
          rw [off x l (Or.inr ⟨hl1, hl2⟩), Matrix.one_apply_ne (Ne.symm hl1)])] at h
      have ry : O y x + O y y = 1 := by
        have h := rowsum y
        rwa [sumx (fun l ↦ O y l) (fun l hl1 hl2 ↦ by
          rw [off y l (Or.inr ⟨hl1, hl2⟩), Matrix.one_apply_ne (Ne.symm hl2)])] at h
      have nx : O x x * O x x + O x y * O x y = 1 := by
        have h := dot x x
        rwa [sumx (fun l ↦ O x l * O x l) (fun l hl1 hl2 ↦ by
          rw [off x l (Or.inr ⟨hl1, hl2⟩), Matrix.one_apply_ne (Ne.symm hl1), mul_zero]),
          Matrix.one_apply_eq] at h
      have oxy : O x x * O y x + O x y * O y y = 0 := by
        have h := dot x y
        rwa [sumx (fun l ↦ O x l * O y l) (fun l hl1 hl2 ↦ by
          rw [off x l (Or.inr ⟨hl1, hl2⟩), Matrix.one_apply_ne (Ne.symm hl1), zero_mul]),
          Matrix.one_apply_ne hxy] at h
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
        have d1 : O y y = 1 := by linarith
        ext i j
        by_cases hix : i = x
        · by_cases hjx : j = x
          · rw [hix, hjx, a1, Matrix.one_apply_eq]
          · by_cases hjy : j = y
            · rw [hix, hjy, b0, Matrix.one_apply_ne hxy]
            · exact off i j (Or.inr ⟨hjx, hjy⟩)
        · by_cases hiy : i = y
          · by_cases hjx : j = x
            · rw [hiy, hjx, g0, Matrix.one_apply_ne yx]
            · by_cases hjy : j = y
              · rw [hiy, hjy, d1, Matrix.one_apply_eq]
              · exact off i j (Or.inr ⟨hjx, hjy⟩)
          · exact off i j (Or.inl ⟨hix, hiy⟩)
      · exfalso
        have b1 : O x y = 1 := by linarith
        have d0 : O y y = 0 := by
          rw [a0, b1] at oxy
          linarith
        have g1 : O y x = 1 := by linarith
        have cx (i : ι) : R.channel i x = Q.channel i y := by
          rw [← hBO, Matrix.mul_apply, sumx (fun l ↦ Q.channel i l * O l x) (fun l hl1 hl2 ↦ by
            rw [off l x (Or.inl ⟨hl1, hl2⟩), Matrix.one_apply_ne hl1, mul_zero]), a0, g1]
          ring
        have h1 := R.channel_lt_diag yx
        have h2 := Q.channel_lt_diag hxy
        rw [cx y, cx x] at h1
        exact lt_asymm h1 h2
  rw [← hBO, hO1, Matrix.mul_one]

/-- With at most two untouched players, two runs with a repeat identify the routing. -/
theorem weight_eq_of_two {I : Finset ι} {Q R : Routing ι p} {t r : ℕ} (h : SingleAgree I Q R t r)
    (hI : #Iᶜ ≤ 2) (ht : 2 ≤ t) (hr : 2 ≤ r) : Q.weight = R.weight := by
  rcases isEmpty_or_nonempty ι with he | ⟨⟨z⟩⟩
  · ext i
    exact (he.false i).elim
  apply Q.weight_eq_of_channel_eq
  obtain ⟨x, y, hxy⟩ : ∃ x y, ∀ k, k ≠ x → k ≠ y → k ∈ I := by
    have cases : #Iᶜ = 0 ∨ #Iᶜ = 1 ∨ #Iᶜ = 2 := by omega
    rcases cases with h0 | h1 | h2
    · refine ⟨z, z, fun k _ _ ↦ ?_⟩
      by_contra hk
      have mem : k ∈ Iᶜ := Finset.mem_compl.mpr hk
      rw [Finset.card_eq_zero.mp h0] at mem
      exact Finset.notMem_empty k mem
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      refine ⟨a, a, fun k hk _ ↦ ?_⟩
      by_contra hkI
      have mem : k ∈ Iᶜ := Finset.mem_compl.mpr hkI
      rw [ha, Finset.mem_singleton] at mem
      exact hk mem
    · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h2
      refine ⟨a, b, fun k hka hkb ↦ ?_⟩
      by_contra hkI
      have mem : k ∈ Iᶜ := Finset.mem_compl.mpr hkI
      rw [hab, Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with h | h
      · exact hka h
      · exact hkb h
  have passive : PolicyIdentification.Agree Q.channel R.channel t r := h.1
  exact channel_eq_of_gram_of_hit Q R x y (passive.gram_eq ht hr)
    (fun k hx hy j ↦ h.hit_eq (by omega) (by omega) (hxy k hx hy) j)

end PolicyIdentification.Active
