module

public import PolicyIdentification.Active.Rigidity

/-!
# One untouched player: the one-third threshold

With every player but `z` substitutable, single substituted runs give the first-entry columns
into the other players. The remaining unknowns are their diagonal stopping masses. The cross
covariances with `z` are quadratic in those masses, so the difference of two solutions is
annihilated by the Jacobian at their midpoint. When no row calls with probability above one
third, that Jacobian is a positive diagonal scaling of the first-entry block plus a nonnegative
rank-one term, hence nonsingular.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Active

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Stopping masses are probabilities. -/
theorem channel_le_one (P : Routing ι p) (i j : ι) : P.channel i j ≤ 1 :=
  calc P.channel i j ≤ ∑ k, P.channel i k :=
        Finset.single_le_sum (fun k _ ↦ P.channel_nonneg i k) (mem_univ j)
    _ = 1 := P.row_sum_channel i

theorem hit_nonneg (P : Routing ι p) (j k : ι) : 0 ≤ P.hit j k := (P.replace k).channel_nonneg j k

/-- Entering another player requires a first call out of the root. -/
theorem hit_le (P : Routing ι p) {j k : ι} (h : j ≠ k) : P.hit j k ≤ p := by
  have e := (P.replace k).channel_entry j k
  rw [ite_eq_right h, zero_add] at e
  change (P.replace k).channel j k ≤ p
  rw [e]
  calc ∑ l, (P.replace k).weight j l * (P.replace k).channel l k
      ≤ ∑ l, (P.replace k).weight j l * 1 := Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_left (channel_le_one _ l k) ((P.replace k).nonneg j l)
    _ = ∑ l, (P.replace k).weight j l := by simp
    _ ≤ p := (P.replace k).budget j

/-- A root stops at itself at least as often as it stops immediately. -/
theorem diag_ge (P : Routing ι p) (z : ι) : 1 - p ≤ P.channel z z := by
  have e := P.channel_entry z z
  rw [ite_eq_left rfl] at e
  have s : 0 ≤ ∑ j, P.weight z j * P.channel j z :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.nonneg z j) (P.channel_nonneg j z)
  have b := P.budget z
  unfold Routing.stop at e
  linarith

/-- Last-call decomposition: a root other than `z` that stops at `z` made its last call into `z`
from some other player. -/
theorem col_comb (P : Routing ι p) (z : ι) {i : ι} (hi : i ≠ z) :
    P.channel i z = ∑ k ∈ univ.erase z, P.channel i k * (P.stop z * P.weight k z / P.stop k) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp P.channel_unit
  have h : (P.channel * P.channel⁻¹) i z = 0 := by
    rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply_ne hi]
  rw [Matrix.mul_apply] at h
  have inv (k : ι) : P.channel⁻¹ k z = ((1 : Matrix ι ι ℝ) k z - P.weight k z) / P.stop k := by
    rw [eq_div_iff (P.stop_pos k).ne', mul_comm]
    exact P.inverse_entry k z
  rw [← Finset.add_sum_erase univ _ (mem_univ z)] at h
  simp only [inv] at h
  rw [Matrix.one_apply_eq, P.loopless, sub_zero] at h
  have rest : ∑ k ∈ univ.erase z, P.channel i k * (((1 : Matrix ι ι ℝ) k z - P.weight k z) / P.stop k) =
      -∑ k ∈ univ.erase z, P.channel i k * (P.weight k z / P.stop k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Matrix.one_apply_ne (Finset.ne_of_mem_erase hk)]
    ring
  rw [rest] at h
  have sz := (P.stop_pos z).ne'
  have key : P.channel i z =
      P.stop z * ∑ k ∈ univ.erase z, P.channel i k * (P.weight k z / P.stop k) := by
    have h2 : P.channel i z * (1 / P.stop z) =
        ∑ k ∈ univ.erase z, P.channel i k * (P.weight k z / P.stop k) := by linarith
    rw [← h2]
    field_simp
  rw [key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- A vector vanishing at `z` whose channel image vanishes off `z` is zero: the principal
block of a stopping channel that omits one player is nonsingular. -/
theorem eq_zero_of_mulVec_off (P : Routing ι p) (z : ι) (w : ι → ℝ) (hz : w z = 0)
    (h : ∀ i, i ≠ z → (P.channel *ᵥ w) i = 0) : w = 0 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp P.channel_unit
  obtain ⟨τ, hv⟩ : ∃ τ : ℝ, P.channel *ᵥ w = Pi.single z τ := by
    refine ⟨(P.channel *ᵥ w) z, ?_⟩
    ext i
    by_cases hi : i = z
    · rw [hi, Pi.single_eq_same]
    · rw [h i hi, Pi.single_eq_of_ne hi]
  have hw : w = P.channel⁻¹ *ᵥ Pi.single z τ := by
    rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hzz : w z = P.channel⁻¹ z z * τ := by
    rw [hw]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have inv := P.inverse_entry z z
  rw [Matrix.one_apply_eq, P.loopless, sub_zero] at inv
  have hne : P.channel⁻¹ z z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at inv
    exact zero_ne_one inv
  have τ0 : τ = 0 := by
    rw [hz] at hzz
    exact (mul_eq_zero.mp hzz.symm).resolve_left hne
  rw [hw, τ0]
  simp

/-- Two distinct labels may be probed once each. -/
theorem gram_off_eq {B C : Matrix ι ι ℝ} {t r : ℕ} (h : PolicyIdentification.Agree B C t r)
    (ht : 2 ≤ t) (hr : 1 ≤ r) {i j : ι} (hij : i ≠ j) : probeGram B i j = probeGram C i j := by
  have cap : Allowed ![i, j] t r := by
    refine ⟨ht, fun x ↦ le_trans (Finset.card_le_one.mpr fun a ha b hb ↦ ?_) hr⟩
    rw [Finset.mem_filter] at ha hb
    have e : ![i, j] a = ![i, j] b := ha.2.trans hb.2.symm
    fin_cases a <;> fin_cases b <;> simp_all
  have hm := h.moment_eq ![i, j] cap
  simpa [moment, Fin.prod_univ_succ, mean_pair] using hm

section OneUntouched

variable (Q R : Routing ι p) (z : ι)

local notation "B" => Routing.channel Q
local notation "C" => Routing.channel R
local notation "H" => Routing.hit Q

/-- With call budget at most one third, the first-entry columns into every player other than
`z` and the cross covariances with `z` determine the stopping channel. -/
theorem channel_eq_of_cross_of_hit (hp : p ≤ 1/3)
    (hg : ∀ i, i ≠ z → probeGram B i z = probeGram C i z)
    (hh : ∀ k, k ≠ z → ∀ j, H j k = R.hit j k) : B = C := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ι → ℝ, ∀ k, δ k = B k k - C k k := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ι → ℝ, ∀ j, d j = ∑ k ∈ univ.erase z, H j k * δ k := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, ∀ k, c k = (B z z + C z z) - 2 * H z k * (B k k + C k k) :=
    ⟨_, fun _ ↦ rfl⟩
  have entryB (j k : ι) : B j k = H j k * B k k := channel_entry_hit Q j k
  have entryC (j k : ι) (hk : k ≠ z) : C j k = H j k * C k k := by
    rw [channel_entry_hit R j k, hh k hk j]
  have diff (j k : ι) (hk : k ≠ z) : B j k - C j k = H j k * δ k := by
    rw [entryB j k, entryC j k hk, hδ k]
    ring
  have diffz (j : ι) : C j z = B j z + d j := by
    have hb := Q.row_sum_channel j
    have hc' := R.row_sum_channel j
    rw [← Finset.add_sum_erase univ _ (mem_univ z)] at hb hc'
    have e : ∑ k ∈ univ.erase z, B j k - ∑ k ∈ univ.erase z, C j k = d j := by
      rw [← Finset.sum_sub_distrib, hd j]
      exact Finset.sum_congr rfl fun k hk ↦ diff j k (Finset.ne_of_mem_erase hk)
    linarith
  -- the cross covariance with `z`, split at the untouched column
  have gram (i : ι) (hi : i ≠ z) :
      ∑ k ∈ univ.erase z, H i k * H z k * δ k * (B k k + C k k) =
        d i * B z z + d z * B i z + d i * d z := by
    have h := hg i hi
    simp only [probeGram, Matrix.mul_apply, Matrix.transpose_apply] at h
    rw [← Finset.add_sum_erase univ (fun k ↦ B i k * B z k) (mem_univ z),
      ← Finset.add_sum_erase univ (fun k ↦ C i k * C z k) (mem_univ z)] at h
    have e : ∑ k ∈ univ.erase z, B i k * B z k - ∑ k ∈ univ.erase z, C i k * C z k =
        ∑ k ∈ univ.erase z, H i k * H z k * δ k * (B k k + C k k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.ne_of_mem_erase hk
      rw [entryB i k, entryB z k, entryC i k hk', entryC z k hk', hδ k]
      ring
    rw [diffz i, diffz z] at h
    linear_combination h - e
  -- the untouched column is a nonnegative combination of the others
  obtain ⟨m, hm0, hm⟩ : ∃ m : ι → ℝ, (∀ k, 0 ≤ m k) ∧
      ∀ i, i ≠ z → B i z + C i z = ∑ k ∈ univ.erase z, H i k * m k := by
    refine ⟨fun k ↦ B k k * (Q.stop z * Q.weight k z / Q.stop k) +
      C k k * (R.stop z * R.weight k z / R.stop k), fun k ↦ ?_, fun i hi ↦ ?_⟩
    · exact add_nonneg
        (mul_nonneg (Q.channel_diag_pos k).le (div_nonneg
          (mul_nonneg (Q.stop_pos z).le (Q.nonneg k z)) (Q.stop_pos k).le))
        (mul_nonneg (R.channel_diag_pos k).le (div_nonneg
          (mul_nonneg (R.stop_pos z).le (R.nonneg k z)) (R.stop_pos k).le))
    · rw [col_comb Q z hi, col_comb R z hi, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [entryB i k, entryC i k (Finset.ne_of_mem_erase hk)]
      ring
  -- midpoint Jacobian equation
  have star (i : ι) (hi : i ≠ z) :
      ∑ k ∈ univ.erase z, H i k * (c k * δ k + d z * m k) = 0 := by
    have g := gram i hi
    have s1 : (B z z + C z z) * d i =
        ∑ k ∈ univ.erase z, (B z z + C z z) * (H i k * δ k) := by rw [hd i, Finset.mul_sum]
    have s2 : 2 * ∑ k ∈ univ.erase z, H i k * H z k * δ k * (B k k + C k k) =
        ∑ k ∈ univ.erase z, 2 * (H i k * H z k * δ k * (B k k + C k k)) := by rw [Finset.mul_sum]
    have s3 : d z * (B i z + C i z) = ∑ k ∈ univ.erase z, d z * (H i k * m k) := by
      rw [hm i hi, Finset.mul_sum]
    have e1 : ∑ k ∈ univ.erase z, H i k * (c k * δ k + d z * m k) =
        (B z z + C z z) * d i - 2 * ∑ k ∈ univ.erase z, H i k * H z k * δ k * (B k k + C k k) +
          d z * (B i z + C i z) := by
      rw [s1, s2, s3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hc k]
      ring
    rw [e1, g, diffz z, diffz i]
    ring
  have zero (k : ι) (hk : k ≠ z) : c k * δ k + d z * m k = 0 := by
    let w : ι → ℝ := fun k ↦ if k = z then 0 else (c k * δ k + d z * m k) / B k k
    have hw : w = 0 := by
      apply eq_zero_of_mulVec_off Q z w (by simp [w])
      intro i hi
      have e : (B *ᵥ w) i = ∑ k ∈ univ.erase z, H i k * (c k * δ k + d z * m k) := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase univ _ (mem_univ z)]
        simp only [w, ↓reduceIte, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.ne_of_mem_erase hk
        have hpos := (Q.channel_diag_pos k).ne'
        rw [ite_eq_right hk', entryB i k]
        field_simp
      rw [e, star i hi]
    have hk0 := congrFun hw k
    simp only [w, ite_eq_right hk, Pi.zero_apply] at hk0
    exact (div_eq_zero_iff.mp hk0).resolve_right (Q.channel_diag_pos k).ne'
  have hcase (k : ι) (hk : k ≠ z) : 0 < c k ∨ δ k = 0 := by
    have b1 := channel_le_one Q k k
    have c1 := channel_le_one R k k
    have bz := diag_ge Q z
    have cz := diag_ge R z
    have hz := hit_le Q (Ne.symm hk)
    have bpos := Q.channel_diag_pos k
    have cpos := R.channel_diag_pos k
    by_cases hlt : B k k + C k k < 2
    · left
      rw [hc k]
      have hmul : H z k * (B k k + C k k) ≤ p * (B k k + C k k) :=
        mul_le_mul_of_nonneg_right hz (by linarith)
      rcases le_or_gt p 0 with hp0 | hp0
      · nlinarith [mul_nonneg (neg_nonneg.mpr hp0) (add_pos bpos cpos).le]
      · nlinarith [mul_lt_mul_of_pos_left hlt hp0]
    · right
      rw [hδ k]
      linarith
  have sgn (k : ι) (hk : k ≠ z) : d z * δ k ≤ 0 := by
    rcases hcase k hk with hc0 | hd0
    · have e := zero k hk
      have e2 : d z * δ k * c k = -(d z * d z) * m k := by linear_combination d z * e
      by_contra hneg
      have hpos : 0 < d z * δ k := lt_of_not_ge hneg
      nlinarith [mul_pos hpos hc0, mul_nonneg (mul_self_nonneg (d z)) (hm0 k)]
    · rw [hd0, mul_zero]
  have σ0 : d z = 0 := by
    have e : d z * d z = ∑ k ∈ univ.erase z, H z k * (d z * δ k) := by
      calc d z * d z = d z * ∑ k ∈ univ.erase z, H z k * δ k := by rw [← hd z]
        _ = ∑ k ∈ univ.erase z, H z k * (d z * δ k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    have le : d z * d z ≤ 0 := by
      rw [e]
      exact Finset.sum_nonpos fun k hk ↦ mul_nonpos_iff.mpr
        (Or.inl ⟨hit_nonneg Q z k, sgn k (Finset.ne_of_mem_erase hk)⟩)
    exact mul_self_eq_zero.mp (le_antisymm le (mul_self_nonneg _))
  have δ0 (k : ι) (hk : k ≠ z) : δ k = 0 := by
    rcases hcase k hk with hc0 | hd0
    · have e := zero k hk
      rw [σ0, zero_mul, add_zero] at e
      exact (mul_eq_zero.mp e).resolve_left hc0.ne'
    · exact hd0
  have d0 (j : ι) : d j = 0 := by
    rw [hd j]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [δ0 k (Finset.ne_of_mem_erase hk), mul_zero]
  ext j k
  by_cases hk : k = z
  · rw [hk, diffz j, d0 j, add_zero]
  · have e := diff j k hk
    rw [δ0 k hk, mul_zero] at e
    linarith

end OneUntouched

/-- With at most one untouched player and call budget at most one third, two runs at distinct
labels identify the routing. -/
theorem weight_eq_of_one {I : Finset ι} {Q R : Routing ι p} {t r : ℕ} (h : SingleAgree I Q R t r)
    (hI : #Iᶜ ≤ 1) (hp : p ≤ 1/3) (ht : 2 ≤ t) (hr : 1 ≤ r) : Q.weight = R.weight := by
  rcases isEmpty_or_nonempty ι with he | ⟨⟨z₀⟩⟩
  · ext i
    exact (he.false i).elim
  apply Q.weight_eq_of_channel_eq
  obtain ⟨z, hz⟩ : ∃ z, ∀ k, k ≠ z → k ∈ I := by
    have cases : #Iᶜ = 0 ∨ #Iᶜ = 1 := by omega
    rcases cases with h0 | h1
    · refine ⟨z₀, fun k _ ↦ ?_⟩
      by_contra hk
      have mem : k ∈ Iᶜ := Finset.mem_compl.mpr hk
      rw [Finset.card_eq_zero.mp h0] at mem
      exact Finset.notMem_empty k mem
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      refine ⟨a, fun k hk ↦ ?_⟩
      by_contra hkI
      have mem : k ∈ Iᶜ := Finset.mem_compl.mpr hkI
      rw [ha, Finset.mem_singleton] at mem
      exact hk mem
  have passive : PolicyIdentification.Agree Q.channel R.channel t r := h.1
  exact channel_eq_of_cross_of_hit Q R z hp (fun i hi ↦ gram_off_eq passive ht hr hi)
    (fun k hk j ↦ h.hit_eq (by omega) hr (hz k hk) j)

end PolicyIdentification.Active
