module

public import PolicyIdentification.TwoRun
public import PolicyIdentification.ChannelOpenness

/-!
# Failure of two-root identification above the threshold

We construct a channel with an interior inverse and one zero loading. Opposite
perturbations then preserve every singleton and distinct-pair observation.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Hetero

open Matrix Finset Filter
open scoped Topology BigOperators

variable {p : ℝ}

-- A small positive displacement of a point mass keeps the strict inequality.
-- Now adjust the mixing probability to make the endpoint loading exactly zero.
private theorem mixing (w : Fin 3 → ℝ) {b i : Fin 3} (pos : 0 < w i) (neg : w b < 0)
    (above : w i / (w i - w b) < p) (hp : p < 1) :
    ∃ (v : Fin 3 → ℝ) (q : ℝ), (∀ j, 0 < v j) ∧ ∑ j, v j = 1 ∧ 0 < q ∧ q < p ∧
      (1 - q) * w i + q * ∑ j, v j * w j = 0 := by
  let v (t : ℝ) (j : Fin 3) := (if j = b then 1 - 3 * t else 0) + t
  let f (t : ℝ) := (1 - p) * w i + p * ∑ j, v t j * w j
  have hp0 : 0 < p := (div_pos pos (by linarith : 0 < w i - w b)).trans above
  have f0 : f 0 < 0 := by
    simp [f, v, ite_mul]
    linarith [(div_lt_iff₀ (by linarith : 0 < w i - w b)).mp above]
  have cont : Continuous f := by
    simp only [f, v, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    fun_prop
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), f t < 0 ∧ t < 1 / 3 :=
    (cont.continuousAt.eventually_lt continuousAt_const f0).and
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
  obtain ⟨t, ⟨lt, ht⟩, ht0⟩ := ((small.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi 0)).exists
  change 0 < t at ht0
  let u := ∑ j, v t j * w j
  change (1 - p) * w i + p * u < 0 at lt
  have uneg : u < 0 := neg_of_mul_neg_right
    (by linarith [mul_pos (sub_pos.mpr hp) pos] : p * u < 0) hp0.le
  have diff : 0 < w i - u := by linarith
  refine ⟨v t, w i / (w i - u), ?_, ?_, div_pos pos diff, (div_lt_iff₀ diff).mpr ?_, ?_⟩
  · intro j
    unfold v
    split <;> linarith
  · simp [v, sum_add_distrib]
  · linarith
  · change (1 - w i / (w i - u)) * w i + w i / (w i - u) * u = 0
    field_simp
    ring

-- Tune an interior channel so that an endpoint loading vanishes.
private theorem zero_loading (w : Fin 3 → ℝ) {b i : Fin 3} (pos : 0 < w i) (neg : w b < 0)
    (above : w i / (w i - w b) < p) (hp : p < 1) :
    ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B *ᵥ (1 : Fin 3 → ℝ) = 1 ∧
      (B *ᵥ w) i = 0 ∧ (B *ᵥ w) b < 0 ∧
      ∀ᶠ C in 𝓝 B, C *ᵥ (1 : Fin 3 → ℝ) = 1 → ∃ Q : Routing (Fin 3) p, Q.channel = C := by
  obtain ⟨v, q, hv, total, q0, qp, zero⟩ := mixing w pos neg above hp
  obtain ⟨B, _, rows, act, near⟩ := Routing.exists_interior_mixture hp v hv total q0 qp
  refine ⟨B, rows, by rw [act, zero], ?_, near⟩
  rw [act]
  have q1 := sub_pos.mpr (qp.trans hp)
  linarith [mul_pos q1 pos, mul_neg_of_pos_of_neg q1 neg]

-- Change the middle row in proportion to its loading, and the other rows in
-- proportion to the negative of theirs. Among the two non-middle rows one has
-- loading zero, so the linear terms cancel for every distinct pair.
private theorem perturb (m : Fin 3 → ℝ) {b i : Fin 3} (ne : i ≠ b) (neg : loadingAxis m b < 0)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (rows : B *ᵥ (1 : Fin 3 → ℝ) = 1)
    (zero : (B *ᵥ loadingAxis m) i = 0) (mid : (B *ᵥ loadingAxis m) b < 0)
    (near : ∀ᶠ C in 𝓝 B, C *ᵥ (1 : Fin 3 → ℝ) = 1 → ∃ Q : Routing (Fin 3) p, Q.channel = C) :
    ∃ Q R : Routing (Fin 3) p, Q.weight ≠ R.weight ∧ Q.channel *ᵥ m = R.channel *ᵥ m ∧
      ∀ j k, j ≠ k → covMatrix Q.channel m j k = covMatrix R.channel m j k := by
  let u := B *ᵥ loadingAxis m
  let d (j) := if j = b then u j else -u j
  have cancel (j k) (jk : j ≠ k) : d j * u k + d k * u j = 0 := by
    by_cases jb : j = b
    · have kb : k ≠ b := fun h ↦ jk (jb.trans h.symm)
      simp only [d, ite_eq_left jb, ite_eq_right kb]
      ring
    by_cases kb : k = b
    · simp only [d, ite_eq_right jb, ite_eq_left kb]
      ring
    have cover : ∀ i b j k : Fin 3, i ≠ b → j ≠ k → j ≠ b → k ≠ b → j = i ∨ k = i := by
      decide
    rcases cover i b j k ne jk jb kb with rfl | rfl <;> simp [d, u, zero]
  let V := vecMulVec d (twoRunDirection m)
  let C (t : ℝ) := B + t • V
  have act (t : ℝ) (x : Fin 3 → ℝ) (j) :
      (C t *ᵥ x) j = (B *ᵥ x) j + t * (d j * ∑ h, twoRunDirection m h * x h) := by
    simp only [C, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [V, Matrix.mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc]
  have vone : V *ᵥ (1 : Fin 3 → ℝ) = 0 := by
    simp [V, vecMulVec_mulVec, dotProduct, sum_twoRunDirection m]
  have vnz : V ≠ 0 := by
    have nz : twoRunDirection m b ≠ 0 := by
      intro h
      simp [loadingAxis, h] at neg
    have db : d b ≠ 0 := by simpa [d, u] using mid.ne
    intro eq
    exact mul_ne_zero db nz (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M b b) eq)
  have centers (t) : C t *ᵥ m = B *ᵥ m := by
    funext j
    simp [act, sum_twoRunDirection_mul m]
  obtain ⟨t, Q, R, _, diff, hQ, hR⟩ := Routing.exists_opposite_channels rows near V vnz vone
  change Q.channel = C t at hQ
  change R.channel = C (-t) at hR
  have shift (j h) : C t j h - C (-t) j h = (2 * t * d j) * twoRunDirection m h := by
    simp only [C, V, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    ring
  refine ⟨Q, R, diff, by rw [hQ, hR, centers, centers], ?_⟩
  intro j k jk
  rw [hQ, hR, ← sub_eq_zero, covariance_sub _ _ m _ shift, act, act]
  dsimp only [u] at cancel
  linear_combination 2 * t * cancel j k jk

section Episodes

variable {n : ℕ} (m : Fin n → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)

/-- A single return is a sign with mean given by the corresponding channel row. -/
theorem episode_singleton (Q : Routing (Fin n) p) (l : Fin 1 → Fin n) (x : Fin 1 → Bool) :
    HiddenLaw.episode Q (law m lo hi).mass l x = bitMass ((Q.channel *ᵥ m) (l 0)) (x 0) := by
  simp only [HiddenLaw.episode, Execution.listReturns_eq_prod,
    Execution.root_mass, Fin.prod_univ_one]
  rw [← average_mean Q.channel m lo hi]
  simp only [HiddenLaw.average, bitMass, mul_div_assoc', mul_add, mul_one,
    ← sum_div, sum_add_distrib, (law m lo hi).total, mul_sum]
  exact congrArg (fun y : ℝ ↦ (1 + y) / 2) (sum_congr rfl fun _ _ ↦ mul_left_comm ..)

private theorem pair_mass (Q : Routing (Fin n) p) (l : Fin 2 → Fin n) (x : Fin 2 → Bool) :
    HiddenLaw.episode Q (law m lo hi).mass l x =
      bitMass ((Q.channel *ᵥ m) (l 0)) (x 0) * bitMass ((Q.channel *ᵥ m) (l 1)) (x 1) +
      sign (x 0) * sign (x 1) / 4 * covMatrix Q.channel m (l 0) (l 1) := by
  let w := law m lo hi
  let v := Q.channel *ᵥ m
  let f (j : Fin 2) (s : Fin n → Bool) := mean Q.channel s (l j) - v (l j)
  let a (j : Fin 2) := bitMass (v (l j)) (x j)
  have zero (j) : HiddenLaw.average w (f j) = 0 := by
    have h := average_mean Q.channel m lo hi (l j)
    simp only [HiddenLaw.average, f, w, mul_sub, sum_sub_distrib,
      ← sum_mul, (law m lo hi).total, one_mul, v] at h ⊢
    exact sub_eq_zero.mpr h
  have eq : HiddenLaw.episode Q w.mass l x =
      (∑ s, w.mass s) * (a 0 * a 1) +
      sign (x 0) / 2 * a 1 * HiddenLaw.average w (f 0) +
      sign (x 1) / 2 * a 0 * HiddenLaw.average w (f 1) +
      sign (x 0) * sign (x 1) / 4 * HiddenLaw.average w (fun s ↦ f 0 s * f 1 s) := by
    simp only [HiddenLaw.episode, Execution.listReturns_eq_prod, ENNReal.toReal_mul,
      Execution.root_mass, Fin.prod_univ_two, HiddenLaw.average, sum_mul, mul_sum,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    dsimp only [a, f, bitMass]
    ring
  rw [w.total, one_mul, zero, zero, mul_zero, mul_zero, add_zero, add_zero] at eq
  rw [← moments2 Q.channel m lo hi]
  exact eq

/-- A vector of return means and the off-diagonal covariances determine all data
from at most two distinct roots. -/
theorem two_one_of_moments (Q R : Routing (Fin n) p) (hv : Q.channel *ᵥ m = R.channel *ᵥ m)
    (hg : ∀ i j, i ≠ j → covMatrix Q.channel m i j = covMatrix R.channel m i j)
    {k : ℕ} (l : Fin k → Fin n) (ok : Allowed l 2 1) (x : Fin k → Bool) :
    HiddenLaw.episode Q (law m lo hi).mass l x = HiddenLaw.episode R (law m lo hi).mass l x := by
  have hk := ok.1
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · simp [HiddenLaw.episode, Execution.listReturns_eq_prod]
  · rw [episode_singleton, episode_singleton, hv]
  · have ne : l 0 ≠ l 1 := by
      intro h
      have eq : (0 : Fin 2) = 1 := card_le_one_iff.mp (ok.2 (l 1))
        (mem_filter.mpr ⟨mem_univ _, h⟩) (mem_filter.mpr ⟨mem_univ _, rfl⟩)
      exact zero_ne_one eq
    rw [pair_mass, pair_mass, hv, hg _ _ ne]

/-- The return means and the full covariance determine every episode with at
most two runs, including a repeated root. -/
theorem two_two_of_moments (Q R : Routing (Fin n) p) (hv : Q.channel *ᵥ m = R.channel *ᵥ m)
    (hg : covMatrix Q.channel m = covMatrix R.channel m)
    {k : ℕ} (l : Fin k → Fin n) (hk : k ≤ 2) (x : Fin k → Bool) :
    HiddenLaw.episode Q (law m lo hi).mass l x = HiddenLaw.episode R (law m lo hi).mass l x := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · simp [HiddenLaw.episode, Execution.listReturns_eq_prod]
  · rw [episode_singleton, episode_singleton, hv]
  · rw [pair_mass, pair_mass, hv, hg]

end Episodes

/-- Strictly above the threshold, two different routings have the same data
on all lists of at most two distinct roots. -/
theorem two_one_counterexample (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m)
    (above : pstar m < p) (hp' : p < 1) :
    ∃ Q R : Routing (Fin 3) p, Q.weight ≠ R.weight ∧
      ∀ {k : ℕ} (l : Fin k → Fin 3), Allowed l 2 1 → ∀ x,
        HiddenLaw.episode Q (law m lo hi).mass l x =
          HiddenLaw.episode R (law m lo hi).mass l x := by
  obtain ⟨b, i, ne, neg, ends, eq⟩ := pstar_axis m lo hi inj
  rw [eq] at above
  obtain ⟨B, rows, zero, mid, near⟩ := zero_loading (loadingAxis m) (ends i ne).1 neg above hp'
  obtain ⟨Q, R, diff, hv, hg⟩ := perturb m ne neg B rows zero mid near
  exact ⟨Q, R, diff, fun l ok x ↦ two_one_of_moments m lo hi Q R hv hg l ok x⟩

/-- For three distinct known means, data at budget (2,1) identify the routing
exactly up to and including the critical call budget. -/
theorem two_one_iff (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m)
    (hp' : p < 1) :
    (∀ Q R : Routing (Fin 3) p, (∀ {k : ℕ} (l : Fin k → Fin 3), Allowed l 2 1 → ∀ x,
      HiddenLaw.episode Q (law m lo hi).mass l x = HiddenLaw.episode R (law m lo hi).mass l x) →
      Q.weight = R.weight) ↔ p ≤ pstar m := by
  constructor
  · intro identify
    by_contra! above
    obtain ⟨Q, R, diff, data⟩ := two_one_counterexample m lo hi inj above hp'
    exact diff (identify Q R data)
  · intro le Q R data
    exact weight_eq_of_two_one_of_le_pstar Q R m lo hi inj le data

end PolicyIdentification.Hetero
