module

public import PolicyIdentification.Triangle
public import PolicyIdentification.Identification

/-!
# Why three total probes or two probes per label can fail
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification

open Matrix Finset
open scoped BigOperators

namespace Triangle

/-- Conditional monomial on the three active coordinates. -/
private noncomputable def term (a : ℝ) (b : Bool) (e : Fin 3 → ℕ) (s : Fin 3 → Bool) :=
  ∏ i, reward a b (sign ∘ s) i ^ e i

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
variable (u : Fin 3 ⊕ κ ≃ ι) {a p : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) (hp : p < 1)
local notation "Q[" b "]" => route u ha hap hp b

private theorem factor (b : Bool) (e : ι → ℕ) : powerMoment Q[b].channel e =
    (𝔼 s, term a b (fun i ↦ e (u (.inl i))) s) *
    (𝔼 s : κ → Bool, ∏ z, sign (s z) ^ e (u (.inr z))) := by
  let E := (u.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have eqn (s : ι → Bool) : (∏ i, mean Q[b].channel s i ^ e i) =
      term a b (fun i ↦ e (u (.inl i))) (E s).1 *
      ∏ z, sign ((E s).2 z) ^ e (u (.inr z)) := by
    rw [← u.prod_comp, Fintype.prod_sum_type]
    change (∏ x, (Q[b].channel *ᵥ (sign ∘ s)) (u (.inl x)) ^ _) *
      (∏ z, (Q[b].channel *ᵥ (sign ∘ s)) (u (.inr z)) ^ _) = _
    simp only [active_reward, isolated_reward]
    rfl
  unfold powerMoment
  rw [Fintype.expect_equiv E _ (fun v ↦ term a b (fun i ↦ e (u (.inl i))) v.1 *
    ∏ z, sign (v.2 z) ^ e (u (.inr z))) eqn, ← Finset.univ_product_univ,
    Finset.expect_product]
  simp only [← Finset.mul_expect, ← Finset.expect_mul]

private theorem odd_vanishes (a : ℝ) (b : Bool) (e : Fin 3 → ℕ) (ho : Odd (∑ i, e i)) :
    𝔼 s, term a b e s = 0 := by
  let flip (s : Fin 3 → Bool) := fun i ↦ !(s i)
  have hi : Function.Involutive flip := fun s ↦ by ext i; simp [flip]
  have neg (s : Fin 3 → Bool) : term a b e (flip s) = - term a b e s := by
    have hn (x : Bool) : sign (!x) = -sign x := by cases x <;> norm_num [sign]
    have hr (i : Fin 3) : reward a b (sign ∘ flip s) i = - reward a b (sign ∘ s) i := by
      simp only [reward, Function.comp_apply, flip, hn]
      ring
    simp only [term, hr, neg_eq_neg_one_mul (reward ..), mul_pow, prod_mul_distrib,
      prod_pow_eq_pow_sum, ho.neg_one_pow]
    rw [neg_one_mul]
  have hh := Fintype.expect_bijective flip hi.bijective _ _ (fun s ↦ (neg s).symm)
  rw [Finset.expect_neg_distrib] at hh
  linarith

/-- A reflection reverses the directed cycle and fixes its monomial if the
two interchanged exponents agree. -/
private theorem reflection (a : ℝ) (e : Fin 3 → ℕ) {x y : Fin 3} (hne : x ≠ y)
    (he : e x = e y) : (𝔼 s, term a false e s) = 𝔼 s, term a true e s := by
  let w := Equiv.swap x y
  have flipEdge : ∀ i j : Fin 3, i ≠ j → ∀ z,
      Equiv.swap i j (next true z) = next false (Equiv.swap i j z) := by decide
  have he' (i : Fin 3) : e (w i) = e i := by
    by_cases h : i = x
    · simp [w, h, he]
    by_cases h' : i = y
    · simp [w, h', he]
    rw [show w i = i from Equiv.swap_apply_of_ne_of_ne h h']
  have hw (i) : w (next true i) = next false (w i) := flipEdge x y hne i
  let swapSigns (s : Fin 3 → Bool) := s ∘ w
  have hi : Function.Involutive swapSigns := by intro s; ext i; simp [swapSigns, w]
  apply Fintype.expect_bijective swapSigns hi.bijective
  intro s
  unfold term
  rw [← Equiv.prod_comp w (fun i ↦ reward a false (sign ∘ s) i ^ e i)]
  simp only [he', reward, swapSigns, Function.comp_apply, hw]

/-- At either insufficient budget, an even triangle degree forces a repeated exponent. -/
theorem agree {t r : ℕ} (low : t ≤ 3 ∨ r ≤ 2) : Agree Q[false].channel Q[true].channel t r := by
  apply agree_of_powerMoments
  intro e ht hr
  rw [factor, factor]
  congr 1
  let f (x : Fin 3) := e (u (.inl x))
  change (𝔼 s, term a false f s) = 𝔼 s, term a true f s
  by_cases ho : Odd (∑ i, f i)
  · rw [odd_vanishes _ _ _ ho, odd_vanishes _ _ _ ho]
  have hsum : (∑ i, f i) ≤ t := by
    rw [← u.sum_comp, Fintype.sum_sum_type] at ht
    exact (Nat.le_add_right ..).trans ht
  have bounds (i : Fin 3) : f i ≤ r := hr _
  have repeated : f 0 = f 1 ∨ f 0 = f 2 ∨ f 1 = f 2 := by
    simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, Nat.odd_iff] at ho hsum
    have := bounds 0
    have := bounds 1
    have := bounds 2
    omega
  rcases repeated with h | h | h
  · exact reflection a f (by decide : (0 : Fin 3) ≠ 1) h
  · exact reflection a f (by decide : (0 : Fin 3) ≠ 2) h
  · exact reflection a f (by decide : (1 : Fin 3) ≠ 2) h

end Triangle

/-- Two distinct routings have identical admissible laws below either cutoff. The
copying rate can be any positive real at most p, including a rational one. -/
theorem triangle_counterexample {n t r : ℕ} (hn : 3 ≤ n) {p a : ℝ}
    (ha : 0 < a) (hap : a ≤ p) (hp : p < 1) (low : t ≤ 3 ∨ r ≤ 2) :
    ∃ Q R : Routing (Fin n) p, Q.weight ≠ R.weight ∧ Agree Q.channel R.channel t r := by
  let u : Fin 3 ⊕ Fin (n-3) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  exact ⟨_, _, Triangle.different u ha.le hap hp ha, Triangle.agree u ha.le hap hp low⟩

/-- The exact single-episode laws identify the labelled routing, and hence all CDT and
EDT policy values, precisely at total budget four and per-label budget three or above. -/
theorem identification_iff {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp₀ : 0 < p) (hp : p < 1)
    (t r : ℕ) :
    (∀ Q R : Routing (Fin n) p, Agree Q.channel R.channel t r → Q.weight = R.weight) ↔
      4 ≤ t ∧ 3 ≤ r := by
  constructor
  · intro identify
    by_contra h
    obtain ⟨Q, R, hne, hdata⟩ := triangle_counterexample (t := t) (r := r) hn hp₀ le_rfl hp
      (by omega)
    exact hne (identify Q R hdata)
  · rintro ⟨ht, hr⟩ Q R h
    exact weight_eq_of_agree Q R ht hr h

/-- Rational edge weights suffice for the same sharp cutoff at every real budget p. -/
theorem identification_iff_rational {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp₀ : 0 < p) (hp : p < 1)
    (t r : ℕ) :
    (∀ Q R : Routing (Fin n) p, (∀ i j, ∃ w : ℚ, Q.weight i j = w) →
      (∀ i j, ∃ w : ℚ, R.weight i j = w) → Agree Q.channel R.channel t r → Q.weight = R.weight) ↔
      4 ≤ t ∧ 3 ≤ r := by
  constructor
  · intro identify
    by_contra h
    obtain ⟨q, hq, hqp⟩ := exists_rat_btwn hp₀
    let u : Fin 3 ⊕ Fin (n-3) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
    let Q := Triangle.route u hq.le hqp.le hp
    have rational (b : Bool) (i j : Fin n) : ∃ w : ℚ, (Q b).weight i j = w := by
      simp only [Q, Triangle.route]
      cases u.symm i with
      | inl x =>
        refine ⟨if j = u (.inl (Triangle.next b x)) then q else 0, ?_⟩
        by_cases hj : j = u (.inl (Triangle.next b x)) <;> simp [hj]
      | inr _ => exact ⟨0, by simp⟩
    exact Triangle.different u hq.le hqp.le hp hq (identify _ _ (rational false) (rational true)
      (Triangle.agree u hq.le hqp.le hp (by omega)))
  · rintro ⟨ht, hr⟩ Q R _ _ h
    exact weight_eq_of_agree Q R ht hr h

end PolicyIdentification
