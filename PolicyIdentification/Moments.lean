module

public import PolicyIdentification.Probe
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Second moments and the fourth cumulant

The tensor convention is positive: the raw fourth cumulant is minus twice the
sum of columnwise products of four entries of the stopping channel.
-/

@[expose] public section
open PolicyIdentification (sign)
namespace PolicyIdentification

open Finset Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def flip (h : ι) (s : ι → Bool) : ι → Bool := Function.update s h (!(s h))

private abbrev pair (i j : ι) : ℝ := if i = j then 1 else 0

/-- Positive fourth-order tensor, equal to minus one half of the raw fourth cumulant. -/
noncomputable def fourth (B : Matrix ι ι ℝ) (i j k l : ι) : ℝ :=
  ∑ h, B i h * B j h * B k h * B l h

private theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

private theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]

private theorem flip_zero (h : ι) (f : (ι → Bool) → ℝ)
    (hf : ∀ s, f (flip h s) = - f s) : 𝔼 s, f s = 0 := by
  have hi : Function.Involutive (flip h) := by
    intro s
    ext j
    by_cases hj : j = h <;> simp [flip, hj]
  have he := Fintype.expect_bijective (flip h) hi.bijective (fun s ↦ - f s) f
    (fun s ↦ (hf s).symm)
  rw [Finset.expect_neg_distrib] at he
  linarith

private theorem sign_pair (i j : ι) :
    (𝔼 s : ι → Bool, sign (s i) * sign (s j)) = pair i j := by
  by_cases h : i = j
  · subst j
    simp [sign_sq, pair]
  · rw [show pair i j = 0 by simp [pair, h]]
    apply flip_zero i
    intro s
    simp [flip, Function.update_of_ne (Ne.symm h), sign_not]

private theorem sign_four (i j k l : ι) :
    (𝔼 s : ι → Bool, sign (s i) * sign (s j) * sign (s k) * sign (s l)) =
      pair i j * pair k l + pair i k * pair j l + pair i l * pair j k -
        2 * pair i j * pair i k * pair i l := by
  by_cases hij : i = j
  · subst j
    simp only [sign_sq, one_mul, sign_pair, pair]
    split_ifs <;> simp_all
    norm_num
  by_cases hik : i = k
  · subst k
    have reorder (s : ι → Bool) : sign (s i) * sign (s j) * sign (s i) = sign (s j) := by
      rw [mul_right_comm, sign_sq, one_mul]
    simp_rw [reorder, sign_pair]
    simp [pair, hij, eq_comm]
  by_cases hil : i = l
  · subst l
    have reorder (s : ι → Bool) :
        sign (s i) * sign (s j) * sign (s k) * sign (s i) = sign (s j) * sign (s k) := by
      calc
        _ = (sign (s i) * sign (s i)) * (sign (s j) * sign (s k)) := by ring
        _ = _ := by rw [sign_sq, one_mul]
    simp [reorder, sign_pair, pair, hij, hik]
  rw [show (𝔼 s : ι → Bool, sign (s i) * sign (s j) * sign (s k) * sign (s l)) = 0 by
    apply flip_zero i
    intro s
    simp [flip, Function.update_of_ne (Ne.symm hij), Function.update_of_ne (Ne.symm hik),
      Function.update_of_ne (Ne.symm hil), sign_not]]
  simp [pair, hij, hik, hil]

/-- Second moment matrix of signed means. -/
noncomputable def probeGram (B : Matrix ι ι ℝ) := B * B.transpose

private theorem split_pair (a b x y : ℝ) : a * x * (b * y) = a * b * (x * y) := by ring

private theorem split_four (a b c d w x y z : ℝ) :
    a*w * (b*x) * (c*y) * (d*z) = (a*b*c*d) * (w*x*y*z) := by ring

/-- Fair independent signs give the Gram matrix as the second moment. -/
theorem mean_pair (B : Matrix ι ι ℝ) (i j : ι) :
    (𝔼 s, mean B s i * mean B s j) = probeGram B i j := by
  simp only [mean, Finset.sum_mul, Finset.mul_sum, Finset.expect_sum_comm]
  simp_rw [split_pair (B i _) (B j _), ← Finset.mul_expect, sign_pair]
  simp [pair, mul_ite, probeGram, Matrix.mul_apply]

/-- The three covariance pairings exceed the fourth moment by twice the positive tensor. -/
theorem mean_four (B : Matrix ι ι ℝ) (i j k l : ι) :
    (𝔼 s, mean B s i * mean B s j * mean B s k * mean B s l) =
      probeGram B i j * probeGram B k l + probeGram B i k * probeGram B j l + probeGram B i l * probeGram B j k -
        2 * fourth B i j k l := by
  simp only [mean, Finset.sum_mul, Finset.mul_sum, Finset.expect_sum_comm]
  simp_rw [split_four (B i _) (B j _) (B k _) (B l _), ← Finset.mul_expect, sign_four]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [pair, mul_ite, probeGram, fourth, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun a b ↦ B i a * B j b * B k b * B l a)]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-- Two total probes with two allowed at one label identify every covariance entry. -/
theorem Agree.gram_eq {B C : Matrix ι ι ℝ} {t r : ℕ} (h : Agree B C t r)
    (ht : 2 ≤ t) (hr : 2 ≤ r) : probeGram B = probeGram C := by
  ext i j
  have cap (x : ι) : #{u : Fin 2 | ![i, j] u = x} ≤ 2 := by
    simpa using (Finset.card_filter_le univ (fun u : Fin 2 ↦ ![i, j] u = x))
  have hm := h.moment_eq ![i,j] ⟨ht, fun x ↦ (cap x).trans hr⟩
  simpa [moment, Fin.prod_univ_succ, mean_pair] using hm

omit [Fintype ι] in
private theorem allowed_four {i j k l : ι} (hn : ¬(i = j ∧ i = k ∧ i = l))
    {t r : ℕ} (ht : 4 ≤ t) (hr : 3 ≤ r) : Allowed ![i,j,k,l] t r := by
  refine ⟨ht, fun x ↦ ?_⟩
  have hlt : #{u : Fin 4 | ![i,j,k,l] u = x} < #(univ : Finset (Fin 4)) := by
    apply lt_of_le_of_ne (Finset.card_filter_le ..)
    intro he
    have all := Finset.card_filter_eq_iff.mp he
    have atIndex (u : Fin 4) := all u (mem_univ _)
    exact hn ⟨(atIndex 0).trans (atIndex 1).symm, (atIndex 0).trans (atIndex 2).symm,
      (atIndex 0).trans (atIndex 3).symm⟩
  simp only [card_univ, Fintype.card_fin] at hlt
  exact (Nat.le_of_lt_succ hlt).trans hr

/-- All fourth entries except the pure diagonal use at most three probes per coordinate. -/
theorem Agree.fourth_off {B C : Matrix ι ι ℝ} {t r : ℕ} (h : Agree B C t r)
    (ht : 4 ≤ t) (hr : 3 ≤ r) {i j k l : ι} (hn : ¬(i = j ∧ i = k ∧ i = l)) :
    fourth B i j k l = fourth C i j k l := by
  have hg := h.gram_eq (by omega) (by omega)
  have hm := h.moment_eq ![i,j,k,l] (allowed_four hn ht hr)
  simp [moment, Fin.prod_univ_succ, ← mul_assoc, mean_four, hg] at hm
  linarith

end PolicyIdentification
