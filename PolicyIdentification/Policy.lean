module

public import PolicyIdentification.Replacement

/-!
# Causal and evidential values of a persistent command
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Simultaneous reversal of the fair signs centers every signed mean. -/
theorem mean_centered (B : Matrix ι ι ℝ) (i : ι) : 𝔼 s, mean B s i = 0 := by
  let neg (s : ι → Bool) := fun k ↦ !(s k)
  have hi : Function.Involutive neg := fun s ↦ by ext k; simp [neg]
  have hs (b : Bool) : sign (!b) = - sign b := by cases b <;> norm_num [sign]
  have h (s) : - mean B s i = mean B (neg s) i := by simp [mean, neg, hs]
  have he := Fintype.expect_bijective neg hi.bijective (fun s ↦ -mean B s i)
    (fun s ↦ mean B s i) h
  rw [expect_neg_distrib] at he
  linarith

/-- Every fresh baseline proposal has equal probabilities for the two commands. -/
theorem proposal_fair (B : Matrix ι ι ℝ) (i : ι) (b : Bool) :
    𝔼 s, bitMass (mean B s i) b = 1/2 := by
  simp only [bitMass, ← expect_div, expect_add_distrib, Fintype.expect_const,
    ← mul_expect, mean_centered, mul_zero, add_zero]

namespace Routing
variable (Q : Routing ι p)

/-- Conditional probability of a positive return after replacing i by command b. -/
noncomputable def postSuccess (i j : ι) (s : ι → Bool) (b : Bool) :=
  bitMass (((Q.replace i).channel *ᵥ Function.update (sign ∘ s) i (sign b)) j) true

/-- Causal value forces the command and averages over the original installation. -/
noncomputable def causalValue (i j : ι) (b : Bool) (cost : ℝ) :=
  (𝔼 s, Q.postSuccess i j s b) - if b then cost else 0

/-- Evidential value conditions on the fresh baseline proposal at i in the same
installation, then installs the proposed command. -/
noncomputable def evidentialValue (i j : ι) (b : Bool) (cost : ℝ) :=
  (𝔼 s, bitMass (mean Q.channel s i) b * Q.postSuccess i j s b) /
    (𝔼 s, bitMass (mean Q.channel s i) b) - if b then cost else 0

private theorem post_formula (i j : ι) (s : ι → Bool) (b : Bool) :
    Q.postSuccess i j s b = (1 + mean Q.channel s j +
      Q.hit j i * (sign b - mean Q.channel s i))/2 := by
  rw [postSuccess, Q.replace_command]
  change (1 + 1 * (mean Q.channel s j + _))/2 = _
  rw [one_mul, add_assoc]
  rfl

/-- Forcing the positive command has gain equal to the hitting probability minus cost. -/
theorem causal_gain (i j : ι) (cost : ℝ) :
    Q.causalValue i j true cost - Q.causalValue i j false cost = Q.hit j i - cost := by
  have delta (s) : Q.postSuccess i j s true - Q.postSuccess i j s false = Q.hit j i := by
    simp only [post_formula, sign]
    ring
  simp only [causalValue, ↓reduceIte, Bool.false_eq_true, sub_zero]
  rw [sub_right_comm, ← expect_sub_distrib]
  simp [delta]

/-- Conditioning on the observed proposal adds the covariance contribution to the gain. -/
theorem evidential_gain (i j : ι) (cost : ℝ) :
    Q.evidentialValue i j true cost - Q.evidentialValue i j false cost =
      Q.hit j i + probeGram Q.channel i j - Q.hit j i * probeGram Q.channel i i - cost := by
  have delta (s) : bitMass (mean Q.channel s i) true * Q.postSuccess i j s true -
      bitMass (mean Q.channel s i) false * Q.postSuccess i j s false =
      (Q.hit j i + mean Q.channel s i + mean Q.channel s i * mean Q.channel s j -
        Q.hit j i * (mean Q.channel s i * mean Q.channel s i)) / 2 := by
    simp only [post_formula, sign, bitMass]
    ring
  simp only [evidentialValue, proposal_fair, ↓reduceIte, Bool.false_eq_true, sub_zero]
  rw [sub_right_comm, ← sub_div, ← expect_sub_distrib]
  simp only [delta, ← expect_div, expect_sub_distrib, expect_add_distrib, Fintype.expect_const,
    mean_centered, add_zero, ← mul_expect, mean_pair]
  ring

/-- Paths reaching an endpoint via i contribute a submass of its full stopping mass. -/
theorem hit_mul_channel_le (j i k : ι) : Q.hit j i * Q.channel i k ≤ Q.channel j k := by
  have h := Q.replace_command i j (Pi.single k 1) 0
  rw [mulVec_single_one] at h
  have nonneg : 0 ≤ ((Q.replace i).channel *ᵥ Function.update (Pi.single k 1) i 0) j := by
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg ((Q.replace i).channel_nonneg ..)
    by_cases hx : x = i
    · simp [hx]
    · rw [Function.update_of_ne hx, Pi.single_apply]
      split <;> norm_num
  rw [h] at nonneg
  change 0 ≤ Q.channel j k + Q.hit j i * (0 - Q.channel i k) at nonneg
  linarith

/-- Conditioning adds a nonnegative premium to the gain from installing positive. -/
theorem causal_gain_le_evidential_gain (i j : ι) (c : ℝ) :
    Q.causalValue i j true c - Q.causalValue i j false c ≤
      Q.evidentialValue i j true c - Q.evidentialValue i j false c := by
  rw [causal_gain, evidential_gain]
  have h := Finset.sum_le_sum (s := univ) (fun k _ ↦
    mul_le_mul_of_nonneg_left (Q.hit_mul_channel_le j i k) (Q.channel_nonneg i k))
  simp only [probeGram, Matrix.mul_apply, transpose_apply, Finset.mul_sum]
  simp only [mul_left_comm (Q.channel i _) (Q.hit j i)] at h
  linarith

/-- Every forced and conditional policy value is determined at the identifying budgets. -/
theorem policy_values_eq {R : Routing ι p} {t r : ℕ} (ht : 4 ≤ t) (hr : 3 ≤ r)
    (h : Agree Q.channel R.channel t r) :
    Q.causalValue = R.causalValue ∧ Q.evidentialValue = R.evidentialValue := by
  have hw := weight_eq_of_agree Q R ht hr h
  have he : Q = R := Routing.ext hw
  rw [he]
  exact ⟨rfl, rfl⟩

/-- Knowledge of all strict causal choices at rational costs identifies every weight. -/
theorem weight_eq_of_causal_choices {R : Routing ι p}
    (h : ∀ (i j : ι) (c : ℚ), Q.causalValue i j false c < Q.causalValue i j true c ↔
      R.causalValue i j false c < R.causalValue i j true c) : Q.weight = R.weight := by
  apply Q.weight_eq_of_hit_eq
  ext j i
  have costs (c : ℚ) : (c : ℝ) < Q.hit j i ↔ (c : ℝ) < R.hit j i := by
    have hq := Q.causal_gain i j c
    have hr := R.causal_gain i j c
    have pair := h i j c
    rw [← sub_pos (b := Q.causalValue ..), ← sub_pos (b := R.causalValue ..), hq, hr,
      sub_pos, sub_pos] at pair
    exact pair
  rcases lt_trichotomy (Q.hit j i) (R.hit j i) with hl | he | hg
  · obtain ⟨c, h₁, h₂⟩ := exists_rat_btwn hl
    exact (not_lt_of_ge h₁.le ((costs c).mpr h₂)).elim
  · exact he
  · obtain ⟨c, h₁, h₂⟩ := exists_rat_btwn hg
    exact (not_lt_of_ge h₁.le ((costs c).mp h₂)).elim

end Routing

end PolicyIdentification
