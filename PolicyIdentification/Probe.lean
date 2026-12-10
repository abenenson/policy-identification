module

public import PolicyIdentification.Routing
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.BigOperators

/-!
# Fixed-list observations of a linear binary probe model

One uniform sign vector persists across a fixed list of labelled probes. Each invocation
has fresh conditional randomness. The formulas for an arbitrary matrix represent probabilities
when every conditional signed mean lies in [-1,1], as it does for every routing channel.
-/

@[expose] public section
namespace PolicyIdentification

open scoped BigOperators
open Finset

variable {ι : Type*} [Fintype ι]

/-- Encode the two outcomes as signs. -/
protected def sign : Bool → ℝ
  | false => -1
  | true => 1

open PolicyIdentification (Routing sign)

/-- Signed mean conditional on the installed sign vector. -/
noncomputable def mean (B : Matrix ι ι ℝ) (s : ι → Bool) (i : ι) : ℝ :=
  ∑ h, B i h * sign (s h)

/-- Probability of a requested bit when the signed mean is y. -/
noncomputable def bitMass (y : ℝ) (x : Bool) : ℝ := (1 + sign x * y) / 2

/-- Joint mass for an ordered list indexed by J, conditional on the installation. -/
noncomputable def conditionalMass {J : Type*} [Fintype J]
    (B : Matrix ι ι ℝ) (s : ι → Bool) (labels : J → ι) (bits : J → Bool) : ℝ :=
  ∏ j, bitMass (mean B s (labels j)) (bits j)

variable [DecidableEq ι]

/-- Joint probability of the observed bits, averaged over independent fair fallback signs. -/
noncomputable def jointMass {J : Type*} [Fintype J]
    (B : Matrix ι ι ℝ) (labels : J → ι) (bits : J → Bool) : ℝ :=
  𝔼 s, conditionalMass B s labels bits

/-- Mixed moment, with one factor for each distinct invocation. -/
noncomputable def moment {J : Type*} [Fintype J]
    (B : Matrix ι ι ℝ) (labels : J → ι) : ℝ := 𝔼 s, ∏ j, mean B s (labels j)

/-- A fixed list spends one unit of the coordinate budget at each occurrence. -/
def Allowed {k : ℕ} (labels : Fin k → ι) (t r : ℕ) : Prop :=
  k ≤ t ∧ ∀ i, #{j | labels j = i} ≤ r

/-- Equality of all admissible single-episode fixed-list laws. -/
def Agree (B C : Matrix ι ι ℝ) (t r : ℕ) : Prop :=
  ∀ {k : ℕ} (labels : Fin k → ι), Allowed labels t r →
    ∀ bits, jointMass B labels bits = jointMass C labels bits

private theorem bitMass_sum (y : ℝ) : ∑ x, bitMass y x = 1 := by
  rw [Fintype.sum_bool]
  simp [bitMass, sign]
  ring

private theorem bitMass_signed (y : ℝ) : ∑ x, sign x * bitMass y x = y := by
  rw [Fintype.sum_bool]
  simp [bitMass, sign]
  ring

/-- The actual joint probabilities give the latent mixed moment, even with repeated labels. -/
theorem moment_eq_signed_sum {J : Type*} [Fintype J] [DecidableEq J] (B : Matrix ι ι ℝ)
    (labels : J → ι) :
    moment B labels = ∑ bits : J → Bool, (∏ j, sign (bits j)) * jointMass B labels bits := by
  simp only [jointMass, moment, conditionalMass, Finset.mul_expect, ← Finset.expect_sum_comm,
    ← Finset.prod_mul_distrib]
  apply Finset.expect_congr rfl
  intro s _
  rw [← Fintype.prod_sum (fun j x ↦ sign x * bitMass (mean B s (labels j)) x)]
  simp only [bitMass_signed]

/-- Equal permitted laws agree on the signed product moment of each permitted list. -/
theorem Agree.moment_eq {B C : Matrix ι ι ℝ} {t r k : ℕ} (h : Agree B C t r)
    (labels : Fin k → ι) (ha : Allowed labels t r) : moment B labels = moment C labels := by
  simp only [moment_eq_signed_sum, h labels ha]

/-- Normalization of the fixed-list law follows by summing the fresh conditional draws. -/
theorem jointMass_sum {J : Type*} [Fintype J] [DecidableEq J] (B : Matrix ι ι ℝ)
    (labels : J → ι) : ∑ bits, jointMass B labels bits = 1 := by
  simp only [jointMass, conditionalMass, ← Finset.expect_sum_comm]
  have atSign (s : ι → Bool) : ∑ bits : J → Bool,
      ∏ j, bitMass (mean B s (labels j)) (bits j) = 1 := by
    rw [← Fintype.prod_sum (fun j x ↦ bitMass (mean B s (labels j)) x)]
    simp only [bitMass_sum, Finset.prod_const_one]
  simp only [atSign, Fintype.expect_const]

/-- A nonnegative stochastic channel gives nonnegative mass to each bit sequence. -/
theorem Routing.jointMass_nonneg {p : ℝ} (Q : Routing ι p) {J : Type*} [Fintype J]
    (labels : J → ι) (bits : J → Bool) : 0 ≤ jointMass Q.channel labels bits := by
  apply Finset.expect_nonneg
  intro s _
  apply Finset.prod_nonneg
  intro j _
  have h := Finset.abs_sum_le_sum_abs (fun h ↦ Q.channel (labels j) h * sign (s h)) univ
  have habs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
  simp only [abs_mul, abs_of_nonneg (Q.channel_nonneg _ _), habs, mul_one, Q.row_sum_channel] at h
  change |mean Q.channel s (labels j)| ≤ 1 at h
  have hb := abs_le.mp h
  unfold bitMass
  cases bits j <;> simp only [sign] <;> linarith

end PolicyIdentification
