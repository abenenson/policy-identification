module

public import PolicyIdentification.HeteroPair

/-!
# Square-free cumulants on four labels

`Data.lawAgree` expands arbitrary repeat-free list laws using the means, six
covariances, four third cumulants and a fourth cumulant.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Hetero.Four

open Matrix Finset
open scoped BigOperators

variable {p : ℝ} {m : Fin 4 → ℝ} {B C : Matrix (Fin 4) (Fin 4) ℝ}

/-- Equality of the fifteen square-free cumulants, omitting common
nonzero numerical factors. -/
structure Data (m : Fin 4 → ℝ) (B C : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  first : B *ᵥ m = C *ᵥ m
  pair : ∀ i j, i ≠ j →
    (∑ h, (1 - m h ^ 2) * B i h * B j h) = ∑ h, (1 - m h ^ 2) * C i h * C j h
  triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (∑ h, m h * (1 - m h ^ 2) * B i h * B j h * B k h) =
      ∑ h, m h * (1 - m h ^ 2) * C i h * C j h * C k h
  fourth : (∑ h, (3 * m h ^ 2 - 1) * (1 - m h ^ 2) * ∏ i, B i h) =
    ∑ h, (3 * m h ^ 2 - 1) * (1 - m h ^ 2) * ∏ i, C i h

private theorem Data.cov (eq : Data m B C) (i j) (ne : i ≠ j) :
    covMatrix B m i j = covMatrix C m i j := by
  simpa [covMatrix, Matrix.mul_apply, diagonal_apply, mul_comm, mul_left_comm, mul_assoc]
    using eq.pair i j ne

private theorem Data.third (eq : Data m B C) (i j k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    slice B m i j k = slice C m i j k := by
  have h := congrArg (fun z ↦ 2 * z) (eq.triple i j k ij ik jk)
  simp only [Finset.mul_sum] at h
  simpa [slice, Matrix.mul_apply, diagonal_apply, mul_comm, mul_left_comm, mul_assoc] using h

private theorem Data.last (eq : Data m B C) (l : Fin 4 → Fin 4) (inj : Function.Injective l) :
    cumulant4 B m (l 0) (l 1) (l 2) (l 3) = cumulant4 C m (l 0) (l 1) (l 2) (l 3) := by
  have perm (f : Fin 4 → ℝ) : ∏ i, f i = f (l 0) * f (l 1) * f (l 2) * f (l 3) := by
    let e := Equiv.ofBijective l (Finite.injective_iff_bijective.mp inj)
    rw [← e.prod_comp, Fin.prod_univ_four]
    rfl
  have h := congrArg (fun z ↦ 2 * z) eq.fourth
  simp only [perm, mul_sum] at h
  simpa only [cumulant4, mul_comm, mul_left_comm, mul_assoc] using h

private theorem Data.centered (eq : Data m B C) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    {k : ℕ} (l : Fin k → Fin 4) (inj : Function.Injective l) :
    HiddenLaw.average (law m lo hi) (fun s ↦ ∏ j, (mean B s (l j) - (B *ᵥ m) (l j))) =
      HiddenLaw.average (law m lo hi) (fun s ↦ ∏ j, (mean C s (l j) - (C *ᵥ m) (l j))) := by
  have hk : k ≤ 4 := by simpa using Fintype.card_le_of_injective l inj
  interval_cases k
  · simp
  · simp only [Fin.prod_univ_one, eq.first]
    have step (A : Matrix (Fin 4) (Fin 4) ℝ) (z : ℝ) :
        HiddenLaw.average (law m lo hi) (fun s ↦ mean A s (l 0) - z) =
          (A *ᵥ m) (l 0) - z := by
      rw [← average_mean A m lo hi]
      simp [HiddenLaw.average, mul_sub, sum_sub_distrib, ← sum_mul, (law m lo hi).total]
    rw [step, step, eq.first]
  · simp only [Fin.prod_univ_two, moments2, eq.cov _ _ (inj.ne (by decide : (0 : Fin 2) ≠ 1))]
  · simp only [Fin.prod_univ_three, moments3]
    exact eq.third _ _ _ (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  · simp only [Fin.prod_univ_four, moments4]
    rw [eq.last l inj, eq.cov _ _ (inj.ne (by decide : (0 : Fin 4) ≠ 1)),
      eq.cov _ _ (inj.ne (by decide : (2 : Fin 4) ≠ 3)),
      eq.cov _ _ (inj.ne (by decide : (0 : Fin 4) ≠ 2)),
      eq.cov _ _ (inj.ne (by decide : (1 : Fin 4) ≠ 3)),
      eq.cov _ _ (inj.ne (by decide : (0 : Fin 4) ≠ 3)),
      eq.cov _ _ (inj.ne (by decide : (1 : Fin 4) ≠ 2))]

private theorem expand (m : Fin 4 → ℝ) (w : HiddenLaw.Law 4) (Q : Routing (Fin 4) p)
    {k : ℕ} (l : Fin k → Fin 4) (x : Fin k → Bool) :
    HiddenLaw.episode Q w.mass l x =
      ∑ U ∈ (univ : Finset (Fin k)).powerset,
        ((∏ j ∈ U, sign (x j) / 2) * ∏ j ∈ univ \ U, bitMass ((Q.channel *ᵥ m) (l j)) (x j)) *
        HiddenLaw.average w (fun s ↦
          ∏ j ∈ U, (mean Q.channel s (l j) - (Q.channel *ᵥ m) (l j))) := by
  have split (s : Fin 4 → Bool) (j) :
      bitMass (mean Q.channel s (l j)) (x j) =
        sign (x j) / 2 * (mean Q.channel s (l j) - (Q.channel *ᵥ m) (l j)) +
        bitMass ((Q.channel *ᵥ m) (l j)) (x j) := by
    unfold bitMass
    ring
  simp only [HiddenLaw.episode, Execution.listReturns_eq_prod, ENNReal.toReal_prod,
    Execution.root_mass, split, prod_add, prod_mul_distrib, HiddenLaw.average, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U _ ↦ sum_congr rfl fun s _ ↦ ?_
  ring

/-- The square-free cumulants suffice for all answer laws without repeats. -/
theorem Data.lawAgree {Q R : Routing (Fin 4) p} (eq : Data m Q.channel R.channel)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (t : ℕ) : LawAgree Q R m lo hi t 1 := by
  intro k l ok x
  have inj : Function.Injective l := by
    intro a b hab
    exact card_le_one_iff.mp (ok.2 (l b)) (mem_filter.mpr ⟨mem_univ _, hab⟩)
      (mem_filter.mpr ⟨mem_univ _, rfl⟩)
  rw [expand m, expand m]
  refine sum_congr rfl fun U _ ↦ congrArg₂ (· * ·) (by rw [eq.first]) ?_
  let e := (Fintype.equivFin U).symm
  have restrict (f : Fin k → ℝ) : (∏ j ∈ U, f j) = ∏ j, f (e j) := by
    rw [← prod_attach]
    exact (e.prod_comp (fun j ↦ f j.val)).symm
  simp_rw [restrict]
  exact eq.centered lo hi (fun j ↦ l (e j)) (inj.comp (Subtype.val_injective.comp e.injective))

end PolicyIdentification.Hetero.Four
