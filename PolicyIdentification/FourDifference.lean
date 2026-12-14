module

public import PolicyIdentification.FourLabels

/-!
# Polynomial differences of square-free cumulants

The two matrices are the rays with parameters `v` and `-v`. Their differences
are divisible by `2*u*v`, `2*u^2*v` and `2*u^3*v` at orders two, three and four.
`data_of_equations` uses the polynomial quotients, including at the origin.
-/

@[expose] public section
noncomputable section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Hetero.Four

open Matrix Finset
open scoped BigOperators

local notation "P" => partner
local notation "K" => across
local notation "L" => other

variable {m : Fin 4 → ℝ} {q E X : Entries} {u v : ℝ}

/-- Source variances. -/
def variance (m : Fin 4 → ℝ) (i : Fin 4) : ℝ := 1 - m i ^ 2

/-- Fourth source cumulant divided by twice the variance. -/
def beta (m : Fin 4 → ℝ) (i : Fin 4) : ℝ := 3 * m i ^ 2 - 1

/-- A ray of matrices issuing from the identity. -/
def ray (u v : ℝ) (q E : Entries) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) + u * (q i j + v * E i j)

/-- The weighted displacement is specified only off the diagonal. -/
def Linked (m : Fin 4 → ℝ) (E X : Entries) : Prop :=
  ∀ i j, i ≠ j → variance m j * E i j = X i j

/-- Coefficient of `u` in a normalized covariance difference. -/
def pairError (m : Fin 4 → ℝ) (q E : Entries) (i j : Fin 4) : ℝ :=
  ∑ h, variance m h * (E i h * q j h + q i h * E j h)

private theorem first_eq (zero : ∀ i, ∑ j, E i j * m j = 0) :
    ray u v q E *ᵥ m = ray u (-v) q E *ᵥ m := by
  funext i
  apply sub_eq_zero.mp
  rw [show (ray u v q E *ᵥ m) i - (ray u (-v) q E *ᵥ m) i =
      2 * u * v * ∑ j, E i j * m j by
    simp only [Matrix.mulVec, dotProduct, ← sum_sub_distrib, mul_sum, ray, Matrix.of_apply]
    exact sum_congr rfl fun j _ ↦ by ring]
  rw [zero, mul_zero]

private theorem pair_eq (link : Linked m E X) (i j : Fin 4) (ij : i ≠ j)
    (eq : X i j + X j i + u * pairError m q E i j = 0) :
    (∑ h, variance m h * ray u v q E i h * ray u v q E j h) =
      ∑ h, variance m h * ray u (-v) q E i h * ray u (-v) q E j h := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  have term (h) :
      variance m h * ray u v q E i h * ray u v q E j h -
        variance m h * ray u (-v) q E i h * ray u (-v) q E j h =
      2 * u * v * ((if i = h then variance m h * E j h else 0) +
        (if j = h then variance m h * E i h else 0) +
        u * (variance m h * (E i h * q j h + q i h * E j h))) := by
    simp only [ray, Matrix.of_apply]
    split_ifs <;> ring
  simp_rw [term]
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum]
  simp only [sum_ite_eq, mem_univ, ite_true, link i j ij, link j i ij.symm]
  rw [add_comm (X j i), ← pairError, eq, mul_zero]

/-- The odd part of a perturbed triple product, divided by `v`. -/
def oddThree (q E : Entries) (v : ℝ) (i j k h : Fin 4) : ℝ :=
  E i h * (q j h * q k h + v ^ 2 * E j h * E k h) +
    q i h * (E j h * q k h + q j h * E k h)

/-- A column's contribution to a leading triple equation. -/
def bracket (X q : Entries) (i j h : Fin 4) : ℝ :=
  X i h * q j h + X j h * q i h

/-- Leading equation on the triple omitting the partner of `i`. -/
def tri (m : Fin 4 → ℝ) (X q : Entries) (i : Fin 4) : ℝ :=
  m i * bracket X q (K i) (L i) i + m (K i) * bracket X q i (L i) (K i) +
    m (L i) * bracket X q i (K i) (L i)

/-- Coefficient of `u` in the normalized third difference. -/
def triError (m : Fin 4 → ℝ) (q E : Entries) (v : ℝ) (i : Fin 4) : ℝ :=
  ∑ h, m h * variance m h * oddThree q E v i (K i) (L i) h

private theorem triple_term (link : Linked m E X) (i j k h : Fin 4)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    m h * variance m h * ray u v q E i h * ray u v q E j h * ray u v q E k h -
      m h * variance m h * ray u (-v) q E i h * ray u (-v) q E j h * ray u (-v) q E k h =
    2 * u ^ 2 * v * ((if i = h then m h * bracket X q j k h else 0) +
      (if j = h then m h * bracket X q i k h else 0) +
      (if k = h then m h * bracket X q i j h else 0) +
      u * (m h * variance m h * oddThree q E v i j k h)) := by
  simp only [ray, Matrix.of_apply, bracket, oddThree]
  by_cases a : i = h
  · subst h
    simp only [ite_true, ite_eq_right ij.symm, ite_eq_right ik.symm,
      ← link j i ij.symm, ← link k i ik.symm]
    ring
  by_cases b : j = h
  · subst h
    simp only [ite_true, ite_eq_right ij, ite_eq_right jk.symm, ← link i j ij, ← link k j jk.symm]
    ring
  by_cases c : k = h
  · subst h
    simp only [ite_true, ite_eq_right ik, ite_eq_right jk, ← link i k ik, ← link j k jk]
    ring
  simp only [ite_eq_right a, ite_eq_right b, ite_eq_right c]
  ring

private theorem triple_eq (link : Linked m E X) (i : Fin 4)
    (eq : tri m X q i + u * triError m q E v i = 0) :
    (∑ h, m h * variance m h * ray u v q E i h * ray u v q E (K i) h * ray u v q E (L i) h) =
      ∑ h, m h * variance m h * ray u (-v) q E i h * ray u (-v) q E (K i) h *
        ray u (-v) q E (L i) h := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine (sum_congr rfl fun h _ ↦ triple_term (u := u) (v := v) link i (K i) (L i) h
    (across_ne_self i).symm (other_ne_self i).symm (across_ne_other i)).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum]
  simp only [sum_ite_eq, mem_univ, ite_true]
  rw [← tri, ← triError, eq, mul_zero]

/-- Leading fourth difference, linear in the weighted displacement. -/
def quad (m : Fin 4 → ℝ) (X q : Entries) : ℝ :=
  ∑ i, beta m i * (X (P i) i * q (K i) i * q (L i) i +
    q (P i) i * bracket X q (K i) (L i) i)

/-- Contribution of the three displaced off-diagonal entries of a column. -/
def cubic (m : Fin 4 → ℝ) (E : Entries) : ℝ :=
  ∑ i, beta m i * variance m i * E (P i) i * E (K i) i * E (L i) i

/-- Coefficient of `u` in the normalized fourth difference. -/
def quadError (m : Fin 4 → ℝ) (q E : Entries) (v : ℝ) : ℝ :=
  ∑ i, beta m i * variance m i * (q i i * oddThree q E v (P i) (K i) (L i) i +
    E i i * (q (P i) i * (q (K i) i * q (L i) i + v ^ 2 * E (K i) i * E (L i) i) +
    v ^ 2 * E (P i) i * (E (K i) i * q (L i) i + q (K i) i * E (L i) i)))

private theorem fourth_eq (link : Linked m E X)
    (eq : quad m X q + v ^ 2 * cubic m E + u * quadError m q E v = 0) :
    (∑ h, beta m h * variance m h * ∏ i, ray u v q E i h) =
      ∑ h, beta m h * variance m h * ∏ i, ray u (-v) q E i h := by
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (show 2 * u ^ 3 * v *
    (quad m X q + v ^ 2 * cubic m E + u * quadError m q E v) = 0 by rw [eq, mul_zero])
  simp only [quad, cubic, quadError, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [prod_four i, prod_four i (fun j ↦ ray u (-v) q E j i)]
  simp only [ray, Matrix.of_apply, ite_true, ite_eq_right (partner_ne_self i),
    ite_eq_right (across_ne_self i), ite_eq_right (other_ne_self i), oddThree, bracket,
    ← link _ _ (partner_ne_self i), ← link _ _ (across_ne_self i), ← link _ _ (other_ne_self i)]
  ring

/-- Exact polynomial equations for equality of all the square-free cumulants. -/
theorem data_of_equations (link : Linked m E X) (zero : ∀ i, ∑ j, E i j * m j = 0)
    (pair : ∀ i j, i ≠ j → X i j + X j i + u * pairError m q E i j = 0)
    (third : ∀ i, tri m X q i + u * triError m q E v i = 0)
    (last : quad m X q + v ^ 2 * cubic m E + u * quadError m q E v = 0) :
    Data m (ray u v q E) (ray u (-v) q E) := by
  exact ⟨first_eq zero, fun i j ij ↦ pair_eq link i j ij (pair i j ij),
    all_triples _ _ _ (fun i ↦ triple_eq link i (third i)), fourth_eq link last⟩

end PolicyIdentification.Hetero.Four
