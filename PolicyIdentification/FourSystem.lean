module

public import PolicyIdentification.FourVelocity

/-!
# A regular system of equations at the identity

Use `v = t²` and `u = t² z`. The pair equations are corrected at order
`t²`, the triple and fourth equations at order `t`. This leaves the
identity on the control variables at `(t,z) = (0,0)`, so the entire
construction needs only one implicit function.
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

variable {m : Fin 4 → ℝ} {h : Fin 4 → ℝ}

/-- Pair corrections, fourth pivot and four triple coordinates. -/
abbrev Controls := Entries × ℝ × (Fin 4 → ℝ)

/-- Residual triple values after the contribution from rotating the matching. -/
def target (m h : Fin 4 → ℝ) (y : Controls) (i : Fin 4) : ℝ :=
  y.2.2 i - y.2.1 * tri m (basisDir m 1) (base m h) i

/-- Direction of the midpoint channel. -/
def center (m h : Fin 4 → ℝ) (t : ℝ) (y : Controls) : Entries := fun i j ↦
  base m h i j + t * velocity m (target m h y) i j

/-- The normalized fourth term after removal of one additional factor of `t`. -/
def reducedQuad (m h : Fin 4 → ℝ) (t : ℝ) (y : Controls) : ℝ :=
  let q := center m h t y
  let X := weighted m t y.2.1 y.1
  ∑ i, beta m i * (delta m t y.2.1 y.1 (P i) i * q (K i) i * q (L i) i +
    velocity m (target m h y) (P i) i * bracket X q (K i) (L i) i)

/-- Polynomial equations in the controls and the two external parameters.
The redundant ordered pair coordinates encode six unordered constraints. -/
def system (m h : Fin 4 → ℝ) (s : (ℝ × ℝ) × Controls) : Controls :=
  let t := s.1.1
  let z := s.1.2
  let y := s.2
  let q := center m h t y
  let E := displacement m t y.2.1 y.1
  (fun i j ↦ y.1 i j + z * pairError m q E i j / (2 * edge m i j),
   (reducedQuad m h t y + t ^ 3 * cubic m E + t * z * quadError m q E (t ^ 2)) / pivot m h,
   fun i ↦ tri m (basisDir m 0) (velocity m (target m h y)) i +
     tri m (delta m t y.2.1 y.1) q i + t * z * triError m q E (t ^ 2) i)

@[simp] theorem center_zero (m h : Fin 4 → ℝ) (y : Controls) : center m h 0 y = base m h := by
  funext i j
  simp [center]

@[simp] theorem target_zero (m h : Fin 4 → ℝ) : target m h 0 = 0 := by
  funext i
  simp [target]

@[simp] theorem weighted_zero (m : Fin 4 → ℝ) (A : ℝ) (C : Entries) :
    weighted m 0 A C = basisDir m 0 := by
  funext i j
  simp [weighted]

private theorem reducedQuad_zero (hm : Ordered m) (h : Fin 4 → ℝ) (y : Controls) :
    reducedQuad m h 0 y = y.2.1 * pivot m h := by
  simp only [reducedQuad, center_zero, weighted_zero, base_bracket hm, mul_zero, add_zero,
    pivot, quad, mul_sum, base_partner, zero_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [delta, zero_mul, add_zero]
  ring

private theorem tri_delta_zero (m : Fin 4 → ℝ) (A : ℝ) (C q : Entries) (i : Fin 4) :
    tri m (delta m 0 A C) q i = A * tri m (basisDir m 1) q i := by
  simp only [tri, bracket, delta, zero_mul, add_zero]
  ring

/-- At the origin the system is exactly the identity in all controls. -/
theorem system_zero (hm : Ordered m) (nz : pivot m h ≠ 0) (y : Controls) :
    system m h (0, y) = y := by
  apply Prod.ext
  · funext i j
    simp [system]
  apply Prod.ext
  · simp [system, reducedQuad_zero hm, nz]
  funext i
  simp only [system, Prod.fst_zero, Prod.snd_zero, center_zero, tri_delta_zero, velocity_tri hm,
    zero_mul, add_zero, target]
  ring

private theorem tri_split (hm : Ordered m) (h : Fin 4 → ℝ) (t : ℝ) (y : Controls) (i) :
    tri m (weighted m t y.2.1 y.1) (center m h t y) i =
      t * (tri m (basisDir m 0) (velocity m (target m h y)) i +
        tri m (delta m t y.2.1 y.1) (center m h t y) i) := by
  have z := base_tri hm h i
  simp only [tri, bracket, weighted, center] at z ⊢
  linear_combination z

private theorem quad_split (m h : Fin 4 → ℝ) (t : ℝ) (y : Controls) :
    quad m (weighted m t y.2.1 y.1) (center m h t y) = t * reducedQuad m h t y := by
  simp only [quad, reducedQuad, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have x : weighted m t y.2.1 y.1 (P i) i = t * delta m t y.2.1 y.1 (P i) i := by
    simp [weighted]
  have q : center m h t y (P i) i = t * velocity m (target m h y) (P i) i := by
    simp [center]
  rw [x, q]
  ring

private theorem pair_split (hm : Ordered m) (t z : ℝ) (y : Controls) (q E : Entries)
    (data : ∀ i j, y.1 i j + z * pairError m q E i j / (2 * edge m i j) = 0)
    (i j : Fin 4) (ij : i ≠ j) :
    weighted m t y.2.1 y.1 i j + weighted m t y.2.1 y.1 j i +
      t ^ 2 * z * pairError m q E i j = 0 := by
  have symm : pairError m q E j i = pairError m q E i j := by
    apply sum_congr rfl
    intro h _
    ring
  have a := data i j
  have b := data j i
  rw [edge_swap m i j, symm] at b
  have nz := edge_ne hm ij
  field_simp at a b
  rw [weighted_add_swap]
  linear_combination t ^ 2 / 2 * a - t ^ 2 / 2 * b

/-- Solving the regular system implies exact equality of the fifteen
cumulants of the two channels. -/
theorem system_data (hm : Ordered m) (nz : pivot m h ≠ 0) (t z : ℝ) (y : Controls)
    (sol : system m h ((t, z), y) = 0) :
    let q := center m h t y
    let E := displacement m t y.2.1 y.1
    Data m (ray (t ^ 2 * z) (t ^ 2) q E) (ray (t ^ 2 * z) (-(t ^ 2)) q E) := by
  intro q E
  apply data_of_equations (displacement_linked hm t y.2.1 y.1)
    (displacement_mean hm t y.2.1 y.1)
  · apply pair_split hm t z y q E
    intro i j
    exact congrFun (congrFun (congrArg Prod.fst sol) i) j
  · intro i
    have eq : tri m (basisDir m 0) (velocity m (target m h y)) i +
        tri m (delta m t y.2.1 y.1) q i + t * z * triError m q E (t ^ 2) i = 0 :=
      congrFun (congrArg (fun a : Controls ↦ a.2.2) sol) i
    rw [tri_split hm h t y]
    linear_combination t * eq
  · have eq : (reducedQuad m h t y + t ^ 3 * cubic m E +
        t * z * quadError m q E (t ^ 2)) / pivot m h = 0 :=
      congrArg (fun a : Controls ↦ a.2.1) sol
    rw [div_eq_zero_iff] at eq
    rw [quad_split]
    linear_combination t * eq.resolve_right nz

end PolicyIdentification.Hetero.Four
