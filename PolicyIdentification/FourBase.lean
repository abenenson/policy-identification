module

public import PolicyIdentification.FourDirection

/-!
# The starting point for the four-label equations

The cross entries of `base` cancel in each column's bracket. Choosing
the positive column scales separately gives a nonzero fourth pivot even
if some fourth source cumulants vanish.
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

variable {m : Fin 4 → ℝ}

@[simp] theorem basis_partner (m : Fin 4 → ℝ) (a : ℝ) (i) :
    basisDir m a (P i) i = edge m (P i) i * a := by
  simp [basisDir, pattern]

@[simp] theorem basis_across (m : Fin 4 → ℝ) (a : ℝ) (i) :
    basisDir m a (K i) i = edge m (K i) i * (1 - a) := by
  simp [basisDir, pattern, (partner_ne_across i).symm]

@[simp] theorem basis_other (m : Fin 4 → ℝ) (a : ℝ) (i) :
    basisDir m a (L i) i = -edge m (L i) i := by
  simp [basisDir, pattern, (partner_ne_other i).symm, (across_ne_other i).symm]

/-- At the starting point only entries between opposite pairs are nonzero
off the diagonal. -/
def base (m h : Fin 4 → ℝ) : Entries :=
  balance (fun i j ↦ h j * |basisDir m 0 i j|)

@[simp] theorem base_partner (m h : Fin 4 → ℝ) (i) : base m h (P i) i = 0 := by
  simp [base]

@[simp] theorem base_across (m h : Fin 4 → ℝ) (i) :
    base m h (K i) i = h i * |edge m (K i) i| := by
  simp [base]

@[simp] theorem base_other (m h : Fin 4 → ℝ) (i) :
    base m h (L i) i = h i * |edge m (L i) i| := by
  simp [base]

theorem base_bracket (hm : Ordered m) (h : Fin 4 → ℝ) (i) :
    bracket (basisDir m 0) (base m h) (K i) (L i) i = 0 := by
  have side : ∀ j, (j < K j ∧ j < L j) ∨ (K j < j ∧ L j < j) := by decide
  have pos (j) (lt : j < i) : 0 < edge m j i :=
    div_pos (mul_pos (hm.pos j) (hm.pos i)) (sub_pos.mpr (hm.strict lt))
  have neg (j) (lt : i < j) : edge m j i < 0 :=
    div_neg_of_pos_of_neg (mul_pos (hm.pos j) (hm.pos i)) (sub_neg.mpr (hm.strict lt))
  simp only [bracket, basis_across, basis_other, base_across, base_other]
  rcases side i with h | h
  · rw [abs_of_neg (neg _ h.1), abs_of_neg (neg _ h.2)]
    ring
  · rw [abs_of_pos (pos _ h.1), abs_of_pos (pos _ h.2)]
    ring

theorem base_tri (hm : Ordered m) (h : Fin 4 → ℝ) (i) :
    tri m (basisDir m 0) (base m h) i = 0 := by
  have z₁ := base_partner m h (K i)
  have z₂ := base_partner m h (L i)
  have x₁ := basis_partner m 0 (K i)
  have x₂ := basis_partner m 0 (L i)
  simp only [partner_across, partner_other, mul_zero] at z₁ z₂ x₁ x₂
  rw [tri, base_bracket hm]
  simp [bracket, z₁, z₂, x₁, x₂]

private theorem exists_beta_ne (hm : Ordered m) : ∃ i, beta m i ≠ 0 := by
  by_contra! all
  have sq (i j) : m i ^ 2 = m j ^ 2 := by
    have a := all i
    have b := all j
    unfold beta at a b
    linarith
  have neg (i : Fin 4) (ne : i ≠ 0) : m i = -m 0 :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (sq i 0)).resolve_left (hm.strict.injective.ne ne)
  exact hm.strict.injective.ne (by decide : (1 : Fin 4) ≠ 2)
    ((neg 1 (by decide)).trans (neg 2 (by decide)).symm)

private theorem scale_nonzero (f : Fin 4 → ℝ) (i) (ne : f i ≠ 0) :
    ∃ h : Fin 4 → ℝ, (∀ j, 0 < h j) ∧ ∑ j, f j * (h j) ^ 2 ≠ 0 := by
  by_cases z : ∑ j, f j = 0
  · refine ⟨fun j ↦ if i = j then 2 else 1, fun j ↦ by dsimp; split <;> norm_num, ?_⟩
    have eq (j) : f j * (if i = j then 2 else 1 : ℝ) ^ 2 =
        f j + (if i = j then 3 * f j else 0) := by
      split <;> ring
    simp_rw [eq]
    simp [sum_add_distrib, z, ne]
  · exact ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by simpa⟩

/-- Fourth-order pivot at the starting point. -/
def pivot (m h : Fin 4 → ℝ) := quad m (basisDir m 1) (base m h)

/-- Positive column scales with a nonzero pivot. At most one scale
needs to differ from one. -/
theorem exists_pivot (hm : Ordered m) :
    ∃ h : Fin 4 → ℝ, (∀ i, 0 < h i) ∧ pivot m h ≠ 0 := by
  let f (i) := beta m i * edge m (P i) i * |edge m (K i) i| * |edge m (L i) i|
  obtain ⟨i, ne⟩ := exists_beta_ne hm
  have nz : f i ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero ne (edge_ne hm (partner_ne_self i)))
      (abs_ne_zero.mpr (edge_ne hm (across_ne_self i))))
    (abs_ne_zero.mpr (edge_ne hm (other_ne_self i)))
  obtain ⟨h, hp, good⟩ := scale_nonzero f i nz
  refine ⟨h, hp, ?_⟩
  suffices pivot m h = ∑ j, f j * h j ^ 2 by rwa [this]
  unfold pivot quad
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [basis_partner, base_partner, base_across, base_other, f]
  ring

end PolicyIdentification.Hetero.Four
