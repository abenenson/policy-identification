module

public import PolicyIdentification.FourBase

/-!
# Solving the four triple equations at the starting point

`velocity_tri` gives a right inverse for the leading triple equations.
A zero mean switches the free coordinate from its own column to a
partner entry in the opposite pair. All partner velocities are strictly
positive when the requested triple values vanish.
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

/-- In a column opposite a zero mean, one partner velocity can adjust
the corresponding triple. -/
def partnerSpeed (m d : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (1 + if m (K i) = 0 then d (K i) else 0) / variance m i

/-- Contribution from the other two columns of the triple. -/
def partnerPart (m d : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  m (K i) * basisDir m 0 i (K i) * partnerSpeed m d (K i) +
  m (L i) * basisDir m 0 i (L i) * partnerSpeed m d (L i)

/-- The opposite entries alone give the requested component at a zero mean. -/
theorem partnerPart_zero (hm : Ordered m) (d : Fin 4 → ℝ) (i) (z : m i = 0) :
    partnerPart m d i = d i := by
  have nz (j) (ne : j ≠ i) : m j ≠ 0 := z ▸ hm.strict.injective.ne ne
  have edge_eq (j) (ne : j ≠ i) : m j * edge m i j = variance m j := by
    unfold edge
    rw [z, sub_zero, mul_div_cancel₀ _ (nz j ne)]
    simp [variance, z]
  have x := basis_across m 0 (K i)
  have y := basis_other m 0 (L i)
  simp only [across_across, other_other, sub_zero, mul_one] at x y
  unfold partnerPart
  rw [x, y, mul_neg, edge_eq _ (across_ne_self i), edge_eq _ (other_ne_self i)]
  simp only [partnerSpeed, across_across, across_other, z, ite_true,
    ite_eq_right (nz _ (partner_ne_self i)), neg_mul, mul_div_cancel₀ _ (hm.pos _).ne']
  ring

/-- One remaining cross entry per column absorbs the residual at each
nonzero mean. At a zero mean the residual already vanishes. -/
def crossSpeed (m d : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (d i - partnerPart m d i) / (m i * basisDir m 0 (L i) i)

/-- A balanced array solving the four linearized triple equations. -/
def velocity (m d : Fin 4 → ℝ) : Entries :=
  balance fun i j ↦ if i = P j then partnerSpeed m d j else
    if i = K j then crossSpeed m d j else 0

@[simp] theorem velocity_partner (m d : Fin 4 → ℝ) (i) :
    velocity m d (P i) i = partnerSpeed m d i := by
  simp [velocity]

@[simp] theorem velocity_across (m d : Fin 4 → ℝ) (i) :
    velocity m d (K i) i = crossSpeed m d i := by
  simp [velocity, (partner_ne_across i).symm]

@[simp] theorem velocity_other (m d : Fin 4 → ℝ) (i) : velocity m d (L i) i = 0 := by
  simp [velocity, (partner_ne_other i).symm, (across_ne_other i).symm]

theorem velocity_partner_pos (hm : Ordered m) (i) : 0 < velocity m 0 (P i) i := by
  rw [velocity_partner]
  simp only [partnerSpeed, Pi.zero_apply, ite_self, add_zero]
  exact div_pos zero_lt_one (hm.pos i)

/-- The four triple components can be prescribed independently, including
when one of the means vanishes. -/
theorem velocity_tri (hm : Ordered m) (d : Fin 4 → ℝ) (i) :
    tri m (basisDir m 0) (velocity m d) i = d i := by
  have v₁ := velocity_partner m d (K i)
  have v₂ := velocity_partner m d (L i)
  have x₁ := basis_partner m 0 (K i)
  have x₂ := basis_partner m 0 (L i)
  simp only [partner_across, partner_other, mul_zero] at v₁ v₂ x₁ x₂
  have step : tri m (basisDir m 0) (velocity m d) i =
      m i * basisDir m 0 (L i) i * crossSpeed m d i + partnerPart m d i := by
    simp only [tri, bracket, v₁, v₂, x₁, x₂, velocity_other, velocity_across, partnerPart]
    ring
  rw [step]
  by_cases z : m i = 0
  · rw [z, zero_mul, zero_mul, zero_add, partnerPart_zero hm d i z]
  · have nz : basisDir m 0 (L i) i ≠ 0 := by
      rw [basis_other, neg_ne_zero]
      exact edge_ne hm (other_ne_self i)
    rw [crossSpeed, mul_div_cancel₀ _ (mul_ne_zero z nz), sub_add_cancel]

end PolicyIdentification.Hetero.Four
