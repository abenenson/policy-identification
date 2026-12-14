module

public import PolicyIdentification.FourSystem
public import PolicyIdentification.ImplicitZero
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Smooth continuation of the four-label equations

The case splits in the coefficients depend on the labels and prescribed
means alone. With these fixed, all components are polynomials in the
controls and external parameters. `exists_controls` yields exact solutions.
-/

@[expose] public section
noncomputable section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Hetero.Four

open Filter
open scoped BigOperators Topology

local notation "P" => partner
local notation "K" => across
local notation "L" => other

variable {m : Fin 4 → ℝ} {h : Fin 4 → ℝ}

private theorem smooth_balance {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → Entries} (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (fun s ↦ balance (f s)) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  simp only [balance]
  split_ifs <;> fun_prop

private theorem smooth_partner (m : Fin 4 → ℝ) (i) :
    ContDiff ℝ 1 (fun d ↦ partnerSpeed m d i) := by
  unfold partnerSpeed
  split_ifs <;> fun_prop

private theorem smooth_cross (m : Fin 4 → ℝ) (i) :
    ContDiff ℝ 1 (fun d ↦ crossSpeed m d i) := by
  have a := smooth_partner m (K i)
  have b := smooth_partner m (L i)
  unfold crossSpeed partnerPart
  fun_prop

theorem smooth_velocity (m : Fin 4 → ℝ) : ContDiff ℝ 1 (velocity m) := by
  unfold velocity
  apply smooth_balance
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  by_cases p : i = P j
  · simpa only [ite_eq_left p] using smooth_partner m j
  by_cases k : i = K j
  · simpa only [ite_eq_right p, ite_eq_left k] using smooth_cross m j
  simp only [ite_eq_right p, ite_eq_right k]
  exact contDiff_const

theorem smooth_speed (m h : Fin 4 → ℝ) :
    ContDiff ℝ 1 (fun s : (ℝ × ℝ) × Controls ↦ velocity m (target m h s.2)) := by
  apply (smooth_velocity m).comp (f := fun s : (ℝ × ℝ) × Controls ↦ target m h s.2)
  unfold target
  fun_prop

theorem smooth_center (m h : Fin 4 → ℝ) :
    ContDiff ℝ 1 (fun s : (ℝ × ℝ) × Controls ↦ center m h s.1.1 s.2) := by
  have hv := smooth_speed m h
  unfold center
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  have ht : ContDiff ℝ 1 (fun s : (ℝ × ℝ) × Controls ↦ s.1.1) := by fun_prop
  exact contDiff_const.add (ht.mul (contDiff_pi.mp (contDiff_pi.mp hv i) j))

private abbrev Input := (ℝ × ℝ) × Controls

private theorem smooth_delta (m : Fin 4 → ℝ) :
    ContDiff ℝ 1 (fun s : Input ↦ delta m s.1.1 s.2.2.1 s.2.1) := by
  unfold delta repair deficit
  fun_prop

theorem smooth_displacement (m : Fin 4 → ℝ) :
    ContDiff ℝ 1 (fun s : (ℝ × ℝ) × Controls ↦ displacement m s.1.1 s.2.2.1 s.2.1) := by
  unfold displacement
  apply smooth_balance
  unfold weighted delta repair deficit
  fun_prop

private theorem smooth_quad (m h : Fin 4 → ℝ) :
    ContDiff ℝ 1 (fun s : Input ↦ reducedQuad m h s.1.1 s.2) := by
  have hd := smooth_delta m
  have hv := smooth_speed m h
  have hq := smooth_center m h
  simp only [reducedQuad, bracket, weighted]
  fun_prop

/-- At fixed means and column scales, every equation is smooth in the
two parameters and all the unknowns. -/
theorem smooth_system (m h : Fin 4 → ℝ) : ContDiff ℝ 1 (system m h) := by
  have hd := smooth_delta m
  have hv := smooth_speed m h
  have hq := smooth_center m h
  have he := smooth_displacement m
  have hk := smooth_quad m h
  unfold system
  dsimp only
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · unfold pairError
    fun_prop
  · unfold cubic quadError oddThree
    fun_prop
  · unfold tri bracket triError oddThree
    fun_prop

/-- Simultaneous exact solutions near zero with all controls tending to zero. -/
theorem exists_controls (hm : Ordered m) (nz : pivot m h ≠ 0) :
    ∃ ψ : ℝ × ℝ → Controls, Tendsto ψ (𝓝 0) (𝓝 0) ∧
      ∀ᶠ s in 𝓝 0, system m h (s, ψ s) = 0 := by
  exact exists_implicit_zero (smooth_system m h) (system_zero hm nz)

end PolicyIdentification.Hetero.Four
