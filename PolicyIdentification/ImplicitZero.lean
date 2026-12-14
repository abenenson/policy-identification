module

public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Implicit zeros for systems with an identity fiber

`exists_implicit_zero` specializes the product-domain implicit function theorem
to a system that is the identity in the unknowns at parameter zero.
-/

@[expose] public section
namespace PolicyIdentification.Hetero.Four

open Filter
open scoped Topology

/-- A continuously differentiable system that restricts to the identity at
parameter zero admits a local branch of zeros tending to zero. -/
theorem exists_implicit_zero {D Y : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : D × Y → Y} (smooth : ContDiff ℝ 1 F) (fiber : ∀ y, F (0, y) = y) :
    ∃ ψ : D → Y, Tendsto ψ (𝓝 0) (𝓝 0) ∧ ∀ᶠ s in 𝓝 0, F (s, ψ s) = 0 := by
  let J := ContinuousLinearMap.inr ℝ D Y
  let A := fderiv ℝ F (0, 0)
  have d : HasStrictFDerivAt F A (0, 0) := smooth.hasStrictFDerivAt one_ne_zero
  have di : HasFDerivAt id (A.comp J) 0 := by
    have eq : F ∘ J = id := funext fiber
    rw [← eq]
    exact d.hasFDerivAt.comp (0 : Y) J.hasFDerivAt
  have inv : (A.comp J).IsInvertible := by
    rw [di.unique (hasFDerivAt_id _)]
    exact ⟨ContinuousLinearEquiv.refl ℝ Y, rfl⟩
  refine ⟨d.implicitFunctionOfProdDomain inv, d.tendsto_implicitFunctionOfProdDomain inv, ?_⟩
  simpa only [fiber] using d.eventually_apply_implicitFunctionOfProdDomain inv

end PolicyIdentification.Hetero.Four
