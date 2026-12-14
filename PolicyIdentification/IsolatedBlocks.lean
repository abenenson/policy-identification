module

public import PolicyIdentification.HeteroPair
import Mathlib.Data.Matrix.Block

/-!
# Independent blocks of labels

`Routing.sumAlong` joins two arbitrary routings without cross-block calls.
`Hetero.episode_sumAlong` factors each episode after grouping its list positions
by block. `Hetero.LawAgree.sumAlong` transfers agreement at both original caps.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Routing

open Matrix Finset
open scoped BigOperators

variable {a b n : ℕ} {p : ℝ}

/-- Relabel a disjoint union of two routing matrices by `e`. -/
noncomputable def sumAlong (e : Fin a ⊕ Fin b ≃ Fin n)
    (Q : Routing (Fin a) p) (S : Routing (Fin b) p) : Routing (Fin n) p := by
  refine ⟨(fromBlocks Q.weight 0 0 S.weight).submatrix e.symm e.symm, ?_, ?_, ?_, Q.subcritical⟩
  · intro i j
    simp only [submatrix_apply]
    cases e.symm i <;> cases e.symm j <;> simp [Q.nonneg, S.nonneg]
  · intro i
    simp only [submatrix_apply]
    cases e.symm i <;> simp [Q.loopless, S.loopless]
  · intro i
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp only [submatrix_apply, Equiv.symm_apply_apply]
    cases e.symm i with
    | inl j => simpa using Q.budget j
    | inr j => simpa using S.budget j

/-- Evaluate an endpoint reward from its one-step equation. -/
private theorem solve_reward (Q : Routing (Fin a) p) (v y : Fin a → ℝ)
    (step : ∀ i, y i = Q.stop i * v i + ∑ j, Q.weight i j * y j) :
    y = Q.channel *ᵥ v := by
  have eq : (1 - Q.weight) *ᵥ y = diagonal Q.stop *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add]
    funext i
    rw [Pi.add_apply, Matrix.mulVec_diagonal]
    exact step i
  rw [Routing.channel, ← Matrix.mulVec_mulVec, ← eq, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ Q.resolvent_det, Matrix.one_mulVec]

/-- Endpoint rewards on either block depend only on that block. -/
theorem sumAlong_reward (e : Fin a ⊕ Fin b ≃ Fin n)
    (Q : Routing (Fin a) p) (S : Routing (Fin b) p) (v : Fin n → ℝ) :
    (∀ i, ((sumAlong e Q S).channel *ᵥ v) (e (.inl i)) =
      (Q.channel *ᵥ (fun j ↦ v (e (.inl j)))) i) ∧
    (∀ i, ((sumAlong e Q S).channel *ᵥ v) (e (.inr i)) =
      (S.channel *ᵥ (fun j ↦ v (e (.inr j)))) i) := by
  let B := sumAlong e Q S
  let y := B.channel *ᵥ v
  have step (i) : y i = B.stop i * v i + ∑ j, B.weight i j * y j := by
    dsimp only [y]
    conv_lhs => rw [B.channel_eq, add_mulVec, ← mulVec_mulVec, Pi.add_apply, mulVec_diagonal]
    rfl
  constructor
  · apply congrFun (solve_reward Q _ (fun i ↦ y (e (.inl i))) ?_)
    intro i
    rw [step, Routing.stop, ← e.sum_comp, Fintype.sum_sum_type, ← e.sum_comp
      (fun j ↦ B.weight (e (.inl i)) j * y j), Fintype.sum_sum_type]
    simp [B, sumAlong, Routing.stop]
  · apply congrFun (solve_reward S _ (fun i ↦ y (e (.inr i))) ?_)
    intro i
    rw [step, Routing.stop, ← e.sum_comp, Fintype.sum_sum_type, ← e.sum_comp
      (fun j ↦ B.weight (e (.inr i)) j * y j), Fintype.sum_sum_type]
    simp [B, sumAlong, Routing.stop]

end PolicyIdentification.Routing

namespace PolicyIdentification.Hetero

open Matrix Finset
open scoped BigOperators

variable {a b n : ℕ} {p : ℝ}

/-- The independent sign mass is a product across the two blocks. -/
theorem law_mass_sumAlong (e : Fin a ⊕ Fin b ≃ Fin n) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (s : Fin n → Bool) :
    (law m lo hi).mass s =
      (law (fun i ↦ m (e (.inl i))) (fun _ ↦ lo _) (fun _ ↦ hi _)).mass
        (fun i ↦ s (e (.inl i))) *
      (law (fun i ↦ m (e (.inr i))) (fun _ ↦ lo _) (fun _ ↦ hi _)).mass
        (fun i ↦ s (e (.inr i))) := by
  change (∏ i, bitMass (m i) (s i)) = _
  rw [← e.prod_comp, Fintype.prod_sum_type]
  rfl

/-- Reorder the positions by block. The episode factors with the same
permutation of the answers, even when labels occur repeatedly. -/
theorem episode_sumAlong (e : Fin a ⊕ Fin b ≃ Fin n)
    (Q : Routing (Fin a) p) (S : Routing (Fin b) p) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    {k j h : ℕ} (w : Fin j ⊕ Fin h ≃ Fin k)
    (l : Fin k → Fin n) (f : Fin j → Fin a) (g : Fin h → Fin b)
    (left : ∀ i, l (w (.inl i)) = e (.inl (f i)))
    (right : ∀ i, l (w (.inr i)) = e (.inr (g i))) (x : Fin k → Bool) :
    HiddenLaw.episode (Routing.sumAlong e Q S) (law m lo hi).mass l x =
      HiddenLaw.episode Q (law (fun i ↦ m (e (.inl i))) (fun _ ↦ lo _) (fun _ ↦ hi _)).mass
        f (fun i ↦ x (w (.inl i))) *
      HiddenLaw.episode S (law (fun i ↦ m (e (.inr i))) (fun _ ↦ lo _) (fun _ ↦ hi _)).mass
        g (fun i ↦ x (w (.inr i))) := by
  let E := (e.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  simp only [HiddenLaw.episode, Execution.listReturns_eq_prod, ENNReal.toReal_prod,
    Execution.root_mass]
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv E _ _ fun s ↦ ?_
  rw [law_mass_sumAlong e, ← w.prod_comp, Fintype.prod_sum_type, mul_mul_mul_comm]
  have h := Routing.sumAlong_reward e Q S (sign ∘ s)
  have h₁ (i) : mean (Routing.sumAlong e Q S).channel s (e (.inl i)) =
      mean Q.channel (E s).1 i := h.1 i
  have h₂ (i) : mean (Routing.sumAlong e Q S).channel s (e (.inr i)) =
      mean S.channel (E s).2 i := h.2 i
  simp only [left, right, h₁, h₂]
  rfl

private theorem restrict_allowed {j k t r : ℕ} {l : Fin k → Fin n}
    (ok : Allowed l t r) (f : Fin j → Fin a) (u : Fin j → Fin k) (inj : Function.Injective u)
    (v : Fin a → Fin n) (eq : ∀ i, l (u i) = v (f i)) : Allowed f t r := by
  refine ⟨le_trans (by simpa using Fintype.card_le_of_injective u inj) ok.1, fun i ↦ ?_⟩
  refine (card_le_card_of_injOn u ?_ inj.injOn).trans (ok.2 (v i))
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, (eq z).trans (congrArg v (mem_filter.mp hz).2)⟩

/-- A list splits into two sublists at the same caps. -/
theorem split_allowed (e : Fin a ⊕ Fin b ≃ Fin n) {k t r : ℕ}
    (l : Fin k → Fin n) (ok : Allowed l t r) :
    ∃ (j h : ℕ) (w : Fin j ⊕ Fin h ≃ Fin k) (f : Fin j → Fin a) (g : Fin h → Fin b),
      (∀ i, l (w (.inl i)) = e (.inl (f i))) ∧ (∀ i, l (w (.inr i)) = e (.inr (g i))) ∧
      Allowed f t r ∧ Allowed g t r := by
  classical
  let P (z : Fin k) := ∃ i, l z = e (.inl i)
  let L := (Fintype.equivFin {z // P z}).symm
  let H := (Fintype.equivFin {z // ¬ P z}).symm
  let w := (L.sumCongr H).trans (Equiv.sumCompl P)
  have left (i) : ∃ x, l (w (.inl i)) = e (.inl x) := (L i).property
  have right (i) : ∃ x, l (w (.inr i)) = e (.inr x) := by
    obtain ⟨x, hx⟩ := e.surjective (l (w (.inr i)))
    cases x with
    | inl y => exact ((H i).property ⟨y, hx.symm⟩).elim
    | inr y => exact ⟨y, hx.symm⟩
  choose f hf using left
  choose g hg using right
  exact ⟨_, _, w, f, g, hf, hg,
    restrict_allowed ok f _ (w.injective.comp Sum.inl_injective) (fun i ↦ e (.inl i)) hf,
    restrict_allowed ok g _ (w.injective.comp Sum.inr_injective) (fun i ↦ e (.inr i)) hg⟩

/-- Joining independent blocks preserves agreement at the original budgets. -/
theorem LawAgree.sumAlong (e : Fin a ⊕ Fin b ≃ Fin n) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) {t r : ℕ}
    {Q R : Routing (Fin a) p} {S T : Routing (Fin b) p}
    (left : LawAgree Q R (fun i ↦ m (e (.inl i))) (fun _ ↦ lo _) (fun _ ↦ hi _) t r)
    (right : LawAgree S T (fun i ↦ m (e (.inr i))) (fun _ ↦ lo _) (fun _ ↦ hi _) t r) :
    LawAgree (Routing.sumAlong e Q S) (Routing.sumAlong e R T) m lo hi t r := by
  intro k l ok x
  obtain ⟨j, h, w, f, g, hf, hg, okf, okg⟩ := split_allowed e l ok
  rw [episode_sumAlong e Q S m lo hi w l f g hf hg, episode_sumAlong e R T m lo hi w l f g hf hg,
    left f okf, right g okg]

end PolicyIdentification.Hetero
