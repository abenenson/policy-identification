module

public import PolicyIdentification.TwoRoots

/-! # How many occupied installations can guarantee identification?

The upper bound at small row budgets is `HiddenLaw.all_but_one_recovery`.
For any prescribed set of at most n−2 installations, even their conditional
laws at every root list admit distinct routings at each positive budget.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.HiddenLaw

open Finset Matrix
open scoped BigOperators

variable {n k : ℕ} {p : ℝ}

/-- Only label zero can call. Its weights at the remaining labels are w. -/
private noncomputable def star (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (budget : ∑ j, w j ≤ p)
    (hp : p < 1) : Routing (Fin (n+1)) p where
  weight i j := if i=0 then Fin.cases 0 w j else 0
  nonneg i j := by split <;> first | exact le_rfl | exact Fin.cases (by simp) (fun j ↦ hw j) j
  loopless i := by split <;> simp_all
  budget i := by
    by_cases hi : i=0
    · simpa [hi,Fin.sum_univ_succ] using budget
    · simpa [hi] using (sum_nonneg (fun j _ ↦ hw j)).trans budget
  subcritical := hp

private theorem star_mean (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (budget : ∑ j, w j ≤ p)
    (hp : p < 1) (s : Fin (n+1) → Bool) :
    let Q := star w hw budget hp
    mean Q.channel s = Fin.cases
      (sign (s 0) + ∑ j, w j*(sign (s j.succ)-sign (s 0))) (fun j ↦ sign (s j.succ)) := by
  intro Q
  have step (i : Fin (n+1)) : mean Q.channel s i = Q.stop i*sign (s i) +
      ∑ j, Q.weight i j*mean Q.channel s j := by
    change (Q.channel *ᵥ (sign ∘ s)) i = _
    conv_lhs => rw [Q.channel_eq,add_mulVec,← mulVec_mulVec,Pi.add_apply,mulVec_diagonal]
    rfl
  have isolated (j : Fin n) : mean Q.channel s j.succ = sign (s j.succ) := by
    rw [step]
    simp [Q,star,Routing.stop]
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [step]
    simp only [Fin.sum_univ_succ,isolated]
    simp [Q,star,Routing.stop,Fin.sum_univ_succ,mul_sub,sum_sub_distrib,←sum_mul]
    ring
  · exact isolated j

/-- At most n−2 prescribed installations cannot identify the routing, even at a
fixed positive budget and with exact conditional observations of every finite list. -/
theorem insufficient_installations (short : k+1 < n) (hp : 0 < p) (hp' : p < 1)
    (installs : Fin k → Fin n → Bool) :
    ∃ Q R : Routing (Fin n) p, Q.weight ≠ R.weight ∧
      ∀ v (m : ℕ) (labels : Fin m → Fin n) bits,
        (Execution.listReturns (Execution.profile Q (installs v)) labels bits).toReal =
        (Execution.listReturns (Execution.profile R (installs v)) labels bits).toReal := by
  cases n with
  | zero => omega
  | succ n =>
    let row (j : Fin n) (v : Fin k) := sign (installs v j.succ) - sign (installs v 0)
    have dep : ¬ LinearIndependent ℝ row := by
      intro ind
      have card := ind.fintype_card_le_finrank
      simp only [Fintype.card_fin,Module.finrank_pi] at card
      omega
    obtain ⟨u,relation,j,uj⟩ := Fintype.not_linearIndependent_iff.mp dep
    let total := ∑ j, |u j|
    have ht : 0 ≤ total := sum_nonneg fun _ _ ↦ abs_nonneg _
    let scale := p/(1+total)
    have hs : 0 < scale := div_pos hp (by positivity)
    let w (j : Fin n) := scale * max (u j) 0
    let z (j : Fin n) := scale * max (-u j) 0
    have wpos (j) : 0 ≤ w j := mul_nonneg hs.le (le_max_right ..)
    have zpos (j) : 0 ≤ z j := mul_nonneg hs.le (le_max_right ..)
    have bound (f : Fin n → ℝ) (le : ∀ j, f j ≤ scale*|u j|) : ∑ j, f j ≤ p := by
      calc
        _ ≤ ∑ j, scale*|u j| := sum_le_sum (fun j _ ↦ le j)
        _ = scale*total := (mul_sum ..).symm
        _ ≤ scale*(1+total) := mul_le_mul_of_nonneg_left (by linarith) hs.le
        _ = p := div_mul_cancel₀ _ (by positivity)
    have wb := bound w (fun j ↦ mul_le_mul_of_nonneg_left
      (max_le (le_abs_self _) (abs_nonneg _)) hs.le)
    have zb := bound z (fun j ↦ mul_le_mul_of_nonneg_left
      (max_le (neg_le_abs _) (abs_nonneg _)) hs.le)
    have diff (j) : w j-z j = scale*u j := by
      dsimp [w,z]
      rw [←mul_sub]
      congr 1
      rcases le_total (u j) 0 with h|h <;> simp [h]
    let Q := star w wpos wb hp'
    let R := star z zpos zb hp'
    refine ⟨Q,R,?_,?_⟩
    · intro eq
      have same := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ ↦ M 0 j.succ) eq
      have wz : w j = z j := by simpa [Q,R,star] using same
      have := diff j
      rw [wz,sub_self] at this
      exact (mul_ne_zero hs.ne' uj) this.symm
    · intro v m labels bits
      have vanishes := congrFun relation v
      have lin : ∑ j, u j * row j v = 0 := by simpa using vanishes
      have dot : ∑ j, w j*row j v = ∑ j, z j*row j v := by
        apply sub_eq_zero.mp
        rw [←sum_sub_distrib]
        simp_rw [←sub_mul,diff,mul_assoc,←mul_sum,lin,mul_zero]
      have same : mean Q.channel (installs v) = mean R.channel (installs v) := by
        rw [star_mean w wpos wb hp',star_mean z zpos zb hp']
        dsimp only [row] at dot
        rw [dot]
      simp only [Execution.listReturns_eq_prod,ENNReal.toReal_prod,Execution.root_mass,same]

end PolicyIdentification.HiddenLaw
