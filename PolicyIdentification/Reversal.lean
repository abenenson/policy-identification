module

public import PolicyIdentification.Boundary
public import PolicyIdentification.Policy

/-!
# Triangle orientation, a distinguishing quartet, and strict reversals for both decision rules
-/

@[expose] public section
namespace PolicyIdentification

open Matrix Finset
open scoped BigOperators

namespace Triangle
variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]
variable (u : Fin 3 ⊕ κ ≃ ι) {a p : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) (hp : p < 1)
local notation "Q[" b "]" => route u ha hap hp b
local notation "i₀" => u (Sum.inl 0)
local notation "i₁" => u (Sum.inl 1)

private theorem active_column (b : Bool) (x y : Fin 3) :
    Q[b].channel (u (.inl x)) (u (.inl y)) =
      reward a b (fun k ↦ if k = y then 1 else 0) x := by
  have h := active_reward u ha hap hp b (Pi.single (u (.inl y)) 1) x
  rw [mulVec_single_one] at h
  convert h using 2
  congr 1
  funext k
  by_cases hk : k = y <;> simp [hk, Pi.single_eq_of_ne]

/-- From player 1, the forward triangle takes two copies to reach 0. The reverse
triangle takes one. Both values are derived from the replaced program. -/
theorem triangle_hit (b : Bool) : Q[b].hit i₁ i₀ = if b then a else a^2 := by
  have h := congrArg (fun M : Matrix ι ι ℝ ↦ M i₁ i₀) Q[b].channel_eq_hit_mul_diag
  simp only [Matrix.mul_diagonal] at h
  rw [active_column, active_column] at h
  have hd : 0 < 1 + a + a^2 := by positivity
  cases b <;> norm_num [reward, next, show (0-1 : Fin 3) = 2 by decide,
    show (2+1 : Fin 3) = 0 by decide, show (2-1 : Fin 3) = 1 by decide] at h ⊢ <;>
    field_simp [hd.ne'] at h <;> linarith

variable [Fintype κ] [DecidableEq κ]

/-- Every cost strictly between a² and a gives opposite strict causal choices
under the same observations whenever either budget is below the cutoff. -/
theorem reversal {t r : ℕ} (low : t ≤ 3 ∨ r ≤ 2) {c : ℝ} (hl : a^2 < c) (hu : c < a) :
    Agree Q[false].channel Q[true].channel t r ∧
      Q[false].causalValue i₀ i₁ true c < Q[false].causalValue i₀ i₁ false c ∧
      Q[true].causalValue i₀ i₁ false c < Q[true].causalValue i₀ i₁ true c := by
  refine ⟨agree u ha hap hp low, ?_, ?_⟩
  · have h := Q[false].causal_gain i₀ i₁ c
    simp only [triangle_hit, Bool.false_eq_true, ↓reduceIte] at h
    linarith
  · have h := Q[true].causal_gain i₀ i₁ c
    simp only [triangle_hit, ↓reduceIte] at h
    linarith

omit [DecidableEq κ]

omit [Fintype κ] in
private theorem active_isolated_column (b : Bool) (w : Fin 3) (z : κ) :
    Q[b].channel (u (.inl w)) (u (.inr z)) = 0 := by
  have h := active_reward u ha hap hp b (Pi.single (u (.inr z)) 1) w
  rw [mulVec_single_one] at h
  simpa [reward, Pi.single_eq_of_ne] using h

private theorem active_gram (b : Bool) (x y : Fin 3) :
    probeGram Q[b].channel (u (.inl x)) (u (.inl y)) =
      ∑ z : Fin 3, reward a b (fun k ↦ if k = z then 1 else 0) x *
        reward a b (fun k ↦ if k = z then 1 else 0) y := by

  simp only [probeGram, Matrix.mul_apply, transpose_apply]
  rw [← u.sum_comp, Fintype.sum_sum_type]
  simp [active_column, active_isolated_column]

/-- Exact example for the conditional decision rule at copying rate one half. -/
theorem half_evidential_gain (hb : (1/2 : ℝ) ≤ p) (b : Bool) (cost : ℝ) :
    let Q := route u (a := 1/2) (by norm_num) hb hp b
    Q.evidentialValue i₀ i₁ true cost - Q.evidentialValue i₀ i₁ false cost =
      (if b then 4/7 else 3/7) - cost := by
  dsimp only
  rw [Routing.evidential_gain, triangle_hit, active_gram, active_gram]
  cases b <;> simp (config := { decide := true }) [Fin.sum_univ_three, reward, next] <;> norm_num

private theorem quartet_formula (b : Bool) :
    moment Q[b].channel ![i₀,i₀,i₀,i₁] =
      let v := fun z x ↦ reward a b (fun k ↦ if k = z then 1 else 0) x
      3 * (∑ z, v z 0 * v z 0) * (∑ z, v z 0 * v z 1) -
        2 * ∑ z, v z 0 ^ 3 * v z 1 := by
  let v (z x : Fin 3) := reward a b (fun k ↦ if k = z then 1 else 0) x
  have ht : fourth Q[b].channel i₀ i₀ i₀ i₁ = ∑ z, (v z 0)^3 * v z 1 := by
    unfold fourth
    rw [← u.sum_comp, Fintype.sum_sum_type]
    simp [v, active_column, active_isolated_column, pow_succ]
  simp only [moment, Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.prod_empty, Finset.univ_eq_empty, mul_one, ← mul_assoc]
  rw [mean_four, active_gram, active_gram, ht]
  dsimp only [v]
  ring

/-- The single four-run list (0,0,0,1) separates the two orientations at every
positive copying rate below one. Its signed product has the displayed forward-minus-reverse gap. -/
theorem quartet_gap :
    moment Q[false].channel ![i₀,i₀,i₀,i₁] - moment Q[true].channel ![i₀,i₀,i₀,i₁] =
      2*a*(1-a)^3*(1+a)/(1+a+a^2)^3 := by
  rw [quartet_formula, quartet_formula]
  simp (config := { decide := true }) only [Fin.sum_univ_three, reward, next,
    ↓reduceIte, Fin.reduceAdd, Fin.reduceSub, Fin.isValue]
  field_simp
  ring

/-- The quartet distinguishes the orientations by its observable answer law. -/
theorem quartet_distinguishes (ha' : 0 < a) :
    ∃ bits : Fin 4 → Bool, jointMass Q[false].channel ![i₀,i₀,i₀,i₁] bits ≠
      jointMass Q[true].channel ![i₀,i₀,i₀,i₁] bits := by
  by_contra! h
  have gap := quartet_gap u ha hap hp
  simp only [moment_eq_signed_sum, h, sub_self] at gap
  have : 0 < 1 - a := sub_pos.mpr (hap.trans_lt hp)
  exact (ne_of_lt (by positivity)) gap

/-- Exact observable signed products at copying rate one half. -/
theorem half_quartet (hb : (1/2 : ℝ) ≤ p) (b : Bool) :
    let Q := route u (a := 1/2) (by norm_num) hb hp b
    moment Q.channel ![i₀,i₀,i₀,i₁] = if b then 86/343 else 2/7 := by
  dsimp only
  rw [quartet_formula]
  cases b <;> simp (config := { decide := true }) [Fin.sum_univ_three, reward, next] <;> norm_num

/-- At a positive copying rate the first stopping row spreads mass over several labels. -/
private theorem gram_diag_lt_one (ha' : 0 < a) : probeGram Q[false].channel i₀ i₀ < 1 := by
  have diag : probeGram Q[false].channel i₀ i₀ = (1 + a^2 + a^4)/(1+a+a^2)^2 := by
    rw [active_gram]
    simp (config := { decide := true }) [Fin.sum_univ_three, reward, next]
    field_simp
  rw [diag, div_lt_one (by positivity)]
  nlinarith [show 0 < 2*a*(1+a+a^2) by positivity]

variable [DecidableEq κ]

/-- A rational cost separates the evidential choices for every positive triangle rate. -/
theorem evidential_reversal (ha' : 0 < a) :
    ∃ c : ℚ,
      Q[false].evidentialValue i₀ i₁ true c < Q[false].evidentialValue i₀ i₁ false c ∧
      Q[true].evidentialValue i₀ i₁ false c < Q[true].evidentialValue i₀ i₁ true c := by
  have hg := Agree.gram_eq (agree u ha hap hp (t := 2) (r := 2) (Or.inr le_rfl)) le_rfl le_rfl
  let g := probeGram Q[false].channel i₀ i₀
  let k := probeGram Q[false].channel i₀ i₁
  have hd : 0 < 1 - g := sub_pos.mpr (gram_diag_lt_one u ha hap hp ha')
  have hr : 0 < a-a^2 := by nlinarith [mul_pos ha' (sub_pos.mpr (hap.trans_lt hp))]
  obtain ⟨c, hc, hc'⟩ := exists_rat_btwn
    (show a^2 + k - a^2*g < a + k - a*g by nlinarith [mul_pos hd hr])
  refine ⟨c, ?_, ?_⟩
  · have h := Q[false].evidential_gain i₀ i₁ c
    rw [triangle_hit] at h
    change _ - _ = a^2 + k - a^2*g - c at h
    linarith
  · have h := Q[true].evidential_gain i₀ i₁ c
    rw [triangle_hit, ← hg] at h
    change _ - _ = a + k - a*g - c at h
    linarith

omit [DecidableEq κ] in
/-- The two proposal-conditioned benefits for the oriented triangle. -/
theorem triangle_evidential_gain (b : Bool) (c : ℝ) :
    Q[b].evidentialValue i₀ i₁ true c - Q[b].evidentialValue i₀ i₁ false c =
      (if b then a*(1+2*a) else a*(1+2*a^2))/(1+a+a^2) - c := by
  rw [Routing.evidential_gain, triangle_hit, active_gram, active_gram]
  cases b <;> simp (config := { decide := true }) only [Fin.sum_univ_three, reward,
    next, ↓reduceIte, Fin.reduceAdd, Fin.reduceSub, Fin.isValue] <;> field_simp <;> ring

omit [DecidableEq κ] in
/-- One rational cost reverses both strict comparisons for every positive copying rate. -/
theorem joint_reversal (ha' : 0 < a) :
    ∃ c : ℚ, a^2 < (c : ℝ) ∧ (c : ℝ) < a ∧
      Q[false].evidentialValue i₀ i₁ true c < Q[false].evidentialValue i₀ i₁ false c ∧
      Q[true].evidentialValue i₀ i₁ false c < Q[true].evidentialValue i₀ i₁ true c := by
  let z := 1 + a + a^2
  have hz : 0 < z := by dsimp [z]; positivity
  have one : 0 < 1-a := sub_pos.mpr (hap.trans_lt hp)
  have left : a^2 < a*(1+2*a^2)/z := by
    rw [lt_div_iff₀ hz]
    dsimp [z]
    nlinarith [mul_pos (mul_pos ha' one) (show 0 < 1+a^2 by positivity)]
  have mid : a*(1+2*a^2)/z < a := by
    rw [div_lt_iff₀ hz]
    dsimp [z]
    nlinarith [mul_pos (sq_pos_of_pos ha') one]
  have right : a < a*(1+2*a)/z := by
    rw [lt_div_iff₀ hz]
    dsimp [z]
    nlinarith [mul_pos (sq_pos_of_pos ha') one]
  obtain ⟨c, hc, hc'⟩ := exists_rat_btwn mid
  refine ⟨c, left.trans hc, hc', ?_, ?_⟩
  · have h := triangle_evidential_gain u ha hap hp false c
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    dsimp [z] at hc
    linarith
  · have h := triangle_evidential_gain u ha hap hp true c
    simp only [↓reduceIte] at h
    dsimp [z] at right
    linarith

/-- At copying rate one half, one rational cost reverses both decision comparisons. -/
theorem half_joint_reversal (hb : (1/2 : ℝ) ≤ p) :
    let Q := route u (a := 1/2) (by norm_num) hb hp
    let c : ℝ := 9/20
    ((Q false).causalValue i₀ i₁ true c < (Q false).causalValue i₀ i₁ false c ∧
      (Q true).causalValue i₀ i₁ false c < (Q true).causalValue i₀ i₁ true c) ∧
    ((Q false).evidentialValue i₀ i₁ true c < (Q false).evidentialValue i₀ i₁ false c ∧
      (Q true).evidentialValue i₀ i₁ false c < (Q true).evidentialValue i₀ i₁ true c) := by
  obtain ⟨_, hf, hr⟩ := reversal u (a := 1/2) (by norm_num) hb hp (t := 2) (r := 2)
    (Or.inr le_rfl) (c := 9/20) (by norm_num) (by norm_num)
  refine ⟨⟨hf, hr⟩, ?_, ?_⟩
  · have he := half_evidential_gain u hp hb false (9/20)
    norm_num at he
    linarith
  · have he := half_evidential_gain u hp hb true (9/20)
    norm_num at he
    linarith

end Triangle

end PolicyIdentification
