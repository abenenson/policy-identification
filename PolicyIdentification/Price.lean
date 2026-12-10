module

public import PolicyIdentification.TwoPlayers
public import PolicyIdentification.Reachability

/-! # The largest off-diagonal evidential benefit -/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Execution

open Finset Matrix
open scoped BigOperators

variable {n : ℕ} {p : ℝ}

/-- The two-player extremal price bounds every off-diagonal evidential gain,
irrespective of network size. -/
theorem evidential_ceiling (Q : Routing (Fin n) p) (hp : 0 < p) {i j : Fin n}
    (ij : i ≠ j) (c : ℝ) :
    evidential Q i j true c - evidential Q i j false c ≤ 2*p/(1+p)-c := by
  classical
  let h := Q.hit j i
  let K (l : Fin n) := Q.channel j l - h*Q.channel i l
  let f := Q.channel *ᵥ K
  have hn : 0 ≤ h := (Q.replace i).channel_nonneg ..
  have hb : h ≤ p := hit_le_budget Q hp ij.symm
  have sub := Q.subcritical
  have kn (l) : 0 ≤ K l := sub_nonneg.mpr (Q.hit_mul_channel_le j i l)
  have total : ∑ l, K l = 1-h := by simp [K,sum_sub_distrib,← mul_sum,Q.row_sum_channel]
  have ki : K i = 0 := by
    have eq := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j i) Q.channel_eq_hit_mul_diag
    simpa [K,h,Matrix.mul_diagonal] using sub_eq_zero.mpr eq
  have kj : 1-p ≤ K j := by
    have eq := Q.replace_command i j (Pi.single j 1) 0
    have upd : Function.update (Pi.single j 1 : Fin n → ℝ) i 0 = Pi.single j 1 := by
      ext l; by_cases ll : l=i <;> simp [ll,ij,Function.update_of_ne]
    rw [upd,mulVec_single_one,mulVec_single_one] at eq
    have entry := (Q.replace i).channel_entry j j
    have nn := sum_nonneg (s := univ) (fun l _ ↦
      mul_nonneg ((Q.replace i).nonneg j l) ((Q.replace i).channel_nonneg l j))
    simp only [ite_true,Routing.stop] at entry
    change (Q.replace i).channel j j = Q.channel j j + h*(0-Q.channel i j) at eq
    dsimp only [K]
    linarith [(Q.replace i).budget j]
  have other (l : Fin n) (lj : l ≠ j) : K l ≤ p-h := by
    have le := single_le_sum (s := univ.erase j) (f := K) (fun x _ ↦ kn x)
      (mem_erase.mpr ⟨lj,mem_univ l⟩)
    rw [sum_erase_eq_sub (mem_univ j),total] at le
    linarith
  have nonnegative (l) : 0 ≤ f l := by
    change 0 ≤ ∑ x, Q.channel l x * K x
    exact sum_nonneg fun x _ ↦ mul_nonneg (Q.channel_nonneg l x) (kn x)
  have step (l) : f l = Q.stop l*K l + ∑ k, Q.weight l k * f k := by
    change (Q.channel *ᵥ K) l = _
    conv_lhs => rw [Q.channel_eq,add_mulVec, ← mulVec_mulVec,Pi.add_apply,mulVec_diagonal]
    rfl
  have fj : f j = ∑ l, K l*K l + h*f i := by
    change (∑ l, Q.channel j l*K l) = _ + h*(∑ l, Q.channel i l*K l)
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by dsimp [K]; ring
  have squares : ∑ l, K l*K l ≤ (1-h)^2 := by
    rw [← total,pow_two,mul_sum]
    exact sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
      (single_le_sum (fun l _ ↦ kn l) (mem_univ l)) (kn l)
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨u,_,largest⟩ := exists_max_image univ f univ_nonempty
  have bound (l) : f l ≤ Q.stop l*K l + (∑ k, Q.weight l k)*f u := by
    calc
      _ = _ := step l
      _ ≤ _ := by rw [sum_mul]; exact add_le_add_right (sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (largest k (mem_univ k)) (Q.nonneg l k)) _
  have maxle : f u ≤ max (f j) (p-h) := by
    by_cases eq : u=j
    · rw [eq]; exact le_max_left ..
    · apply le_trans _ (le_max_right ..)
      have le := bound u
      have stop := Q.stop_pos u
      have frac : (∑ k, Q.weight u k) = 1-Q.stop u := by simp [Routing.stop]
      rw [frac] at le
      have ku : f u ≤ K u := by
        by_contra! gt
        nlinarith [mul_pos stop (sub_pos.mpr gt)]
      exact ku.trans (other u eq)
  have fi : f i ≤ p*max (f j) (p-h) := by
    have le := bound i
    rw [ki,mul_zero,zero_add] at le
    exact le.trans ((mul_le_mul_of_nonneg_right (Q.budget i) (nonnegative u)).trans
      (mul_le_mul_of_nonneg_left maxle hp.le))
  have premium : probeGram Q.channel i j - h*probeGram Q.channel i i = f i := by
    simp only [probeGram,Matrix.mul_apply,transpose_apply,mul_sum,← sum_sub_distrib]
    change _ = ∑ l, Q.channel i l * K l
    exact sum_congr rfl fun l _ ↦ by dsimp [K]; ring
  rw [evidential_eq,evidential_eq,Routing.evidential_gain]
  change h+_-h*_-c ≤ _
  rw [add_sub_assoc,premium,sub_le_sub_iff_right]
  apply (le_div_iff₀ (by linarith : 0 < 1+p)).mpr
  rcases le_total (f j) (p-h) with low|high
  · rw [max_eq_right low] at fi
    have bh : h+f i ≤ p := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr sub.le)]
    nlinarith [mul_nonneg (sub_nonneg.mpr bh) (show 0 ≤ 1+p by linarith),
      mul_nonneg hp.le (sub_nonneg.mpr sub.le)]
  · rw [max_eq_left high,fj] at fi
    have eff : (1-p*h)*(h+f i) ≤ p+h-2*p*h := by
      nlinarith [mul_le_mul_of_nonneg_left squares hp.le]
    have pos : 0 < 1-p*h := by
      nlinarith [mul_le_mul_of_nonneg_left hb hp.le, mul_pos (sub_pos.mpr sub) (show 0 < 1+p by linarith)]
    have cancel := mul_le_mul_of_nonneg_right eff (show 0 ≤ 1+p by linarith)
    by_contra! gt
    nlinarith [mul_pos pos (sub_pos.mpr gt),mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (1-p))]

/-- A pair copying each other at the whole budget attains the ceiling, with
any remaining labels isolated. -/
theorem evidential_ceiling_attained {i j : Fin n} (ij : i ≠ j) (hp : 0 < p) (hp' : p < 1) :
    ∃ Q : Routing (Fin n) p, ∀ c, evidential Q i j true c - evidential Q i j false c =
      2*p/(1+p)-c := by
  let W (u v : Fin n) : ℝ := if u=i then (if v=j then p else 0) else
    if u=j then (if v=i then p else 0) else 0
  let Q : Routing (Fin n) p := {
    weight := W
    loopless := fun k ↦ by by_cases ki : k=i <;> by_cases kj : k=j <;> simp_all [W]
    nonneg := fun k l ↦ by dsimp [W]; split_ifs <;> positivity
    budget := fun k ↦ by by_cases ki : k=i <;> by_cases kj : k=j <;> simp_all [W,hp.le]
    subcritical := hp' }
  have rowJ (l) : Q.channel j l = (if j=l then 1-p else 0)+p*Q.channel i l := by
    simpa [Q,W,ij.symm,Routing.stop,ite_mul] using Q.channel_entry j l
  have rowI (l) : Q.channel i l = (if i=l then 1-p else 0)+p*Q.channel j l := by
    simpa [Q,W,Routing.stop,ite_mul] using Q.channel_entry i l
  have hit : Q.hit j i = p := by
    have eq := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j i) Q.channel_eq_hit_mul_diag
    rw [Matrix.mul_diagonal, rowJ,ite_eq_right ij.symm,zero_add] at eq
    exact (mul_right_cancel₀ (Q.channel_diag_pos i).ne' eq).symm
  have bij : Q.channel i j = p/(1+p) := by
    have a := rowI j
    have b := rowJ j
    rw [ite_eq_right ij,zero_add] at a
    simp only [ite_true] at b
    apply (eq_div_iff (by linarith : 1+p ≠ 0)).mpr
    apply mul_left_cancel₀ (show 1-p ≠ 0 by linarith)
    linear_combination a + p*b
  refine ⟨Q,fun c ↦ ?_⟩
  rw [evidential_eq,evidential_eq,Routing.evidential_gain,hit]
  have premium : probeGram Q.channel i j - p*probeGram Q.channel i i =
      Q.channel i j*(1-p) := by
    simp only [probeGram,Matrix.mul_apply,transpose_apply,mul_sum, ← sum_sub_distrib]
    have eq (l) : Q.channel i l * Q.channel j l - p*(Q.channel i l*Q.channel i l) =
        if j=l then Q.channel i l*(1-p) else 0 := by
      rw [rowJ]; split <;> ring
    simp [eq]
  rw [add_sub_assoc,premium,bij]
  field_simp [show 1+p ≠ 0 by linarith]
  ring

/-- Price-by-price causal budgets, including ties at the ceiling and the free command. -/
theorem causal_budget_at_price (hp : 0 < p) (hp' : p < 1) {i j : Fin n} (ij : i ≠ j)
    (c : ℝ) (t r : ℕ) :
    (∀ Q R : Routing (Fin n) p, RunAgree Q R t r →
      (causal Q i j false c < causal Q i j true c ↔ causal R i j false c < causal R i j true c)) ↔
    if c < 0 ∨ p ≤ c then True else
    if c = 0 ∨ n = 2 then 2 ≤ t ∧ 2 ≤ r else 4 ≤ t ∧ 3 ≤ r := by
  have gain (Q : Routing (Fin n) p) : causal Q i j false c < causal Q i j true c ↔ c < Q.hit j i := by
    rw [← sub_pos,causal_eq,causal_eq,Routing.causal_gain,sub_pos]
  split
  · rename_i outside
    simp only [iff_true,gain]
    intro Q R _
    rcases outside with neg|high
    · exact iff_of_true (neg.trans_le ((Q.replace i).channel_nonneg ..))
        (neg.trans_le ((R.replace i).channel_nonneg ..))
    · exact iff_of_false ((hit_le_budget Q hp ij.symm).trans high).not_gt
        ((hit_le_budget R hp ij.symm).trans high).not_gt
  · rename_i inside
    push Not at inside
    by_cases free : c=0
    · subst c
      simpa using free_causal_choice_iff ij hp hp' t r
    by_cases two : n=2
    · subst n
      simpa using TwoPlayers.fixed_causal_choice_iff ij hp' inside.1 inside.2 t r
    have hn : 1 < n := by simpa using Fintype.one_lt_card_iff.mpr ⟨i,j,ij⟩
    simpa [free,two] using fixed_causal_choice_iff (by omega) hp' ij
      (lt_of_le_of_ne inside.1 (Ne.symm free)) inside.2 t r

/-- Evidential budgets below the reverse triangle threshold, at the global ceiling
and above, and at every price for two players. -/
theorem evidential_budget_at_price (hp : 0 < p) (hp' : p < 1) {i j : Fin n} (ij : i ≠ j)
    (c : ℝ) (range : n=2 ∨ c < p*(1+2*p)/(1+p+p^2) ∨ 2*p/(1+p) ≤ c) (t r : ℕ) :
    (∀ Q R : Routing (Fin n) p, RunAgree Q R t r →
      (evidential Q i j false c < evidential Q i j true c ↔
        evidential R i j false c < evidential R i j true c)) ↔
    if c < 0 ∨ 2*p/(1+p) ≤ c then True else
    if c = 0 then 2 ≤ t ∧ 1 ≤ r else
    if n = 2 then 2 ≤ t ∧ 2 ≤ r else 4 ≤ t ∧ 3 ≤ r := by
  split
  · rename_i outside
    simp only [iff_true]
    intro Q R _
    rcases outside with neg|high
    · have pays (W : Routing (Fin n) p) : evidential W i j false c < evidential W i j true c := by
        simp only [evidential_eq]
        have prem := W.causal_gain_le_evidential_gain i j c
        rw [Routing.causal_gain] at prem
        have nonneg : 0 ≤ W.hit j i := (W.replace i).channel_nonneg j i
        linarith
      exact iff_of_true (pays Q) (pays R)
    · exact iff_of_false (by linarith [evidential_ceiling Q hp ij c])
        (by linarith [evidential_ceiling R hp ij c])
  · rename_i inside
    push Not at inside
    by_cases free : c=0
    · subst c
      simpa using free_evidential_choice_iff ij hp hp' t r
    have pos := lt_of_le_of_ne inside.1 (Ne.symm free)
    by_cases two : n=2
    · subst n
      simpa [free] using TwoPlayers.fixed_evidential_choice_iff ij hp hp' pos inside.2 t r
    have hn : 1 < n := by simpa using Fintype.one_lt_card_iff.mpr ⟨i,j,ij⟩
    have tri := (range.resolve_left two).resolve_right inside.2.not_ge
    simpa [free,two] using fixed_evidential_choice_iff (by omega) hp hp' ij pos tri t r

end PolicyIdentification.Execution
