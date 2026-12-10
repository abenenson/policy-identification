module

public import PolicyIdentification.Command

/-! # Directed reachability from two passive runs -/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Execution

open Matrix Finset
open scoped BigOperators

variable {n : ℕ} {p : ℝ}
local notation "Net" => Routing (Fin n) p

private theorem hit_positive (Q : Net) (j i : Fin n) :
    0 < Q.channel j i ↔ 0 < Q.hit j i := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j i) Q.channel_eq_hit_mul_diag
  change Q.channel j i = _ at h
  rw [Matrix.mul_diagonal] at h
  rw [h, mul_pos_iff_of_pos_right (Q.channel_diag_pos i)]

/-- For a set closed under the first routing, the indicator of the set is fixed
by the orthogonal change of coordinates to the second routing. -/
private theorem closed_indicator (Q R : Net) (hg : probeGram R.channel = probeGram Q.channel)
    (s : Finset (Fin n)) (closed : ∀ i ∈ s, ∀ k ∉ s, Q.channel i k = 0) :
    let v : Fin n → ℝ := fun k ↦ if k ∈ s then 1 else 0
    R.channel *ᵥ v = Q.channel *ᵥ v := by
  classical
  intro v
  let O := R.channel⁻¹ * Q.channel
  have orth : Oᵀ * O = 1 := mul_eq_one_comm.mp (orthogonal_of_gram R.channel_unit hg)
  have back : R.channel * O = Q.channel := Matrix.mul_nonsing_inv_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp R.channel_unit)
  have one : O *ᵥ (1 : Fin n → ℝ) = 1 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr R.channel_unit
    rw [mulVec_mulVec, back,Q.channel_mul_one,R.channel_mul_one]
  have cross (i) (hi : i ∈ s) (k) (hk : k ∉ s) : O i k ≤ 0 := by
    change (∑ l, R.channel⁻¹ i l * Q.channel l k) ≤ 0
    apply sum_nonpos
    intro l _
    by_cases eq : i = l
    · subst l; simp [closed i hi k hk]
    · have h := R.inverse_entry i l
      rw [Matrix.one_apply_ne eq,zero_sub] at h
      have nonpos : R.channel⁻¹ i l ≤ 0 := by
        by_contra! pos
        linarith [mul_pos (R.stop_pos i) pos, R.nonneg i l]
      exact mul_nonpos_of_nonpos_of_nonneg nonpos (Q.channel_nonneg ..)
  have inside (i) (hi : i ∈ s) : 1 ≤ (O *ᵥ v) i := by
    have neg : (O *ᵥ (1-v)) i ≤ 0 := by
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.one_apply]
      apply sum_nonpos
      intro k _
      by_cases hk : k ∈ s
      · simp [v,hk]
      · simpa [v,hk] using cross i hi k hk
    rw [mulVec_sub,one] at neg
    simp only [Pi.sub_apply, Pi.one_apply] at neg
    linarith
  have norm := dotProduct_transpose_mulVec O v (O *ᵥ v)
  rw [mulVec_mulVec,orth,one_mulVec] at norm
  let z := O *ᵥ v
  have nonneg (i) : 0 ≤ z i*z i - v i*v i := by
    by_cases hi : i ∈ s
    · have h : 1 ≤ z i := inside i hi
      simp [v,hi]; nlinarith
    · simp [v,hi,mul_self_nonneg]
  have total : ∑ i, (z i*z i - v i*v i) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact norm.symm
  have same : z = v := by
    funext i
    have h := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ nonneg i)).mp total i (mem_univ i)
    by_cases hi : i ∈ s
    · have le : 1 ≤ z i := inside i hi
      simp [v,hi] at h ⊢
      nlinarith
    · simp [v,hi] at h ⊢
      exact h
  calc
    R.channel *ᵥ v = R.channel *ᵥ z := congrArg (R.channel *ᵥ ·) same.symm
    _ = Q.channel *ᵥ v := by rw [show z = O *ᵥ v from rfl,mulVec_mulVec,back]

private theorem support_subset (Q R : Net) (hg : probeGram R.channel = probeGram Q.channel)
    (j k : Fin n) (absent : ¬ 0 < Q.channel j k) : ¬ 0 < R.channel j k := by
  classical
  let s := univ.filter (fun i ↦ 0 < Q.channel j i)
  have mem (i) : i ∈ s ↔ 0 < Q.channel j i := by simp [s]
  have closed (i) (hi : i ∈ s) (l) (hl : l ∉ s) : Q.channel i l = 0 := by
    apply le_antisymm _ (Q.channel_nonneg ..)
    by_contra! pos
    exact hl ((mem l).mpr ((mul_pos ((hit_positive Q j i).mp ((mem i).mp hi)) pos).trans_le
      (Q.hit_mul_channel_le j i l)))
  let v : Fin n → ℝ := fun i ↦ if i ∈ s then 1 else 0
  have eq : R.channel *ᵥ v = Q.channel *ᵥ v := closed_indicator Q R hg s closed
  have qzero : (Q.channel *ᵥ (1-v)) j = 0 := by
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.one_apply]
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ s
    · simp [v,hi]
    · simp [closed j ((mem j).mpr (Q.channel_diag_pos j)) i hi]
  have rz : (R.channel *ᵥ (1-v)) j = 0 := by
    rw [mulVec_sub, R.channel_mul_one,eq, ← Q.channel_mul_one, ← mulVec_sub]; exact qzero
  have nn (i : Fin n) : 0 ≤ R.channel j i * ((1-v) i) := by
    by_cases hi : i ∈ s <;> simp [v,hi,R.channel_nonneg]
  simp only [Matrix.mulVec, dotProduct] at rz
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ nn i)).mp rz k (mem_univ _)
  simpa [v,show k ∉ s from fun h ↦ absent ((mem k).mp h)] using hz.le

/-- Even on arbitrarily many players, two runs, allowed to coincide, determine
every strict causal choice at zero cost. -/
theorem free_causal_choice (Q R : Net) {t r : ℕ} (ht : 2 ≤ t) (hr : 2 ≤ r)
    (data : RunAgree Q R t r) (i j : Fin n) :
    (causal Q i j false 0 < causal Q i j true 0 ↔ causal R i j false 0 < causal R i j true 0) := by
  have agree : Agree Q.channel R.channel t r := (runAgree_iff ..).mp data
  have g := agree.gram_eq ht hr
  have pos : 0 < Q.channel j i ↔ 0 < R.channel j i := by
    constructor
    · exact fun h ↦ by_contra fun h' ↦ support_subset R Q g j i h' h
    · exact fun h ↦ by_contra fun h' ↦ support_subset Q R g.symm j i h' h
  rw [← sub_pos, ← sub_pos (b := causal R ..), causal_eq, causal_eq, causal_eq, causal_eq,
    Routing.causal_gain,Routing.causal_gain, sub_zero,sub_zero]
  simpa only [hit_positive] using pos

private def arc {i j : Fin n} (ij : i ≠ j) (a : ℝ) (ha : 0 ≤ a) (hap : a ≤ p)
    (hp : p < 1) : Net where
  weight u v := if u = j then if v = i then a else 0 else 0
  nonneg _ _ := by split <;> simp [ha,apply_ite]
  loopless u := by by_cases h : u=j <;> simp [h,ij.symm]
  budget u := by by_cases h : u=j <;> simp [h,hap,ha.trans hap]
  subcritical := hp

private theorem arc_mean {i j : Fin n} (ij : i ≠ j) (a : ℝ) (ha : 0 ≤ a) (hap : a ≤ p)
    (hp : p < 1) (s : Fin n → Bool) (k : Fin n) :
    mean (arc ij a ha hap hp).channel s k =
      if k=j then (1-a)*sign (s j)+a*sign (s i) else sign (s k) := by
  let Q := arc ij a ha hap hp
  let v (k : Fin n) := if k=j then (1-a)*sign (s j)+a*sign (s i) else sign (s k)
  have h := Q.reward_unique (sign ∘ s) v (by
    funext k
    simp only [Pi.add_apply,mulVec_diagonal]
    change v k = Q.stop k * sign (s k) + ∑ l, Q.weight k l * v l
    by_cases eq : k=j <;> simp [Q,arc,Routing.stop,eq,ite_mul] <;> simp [v,eq,ij])
  exact congrFun h k

private noncomputable def mon (e : Fin n → ℕ) (s : Fin n → Bool) : ℝ :=
  ∏ k, sign (s k)^e k

private theorem arc_power {i j : Fin n} (ij : i ≠ j) (a : ℝ) (ha : 0 ≤ a) (hap : a ≤ p)
    (hp : p < 1) (e : Fin n → ℕ) (cap : e j ≤ 1) :
    powerMoment (arc ij a ha hap hp).channel e =
      (1-a)*(𝔼 s, mon e s)+a*(𝔼 s, mon e (Function.update s j (s i))) := by
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  apply expect_congr rfl
  intro s _
  simp only [mon, arc_mean]
  rw [← prod_erase_mul _ _ (mem_univ j), ← prod_erase_mul _ _ (mem_univ j),
    ← prod_erase_mul _ _ (mem_univ j)]
  have mid (k) (hk : k ∈ univ.erase j) : k ≠ j := (mem_erase.mp hk).1
  let oth := fun (k : Fin n) ↦ sign (s k)^e k
  have left : (∏ k ∈ univ.erase j,
      (if k=j then (1-a)*sign (s j)+a*sign (s i) else sign (s k))^e k) =
      ∏ k ∈ univ.erase j, oth k := prod_congr rfl fun k hk ↦ by simp [mid k hk,oth]
  have right : (∏ k ∈ univ.erase j, sign (Function.update s j (s i) k)^e k) =
      ∏ k ∈ univ.erase j, oth k := prod_congr rfl fun k hk ↦ by simp [mid k hk,oth]
  rw [left,right]
  rcases show e j=0 ∨ e j=1 by omega with h | h <;> simp [oth,h] <;> ring

private theorem arc_agree {i j : Fin n} (ij : i ≠ j) (a : ℝ) (ha : 0 ≤ a) (hap : a ≤ p)
    (hp : p < 1) {t r : ℕ} (low : t ≤ 1 ∨ r ≤ 1) :
    RunAgree (arc ij a ha hap hp) (arc ij.symm a ha hap hp) t r := by
  apply (runAgree_iff ..).mpr
  apply agree_of_powerMoments
  intro e tot rep
  have small (k) : e k ≤ 1 := by
    have h := single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _) (mem_univ k)
    rcases low with l|l <;> first | exact (h.trans tot).trans l | exact (rep k).trans l
  rw [arc_power ij a ha hap hp e (small j), arc_power ij.symm a ha hap hp e (small i)]
  congr 2
  let flip (s : Fin n → Bool) := s ∘ Equiv.swap i j
  have inv : Function.Involutive flip := by intro s; ext x; simp [flip]
  apply Fintype.expect_bijective flip inv.bijective
  intro s
  congr 1
  funext k
  by_cases ki : k=i <;> by_cases kj : k=j <;>
    simp [ki,kj,flip,ij,ij.symm,Equiv.swap_apply_of_ne_of_ne,Function.update_of_ne]

private theorem arc_hit {i j : Fin n} (ij : i ≠ j) (a : ℝ) (ha : 0 ≤ a) (hap : a ≤ p)
    (hp : p < 1) : (arc ij a ha hap hp).hit j i = a ∧ (arc ij.symm a ha hap hp).hit j i = 0 := by
  have root := ((arc ij a ha hap hp).replace i).channel_entry i i
  have h := ((arc ij a ha hap hp).replace i).channel_entry j i
  have rev := ((arc ij.symm a ha hap hp).replace i).channel_entry j i
  simp [arc,Routing.replace,Routing.stop,ij.symm,ite_mul] at h root rev
  constructor
  · unfold Routing.hit
    simpa [arc,Routing.replace,root] using h
  · exact rev

/-- For each off-diagonal intervention, even on many labels, zero-cost causal
choice has the smaller sharp cutoff (2,2). Positive interior prices require (4,3)
on three or more labels. -/
theorem free_causal_choice_iff {i j : Fin n} (ij : i ≠ j) (hp : 0 < p) (hp' : p < 1) (t r : ℕ) :
    (∀ Q R : Net, RunAgree Q R t r →
      (causal Q i j false 0 < causal Q i j true 0 ↔ causal R i j false 0 < causal R i j true 0)) ↔
      2 ≤ t ∧ 2 ≤ r := by
  constructor
  · intro all
    by_contra h
    have eq := all _ _ (arc_agree ij p hp.le le_rfl hp' (t := t) (r := r) (by omega))
    obtain ⟨yes,no⟩ := arc_hit ij p hp.le le_rfl hp'
    rw [← sub_pos, ← sub_pos (b := causal (arc ij.symm ..) ..), causal_eq, causal_eq,
      causal_eq, causal_eq, Routing.causal_gain,Routing.causal_gain,yes,no] at eq
    simp [hp] at eq
  · rintro ⟨ht,hr⟩ Q R data; exact free_causal_choice Q R ht hr data i j

private theorem free_evidential_gram (Q : Net) (i j : Fin n) :
    evidential Q i j false 0 < evidential Q i j true 0 ↔ 0 < probeGram Q.channel i j := by
  rw [← sub_pos,evidential_eq,evidential_eq,Routing.evidential_gain,sub_zero]
  have le (k) : Q.channel i k ≤ 1 := Q.row_sum_channel i ▸
    single_le_sum (f := Q.channel i) (fun k _ ↦ Q.channel_nonneg ..) (mem_univ k)
  have diag : probeGram Q.channel i i ≤ 1 := by
    apply le_trans (b := ∑ k, Q.channel i k) _ (Q.row_sum_channel i).le
    simp only [probeGram,Matrix.mul_apply,transpose_apply]
    exact sum_le_sum fun k _ ↦ mul_le_of_le_one_right (Q.channel_nonneg i k) (le k)
  have hpos := (Q.replace i).channel_nonneg j i
  change 0 ≤ Q.hit j i at hpos
  constructor
  · intro h
    by_cases hit : 0 < Q.hit j i
    · exact lt_of_lt_of_le (mul_pos (Q.channel_diag_pos i) ((hit_positive Q j i).mpr hit))
        (single_le_sum (f := fun k ↦ Q.channel i k * Q.channel j k)
          (fun k _ ↦ mul_nonneg (Q.channel_nonneg ..) (Q.channel_nonneg ..)) (mem_univ i))
    · simpa [le_antisymm (le_of_not_gt hit) hpos] using h
  · intro g; nlinarith [mul_nonneg hpos (sub_nonneg.mpr diag)]

private theorem at_most_one (Q R : Net) {t r : ℕ} (low : t ≤ 1 ∨ r=0) : RunAgree Q R t r := by
  apply (runAgree_iff ..).mpr
  intro k l ok bits
  have small : k ≤ 1 := by
    rcases low with ht|hr
    · exact ok.1.trans ht
    · by_contra! h
      let u : Fin k := ⟨0,by omega⟩
      have h₁ := ok.2 (l u)
      have pos : 0 < #{a | l a = l u} := card_pos.mpr ⟨u, by simp⟩
      omega
  interval_cases k
  · simp [jointMass,conditionalMass]
  · simp [jointMass,conditionalMass,proposal_fair]

/-- For any specified distinct labels, zero-cost evidential choice is observable
exactly when one can execute each label once in one episode. -/
theorem free_evidential_choice_iff {i j : Fin n} (ij : i ≠ j) (hp : 0 < p) (hp' : p < 1)
    (t r : ℕ) :
    (∀ Q R : Net, RunAgree Q R t r →
      (evidential Q i j false 0 < evidential Q i j true 0 ↔
        evidential R i j false 0 < evidential R i j true 0)) ↔ 2 ≤ t ∧ 1 ≤ r := by
  constructor
  · intro all
    by_contra h
    let Q := arc ij p hp.le le_rfl hp'
    let R := arc ij 0 le_rfl hp.le hp'
    have eq := all Q R (at_most_one _ _ (by omega))
    rw [free_evidential_gram,free_evidential_gram] at eq
    have hit : 0 < Q.hit j i := by rw [(arc_hit ij p hp.le le_rfl hp').1]; exact hp
    have pos : 0 < probeGram Q.channel i j :=
      lt_of_lt_of_le (mul_pos (Q.channel_diag_pos i) ((hit_positive Q j i).mpr hit))
        (single_le_sum (f := fun k ↦ Q.channel i k * Q.channel j k)
          (fun k _ ↦ mul_nonneg (Q.channel_nonneg ..) (Q.channel_nonneg ..)) (mem_univ i))
    have ident : R.channel = 1 := by
      ext k l
      have entry := R.channel_entry k l
      simpa [R,arc,Routing.stop, Matrix.one_apply,Matrix.diagonal_apply] using entry
    simpa [ident,probeGram,Matrix.one_apply_ne ij] using eq.mp pos
  · rintro ⟨ht,hr⟩ Q R data
    rw [free_evidential_gram,free_evidential_gram]
    have h : Agree Q.channel R.channel t r := (runAgree_iff ..).mp data
    have cap (x : Fin n) : #{u : Fin 2 | ![i,j] u = x} ≤ 1 := by
      by_contra! more
      have eq : #{u : Fin 2 | ![i,j] u = x} = #(univ : Finset (Fin 2)) :=
        le_antisymm (card_filter_le ..) (by simp; omega)
      have all := card_filter_eq_iff.mp eq
      exact ij ((all 0 (mem_univ _)).trans (all 1 (mem_univ _)).symm)
    have obs := h.moment_eq ![i,j] ⟨ht, fun x ↦ (cap x).trans hr⟩
    have gram : probeGram Q.channel i j = probeGram R.channel i j := by
      simpa [moment,Fin.prod_univ_succ,mean_pair] using obs
    rw [gram]

end PolicyIdentification.Execution
