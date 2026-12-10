module

public import PolicyIdentification.HiddenCommand

/-! # Pricing a change when only the target and outcome are observable -/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.HiddenLaw

open Finset Matrix
open scoped BigOperators

variable {n : ℕ} {p : ℝ}
local notation "Net" => Routing (Fin n) p
local notation "Bits" => Fin n → Bool

private theorem loss (Q : Net) (s : Bits) (i : Fin n) :
    1-mean Q.channel s i = ∑ k, Q.channel i k*(1-sign (s k)) := by
  simp [mean,mul_sub,sum_sub_distrib,Q.row_sum_channel]

private theorem least_slope (Q : Net) (s : Bits) (i j : Fin n) :
    Q.hit j i * (1-mean Q.channel s i) ≤ 1-mean Q.channel s j := by
  rw [loss,loss,mul_sum]
  apply sum_le_sum
  intro k _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right (Q.hit_mul_channel_le j i k)
  cases s k <;> norm_num [sign]

private theorem defect_loss (Q : Net) (i j : Fin n) :
    1-mean Q.channel (defect i) j = 2*Q.channel j i := by
  rw [loss]
  rw [sum_eq_single i (fun k _ ne ↦ by simp [defect,ne,sign]) (by simp)]
  simp [defect,sign]; ring

private theorem majority (Q : Net) (hp : p < 1/2) (s : Bits) (i : Fin n) :
    (0 < mean Q.channel s i) ↔ s i = true := by
  have diag : 1/2 < Q.channel i i := by
    have entry := Q.channel_entry i i
    simp only [ite_true,Routing.stop] at entry
    have tail := sum_nonneg (s := univ) fun j _ ↦ mul_nonneg (Q.nonneg i j) (Q.channel_nonneg j i)
    linarith [Q.budget i]
  have bound (b : Bool) :
      Q.channel i i * (1+sign b*sign (s i)) ≤ 1+sign b*mean Q.channel s i := by
    calc
      _ ≤ ∑ k, Q.channel i k * (1+sign b*sign (s k)) := by
        apply single_le_sum (fun k _ ↦ mul_nonneg (Q.channel_nonneg i k) ?_) (mem_univ i)
        cases b <;> cases s k <;> norm_num [sign]
      _ = _ := by simp [mean,mul_add,sum_add_distrib,Q.row_sum_channel,mul_sum,mul_left_comm]
  have plus := bound true
  have minus := bound false
  cases h : s i <;> simp only [h,sign,Bool.false_eq_true] at plus minus ⊢ <;>
    norm_num at * <;> linarith

/-- Below one half, the n−1 named single-negative installations other than an
arbitrary missing label already identify the whole routing under unknown sign laws. -/
theorem all_but_one_recovery (Q R : Net) (w v : Law n) (hp : p < 1/2) (missing : Fin n)
    (excited : ∀ h, h ≠ missing → 0 < v.mass (defect h))
    (data : ∀ {k : ℕ} (l : Fin k → Fin n), Allowed l 4 3 → ∀ x,
      episode Q w.mass l x = episode R v.mass l x) : Q.weight = R.weight := by
  have contains := (fits_iff_vertices Q R v).mp ⟨w,data⟩
  have col (h : Fin n) (ne : h ≠ missing) (j : Fin n) : Q.channel j h = R.channel j h := by
    obtain ⟨s,eq⟩ := contains (defect h) (excited h ne)
    have bits : s = defect h := by
      funext i
      have same := ((majority Q hp s i).symm.trans
        ((congrArg (fun y : Fin n → ℝ ↦ 0 < y i) eq).to_iff)).trans (majority R hp _ i)
      simpa using same
    subst s
    linarith [defect_loss Q h j,defect_loss R h j,congrFun eq j]
  apply Q.weight_eq_of_channel_eq
  ext j h
  by_cases ex : h = missing
  · subst h
    have rest : ∑ k ∈ univ.erase missing, Q.channel j k = ∑ k ∈ univ.erase missing, R.channel j k :=
      sum_congr rfl fun k hk ↦ col k (ne_of_mem_erase hk) j
    have q := sum_erase_add univ (fun k ↦ Q.channel j k) (mem_univ missing)
    have r := sum_erase_add univ (fun k ↦ R.channel j k) (mem_univ missing)
    rw [Q.row_sum_channel] at q
    rw [R.row_sum_channel] at r
    linarith
  · exact col h ex j

private theorem shifted (Q : Net) (v : Law n) {k : ℕ} (l : Fin k → Fin n) (b : Fin k → ℝ) :
    (∑ s, v.mass s * ∏ u, (mean Q.channel s (l u)-b u)) =
    ∑ x : Fin k → Bool, (∏ u, (sign (x u)-b u))*episode Q v.mass l x := by
  have bit (a z : ℝ) : ∑ x : Bool, (sign x-z)*bitMass a x = a-z := by
    rw [Fintype.sum_bool]; simp [bitMass,sign]; ring
  simp only [episode,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [Execution.listReturns_eq_prod, ENNReal.toReal_prod, Execution.root_mass]
  simp_rw [mul_left_comm _ (v.mass s), ← prod_mul_distrib]
  rw [← mul_sum, ← Fintype.prod_sum (fun u x ↦ (sign x-b u)*bitMass (mean Q.channel s (l u)) x)]
  simp only [bit]

private theorem find_projection (Q R : Net) (w v : Law n) (i j : Fin n) (s : Bits)
    (positive : 0 < v.mass s)
    (data : ∀ {k : ℕ} (l : Fin k → Fin n), k ≤ 2^(n+1) → (∀ u, l u=i ∨ l u=j) →
      ∀ x, episode Q w.mass l x = episode R v.mass l x) :
    ∃ t, mean Q.channel t i = mean R.channel s i ∧ mean Q.channel t j = mean R.channel s j := by
  classical
  by_contra! missing
  let coord (t : Bits) := if mean Q.channel t i = mean R.channel s i then j else i
  have different (t : Bits) : mean Q.channel t (coord t) ≠ mean R.channel s (coord t) := by
    dsimp [coord]
    split <;> rename_i eq
    · exact missing t eq
    · exact eq
  let J := (Fin n → Bool) × Bool
  let E := Fintype.equivFin J
  let l (u : Fin (Fintype.card J)) := coord (E.symm u).1
  let b (u : Fin (Fintype.card J)) := mean Q.channel (E.symm u).1 (l u)
  let test (y : Fin n → ℝ) := ∏ t : Bits, (y (coord t)-mean Q.channel t (coord t))^2
  have product (y : Fin n → ℝ) : (∏ u, (y (l u)-b u)) = test y := by
    rw [← E.prod_comp]
    simp [J,l,b,test,Fintype.prod_prod_type,pow_two]
  have size : Fintype.card J ≤ 2^(n+1) := by simp [J,pow_succ]
  have ok (u) : l u=i ∨ l u=j := by dsimp [l,coord]; split <;> simp
  have equal := (shifted Q w l b).trans (by
    simp only [data l size ok]; exact (shifted R v l b).symm)
  simp only [product] at equal
  have zeros (t : Bits) : test (mean Q.channel t) = 0 :=
    prod_eq_zero (mem_univ t) (by simp)
  simp only [zeros,mul_zero,sum_const_zero] at equal
  have nonneg (t : Bits) : 0 ≤ v.mass t*test (mean R.channel t) :=
    mul_nonneg (v.nonneg t) (prod_nonneg fun _ _ ↦ sq_nonneg _)
  have atS := (sum_eq_zero_iff_of_nonneg (fun t _ ↦ nonneg t)).mp equal.symm s (mem_univ _)
  exact (mul_pos positive (prod_pos fun t _ ↦ sq_pos_of_ne_zero
    (sub_ne_zero.mpr (different t).symm))).ne' atS

/-- No other labels need be observable to identify the intervention's entry probability.
Two-label lists of length at most twice the number of installations suffice, even at
unknown sign laws, if both put positive mass on the single-negative target installation. -/
theorem entry_from_two_roots (Q R : Net) (w v : Law n) (i j : Fin n)
    (left : 0 < w.mass (defect i)) (right : 0 < v.mass (defect i))
    (data : ∀ {k : ℕ} (l : Fin k → Fin n), k ≤ 2^(n+1) → (∀ u, l u=i ∨ l u=j) →
      ∀ x, episode Q w.mass l x = episode R v.mass l x) : Q.hit j i = R.hit j i := by
  have bound (A D : Net) (t : Bits)
      (hi : mean A.channel t i = mean D.channel (defect i) i)
      (hj : mean A.channel t j = mean D.channel (defect i) j) : A.hit j i ≤ D.hit j i := by
    have h := least_slope A t i j
    rw [hi,hj,defect_loss,defect_loss] at h
    have entry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j i) D.channel_eq_hit_mul_diag
    rw [Matrix.mul_diagonal] at entry
    rw [entry] at h
    by_contra! gt
    nlinarith [mul_pos (sub_pos.mpr gt) (D.channel_diag_pos i)]
  obtain ⟨t,hi,hj⟩ := find_projection Q R w v i j (defect i) right data
  obtain ⟨u,hi',hj'⟩ := find_projection R Q v w i j (defect i) left
    (fun l k ok x ↦ (data l k ok x).symm)
  exact le_antisymm (bound Q R t hi hj) (bound R Q u hi' hj')

/-- With excitation at the changed label, the same bounded two-root experiments
determine both actual interpreter command values. -/
theorem two_root_values (Q R : Net) (w v : Law n) (i j : Fin n)
    (left : 0 < w.mass (defect i)) (right : 0 < v.mass (defect i))
    (data : ∀ {k : ℕ} (l : Fin k → Fin n), k ≤ 2^(n+1) → (∀ u, l u=i ∨ l u=j) →
      ∀ x, episode Q w.mass l x = episode R v.mass l x) (b : Bool) (c : ℝ) :
    causal Q w i j b c = causal R v i j b c ∧ evidential Q w i j b c = evidential R v i j b c := by
  apply values_of_local_entry Q R w v i j (entry_from_two_roots Q R w v i j left right data) _ b c
  intro k l cap
  have bound : 2 ≤ 2^(n+1) := by
    rw [pow_succ]
    have pos : 0 < (2:ℕ)^n := by positivity
    omega
  exact data l (cap.1.trans bound)

end PolicyIdentification.HiddenLaw
