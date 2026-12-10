module

public import PolicyIdentification.Active.Peeling

/-! # Reconstructing joint cuts from individual replacements -/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Active

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- First absorption in the forced set, extended by zero on free columns. -/
noncomputable def absorption (Q : Routing ι p) (J : Finset ι) : Matrix ι ι ℝ :=
  fun i k ↦ if k ∈ J then (cut Q J).channel i k else 0

private theorem stopped (Q : Routing ι p) {J : Finset ι} {i : ι} (hi : i ∈ J) (k : ι) :
    (cut Q J).channel i k = (1 : Matrix ι ι ℝ) i k := by
  rw [(cut Q J).channel_entry]
  simp [cut_stop_of_mem Q hi, cut_weight_of_mem Q hi, Matrix.one_apply]

/-- The part of a passive signed mean coming from paths that avoid the cut. -/
private theorem residual_matrix (Q : Routing ι p) (J : Finset ι) :
    (1 - absorption Q J) * Q.channel = (cut Q J).channel - absorption Q J := by
  ext i k
  let v (l : ι) := if l ∈ J then Q.channel l k else (1 : Matrix ι ι ℝ) l k
  have key : (cut Q J).channel *ᵥ v = fun l ↦ Q.channel l k := by
    apply (cut Q J).reward_unique
    funext l
    rw [Pi.add_apply, Matrix.mulVec_diagonal]
    by_cases hl : l ∈ J
    · simp [Matrix.mulVec, dotProduct, cut_weight_of_mem Q hl, cut_stop_of_mem Q hl, v, hl]
    · simpa [Matrix.mulVec, dotProduct, v, hl, Routing.stop, cut, Matrix.one_apply, mul_ite]
        using Q.channel_entry l k
  have entry := congrFun key i
  simp only [Matrix.mulVec, dotProduct, v, mul_ite] at entry
  rw [sub_mul, one_mul, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
  have split (l : ι) :
      (if l ∈ J then (cut Q J).channel i l * Q.channel l k
        else (cut Q J).channel i l * (1 : Matrix ι ι ℝ) l k) =
      absorption Q J i l * Q.channel l k +
        (if l ∈ J then 0 else (cut Q J).channel i l) * (1 : Matrix ι ι ℝ) l k := by
    by_cases hl : l ∈ J <;> simp [absorption, hl]
  simp_rw [split] at entry
  rw [sum_add_distrib] at entry
  simp [Matrix.one_apply, mul_ite, absorption] at entry ⊢
  split <;> rename_i hk <;> simp [hk] at entry ⊢ <;> linarith

private theorem residual_orthogonal (Q : Routing ι p) (J : Finset ι) :
    ((cut Q J).channel - absorption Q J) * (absorption Q J).transpose = 0 := by
  ext i j
  apply sum_eq_zero
  intro k _
  by_cases hk : k ∈ J <;> simp [Matrix.transpose_apply, absorption, hk]

private theorem cut_gram (Q : Routing ι p) (J : Finset ι) :
    probeGram (cut Q J).channel =
      (1 - absorption Q J) * probeGram Q.channel * (1 - absorption Q J).transpose +
      probeGram (absorption Q J) := by
  let A := absorption Q J
  let E := (cut Q J).channel - A
  have orth : E * A.transpose = 0 := residual_orthogonal Q J
  have rev : A * E.transpose = 0 := by simpa using congrArg Matrix.transpose orth
  have fac : (1-A) * Q.channel = E := residual_matrix Q J
  have split : (cut Q J).channel = E + A := sub_add_cancel _ _ |>.symm
  change _ = (1-A) * (Q.channel * Q.channel.transpose) * (1-A).transpose + A*A.transpose
  rw [← Matrix.mul_assoc, fac, Matrix.mul_assoc, ← Matrix.transpose_mul, fac]
  rw [probeGram, split, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, orth, rev, add_zero, zero_add]

private theorem gram_difference {Q R : Routing ι p} {J : Finset ι}
    (same : absorption Q J = absorption R J)
    (cross : ∀ i j, i ≠ j → probeGram Q.channel i j = probeGram R.channel i j) (i j : ι) :
    probeGram (cut Q J).channel i j - probeGram (cut R J).channel i j =
      ∑ k, (1-absorption Q J) i k * (1-absorption Q J) j k *
        (probeGram Q.channel k k - probeGram R.channel k k) := by
  let v := fun k ↦ probeGram Q.channel k k - probeGram R.channel k k
  have dg : probeGram Q.channel - probeGram R.channel = diagonal v := by
    ext k l
    by_cases h : k = l
    · subst l; simp [v]
    · simp [cross k l h, h]
  have eq : probeGram (cut Q J).channel - probeGram (cut R J).channel =
      (1-absorption Q J) * diagonal v * (1-absorption Q J).transpose := by
    rw [cut_gram, cut_gram, ← same, add_sub_add_right_eq_sub, ← sub_mul, ← mul_sub, dg]
  have entry := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) eq
  change _ = ∑ k, ((1-absorption Q J) * diagonal v) i k * (1-absorption Q J) j k at entry
  simpa only [Matrix.sub_apply, Matrix.mul_diagonal, v, mul_right_comm] using entry

private theorem free_difference {Q R : Routing ι p} {J : Finset ι}
    (same : absorption Q J = absorption R J)
    (cross : ∀ i j, i ≠ j → probeGram Q.channel i j = probeGram R.channel i j)
    {i j : ι} (hi : i ∉ J) (hj : j ∉ J) (ij : i ≠ j) :
    probeGram (cut Q J).channel i j - probeGram (cut R J).channel i j =
      ∑ k ∈ J, (cut Q J).channel i k * (cut Q J).channel j k *
        (probeGram Q.channel k k - probeGram R.channel k k) := by
  rw [gram_difference same cross]
  conv_rhs => rw [← univ_inter J, ← sum_ite_mem]
  apply sum_congr rfl
  intro k _
  by_cases hk : k ∈ J
  · have ik : i ≠ k := fun e ↦ hi (e ▸ hk)
    have jk : j ≠ k := fun e ↦ hj (e ▸ hk)
    simp [Matrix.sub_apply, absorption, hk, Matrix.one_apply_ne ik, Matrix.one_apply_ne jk]
  · by_cases ik : i = k
    · subst k; simp [absorption, hk, Matrix.one_apply_ne ij.symm]
    · simp [absorption, hk, Matrix.one_apply_ne ik]

private theorem single_hit (P : Routing ι p) (x k : ι) :
    (cut P {k}).channel x k = P.hit x k := by
  have eq : cut P {k} = P.replace k := by
    apply Routing.ext
    funext i j
    simp [cut, Routing.replace]
  rw [eq]; rfl

private theorem pair_hit (P : Routing ι p) {a b : ι} (ab : a ≠ b) (x : ι) {k : ι}
    (hk : k ∈ ({a,b} : Finset ι)) :
    P.hit x k = (cut P {a,b}).channel x a * P.hit a k +
      (cut P {a,b}).channel x b * P.hit b k := by
  rw [hit_first_entry P {a,b} hk]
  simp only [mul_ite, mul_zero, Finset.sum_ite_mem, univ_inter, sum_pair ab]

/-- Two available singleton substitutions also determine all distinct-root covariances of
their joint cut. This uses the individual cut covariances to eliminate each missing variance. -/
theorem pair_cut_cross {𝒥 : Finset (Finset ι)} {Q R : Routing ι p} {t r : ℕ}
    (h : DesignAgree 𝒥 Q R t r) (ht : 2 ≤ t) (hr : 1 ≤ r) {a b : ι} (ab : a ≠ b)
    (ha : {a} ∈ 𝒥) (hb : {b} ∈ 𝒥) {i j : ι} (ij : i ≠ j) :
    probeGram (cut Q {a,b}).channel i j = probeGram (cut R {a,b}).channel i j := by
  have cross := fun k l hkl ↦ gram_off_eq (B := Q.channel) (C := R.channel) h.1 ht hr (i := k) (j := l) hkl
  have hit {k : ι} (avail : {k} ∈ 𝒥) (l : ι) : Q.hit l k = R.hit l k := by
    rw [← single_hit, ← single_hit]
    exact h.cut_eq (by omega) hr avail l (by simp)
  have aa : a ∈ ({a,b} : Finset ι) := by simp
  have bb : b ∈ ({a,b} : Finset ι) := by simp
  have same : absorption Q {a,b} = absorption R {a,b} := by
    ext l k
    have ea := (pair_hit Q ab l aa).symm.trans ((hit ha l).trans (pair_hit R ab l aa))
    have eb := (pair_hit Q ab l bb).symm.trans ((hit hb l).trans (pair_hit R ab l bb))
    simp only [hit_self, mul_one, hit ha b, hit hb a] at ea eb
    have pos : 0 < 1 - R.hit a b * R.hit b a := by
      apply sub_pos.mpr
      calc
        _ ≤ R.hit a b * 1 := mul_le_mul_of_nonneg_left
          ((hit_le R ab.symm).trans R.subcritical.le) (hit_nonneg R a b)
        _ < 1 := by simpa using (hit_le R ab).trans_lt R.subcritical
    have eA : (cut Q {a,b}).channel l a = (cut R {a,b}).channel l a := by
      apply mul_right_cancel₀ pos.ne'
      linear_combination ea - R.hit b a * eb
    have eB : (cut Q {a,b}).channel l b = (cut R {a,b}).channel l b := by linarith [eb, eA ▸ eb]
    by_cases hk : k ∈ ({a,b} : Finset ι)
    · rcases (by simpa using hk : k = a ∨ k = b) with rfl | rfl <;> simp [absorption, eA, eB]
    · simp [absorption, hk]
  have inside {k l : ι} (hk : k ∈ ({a,b} : Finset ι)) (P : Routing ι p) :
      probeGram (cut P {a,b}).channel k l = (cut P {a,b}).channel l k := by
    simp [probeGram, Matrix.mul_apply, stopped P hk, Matrix.one_apply, ite_mul]
  by_cases hi : i ∈ ({a,b} : Finset ι)
  · rw [inside hi Q, inside hi R]
    simpa [absorption, hi] using congrFun (congrFun same j) i
  by_cases hj : j ∈ ({a,b} : Finset ι)
  · have symm (P : Routing ι p) : probeGram P.channel i j = probeGram P.channel j i := by
      simp [probeGram, Matrix.mul_apply, mul_comm]
    rw [symm, symm (cut R _), inside hj Q, inside hj R]
    simpa [absorption, hj] using congrFun (congrFun same i) j
  apply sub_eq_zero.mp
  rw [free_difference same cross hi hj ij]
  apply sum_eq_zero
  intro k hk
  have av : {k} ∈ 𝒥 := by
    rcases (by simpa using hk : k = a ∨ k = b) with rfl | rfl <;> assumption
  have one : absorption Q {k} = absorption R {k} := by
    ext x y
    by_cases hy : y ∈ ({k} : Finset ι)
    · simp [absorption, hy, h.cut_eq (by omega) hr av x hy]
    · simp [absorption, hy]
  have ik : i ∉ ({k} : Finset ι) := by simpa using (fun e ↦ hi (e ▸ hk) : i ≠ k)
  have jk : j ∉ ({k} : Finset ι) := by simpa using (fun e ↦ hj (e ▸ hk) : j ≠ k)
  have zero := free_difference one cross ik jk ij
  rw [gram_off_eq (h.cut_passive av) ht hr ij, sub_self] at zero
  simp only [sum_singleton, single_hit] at zero
  have vanish (x : ι) (hx : Q.hit x k = 0) : (cut Q {a,b}).channel x k = 0 := by
    have bound := single_le_sum (s := univ) (f := fun l ↦ (cut Q {a,b}).channel x l *
      (if l ∈ ({a,b} : Finset ι) then Q.hit l k else 0))
      (fun l _ ↦ mul_nonneg ((cut Q {a,b}).channel_nonneg x l)
        (by split <;> simp [hit_nonneg])) (mem_univ k)
    rw [← hit_first_entry Q _ hk, hx, ite_eq_left hk, hit_self, mul_one] at bound
    exact le_antisymm bound ((cut Q {a,b}).channel_nonneg x k)
  rcases mul_eq_zero.mp zero.symm with hpair | zv
  · rcases mul_eq_zero.mp hpair with zi | zj
    · simp [vanish i zi]
    · simp [vanish j zj]
  · rw [zv, mul_zero]

end PolicyIdentification.Active
