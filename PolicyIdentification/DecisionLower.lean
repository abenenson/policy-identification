module

public import PolicyIdentification.DecisionUpper
public import PolicyIdentification.Command

/-!
# Sharp decisions with repeats

`exists_reversal_of_not_decision_budget` constructs two fits on opposite sides
of any interior price. `decision_iff` combines it with exact hit recovery.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Hetero

open Matrix Finset Filter
open scoped BigOperators Topology Classical

variable {n : ℕ} {p : ℝ}

-- For a fixed mass at the command, an interior distribution can avoid
-- any prescribed value of a functional varying on the other labels.
private theorem choose_mix (i : Fin n) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (f : Fin n → ℝ) {a b : Fin n} (ai : a ≠ i) (bi : b ≠ i) (diff : f a ≠ f b)
    (u v : ℝ) (nz : v ≠ 0) :
    ∃ w : Fin n → ℝ, (∀ h, 0 < w h) ∧ ∑ h, w h = 1 ∧ w i = s ∧
      u + v * ∑ h, w h * f h ≠ 0 := by
  let S := (univ : Finset (Fin n)).erase i
  have card : 0 < (#S : ℝ) := by
    exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨a, by simp [S, ai]⟩)
  let w (h : Fin n) := if h = i then s else (1 - s) / (#S : ℝ)
  have pos (h) : 0 < w h := by
    unfold w
    split_ifs
    · exact hs
    · exact div_pos (sub_pos.mpr hs') card
  have total : ∑ h, w h = 1 := by
    rw [← add_sum_erase _ w (mem_univ i)]
    have eq : ∑ h ∈ S, w h = ∑ _ ∈ S, (1 - s) / (#S : ℝ) := by
      exact sum_congr rfl fun h hm ↦ ite_eq_right (mem_erase.mp hm).1
    change w i + ∑ h ∈ S, w h = 1
    rw [eq, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ card.ne']
    simp [w]
  by_contra! bad
  have test (k : Fin n) (ki : k ≠ i) :
      u + v * ((∑ h, w h * f h) + s * f i + (1 - s) * f k) / 2 = 0 := by
    let z (h : Fin n) := (w h + (if h = i then s else 0) +
      (if h = k then 1 - s else 0)) / 2
    have zp (h) : 0 < z h := by
      unfold z
      have := pos h
      split_ifs <;> linarith
    have zt : ∑ h, z h = 1 := by
      simp [z, ← sum_div, sum_add_distrib, total]
    have e := bad z zp zt (by simp [z, w, Ne.symm ki])
    simp only [z, div_mul_eq_mul_div, add_mul, ite_mul, zero_mul,
      ← sum_div, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at e
    linarith
  apply diff
  apply mul_left_cancel₀ (mul_ne_zero nz (sub_pos.mpr hs').ne')
  linarith [test a ai, test b bi]

-- A plane containing the command direction. For a fair command in a fair
-- triple the plane can be supported on the triple itself.
private theorem price_plane (hn : 4 ≤ n) (m : Fin n → ℝ) (i : Fin n)
    (normal : ¬ ∃ a, m i ≠ a ∧ ∀ k, k ≠ i → m k = a)
    (third : Prop) (big : third → m i = 0 ∧ 3 ≤ #{k | m k = 0}) :
    ∃ x y : Fin n → ℝ, x i = 1 ∧ y i = 0 ∧ (∃ k, y k ≠ 0) ∧
      x ⬝ᵥ 1 = 0 ∧ y ⬝ᵥ 1 = 0 ∧ x ⬝ᵥ m = 0 ∧ y ⬝ᵥ m = 0 ∧
      (third → ∀ k, m k ≠ 0 → x k = 0 ∧ y k = 0) := by
  let S := univ.filter fun k ↦ m k = m i
  by_cases size : 3 ≤ #S
  · obtain ⟨a, ha, ai⟩ := exists_mem_ne (show 1 < #S by omega) i
    obtain ⟨b, hb, bo⟩ := exists_mem_notMem_of_card_lt_card
      (show #({i,a} : Finset (Fin n)) < #S by simp [Ne.symm ai]; omega)
    simp only [mem_insert, mem_singleton, not_or] at bo
    have ma := (mem_filter.mp ha).2
    have mb := (mem_filter.mp hb).2
    refine ⟨Pi.single i 1 - Pi.single b 1, Pi.single a 1 - Pi.single b 1,
      ?_, ?_, ⟨a, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Ne.symm bo.1]
    · simp [ai.symm, Ne.symm bo.1]
    · simp [Ne.symm bo.2]
    · simp [sub_dotProduct]
    · simp [sub_dotProduct]
    · simp [sub_dotProduct, mb]
    · simp [sub_dotProduct, ma, mb]
    · intro ht k hk
      have z := (big ht).1
      have ki : k ≠ i := by grind
      have ka : k ≠ a := by grind
      have kb : k ≠ b := by grind
      simp [ki, ka, kb]
  have nt : ¬ third := by
    intro ht
    apply size
    simpa only [S, (big ht).1] using (big ht).2
  obtain ⟨a, _, ai⟩ := exists_mem_ne
    (show 1 < #(univ : Finset (Fin n)) by simpa using (show 1 < n by omega)) i
  obtain ⟨b, bi, ba⟩ : ∃ b, b ≠ i ∧ m b ≠ m a := by
    by_contra! all
    have eq : m i = m a := by_contra fun ne ↦ normal ⟨m a, ne, all⟩
    apply size
    have full : S = univ := by
      ext k
      simp only [S, mem_filter, mem_univ, true_and, iff_true]
      by_cases h : k = i
      · rw [h]
      exact (all k h).trans eq.symm
    rw [full, card_univ, Fintype.card_fin]
    omega
  have ab : a ≠ b := fun e ↦ ba (congrArg m e.symm)
  obtain ⟨d, _, hd⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i,a,b} : Finset (Fin n)) < #(univ : Finset (Fin n)) by
      simp [Ne.symm ai, Ne.symm bi, ab]; omega)
  simp only [mem_insert, mem_singleton, not_or] at hd
  let u (k) := (m a - m k) / (m b - m a)
  let z (k) := (Pi.single k 1 + Pi.single b (u k) - Pi.single a (1 + u k) : Fin n → ℝ)
  have one (k) : z k ⬝ᵥ 1 = 0 := by simp [z, sub_dotProduct, add_dotProduct]
  have cent (k) : z k ⬝ᵥ m = 0 := by
    simp only [z, sub_dotProduct, add_dotProduct, single_dotProduct, u]
    field_simp [sub_ne_zero.mpr ba]
    ring
  refine ⟨z i, z d, ?_, ?_, ⟨d, ?_⟩, one i, one d, cent i, cent d, fun h ↦ (nt h).elim⟩
  · simp [z, ai.symm, bi.symm]
  · simp [z, ai.symm, bi.symm, Ne.symm hd.1]
  · simp [z, hd.2.1, hd.2.2]

private theorem three_mass (Q : Routing (Fin n) p) (m : Fin n → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (l : Fin 3 → Fin n) (x : Fin 3 → Bool) :
    let B := Q.channel
    let a := fun j ↦ bitMass ((B *ᵥ m) (l j)) (x j)
    let b := fun j ↦ sign (x j) / 2
    HiddenLaw.episode Q (law m lo hi).mass l x =
      a 0 * a 1 * a 2 +
      b 0 * b 1 * a 2 * covMatrix B m (l 0) (l 1) +
      b 0 * a 1 * b 2 * covMatrix B m (l 0) (l 2) +
      a 0 * b 1 * b 2 * covMatrix B m (l 1) (l 2) +
      b 0 * b 1 * b 2 * slice B m (l 0) (l 1) (l 2) := by
  intro B a b
  let w := law m lo hi
  let f (j : Fin 3) (s : Fin n → Bool) := mean B s (l j) - (B *ᵥ m) (l j)
  have zero (j) : HiddenLaw.average w (f j) = 0 := by
    have h := average_mean B m lo hi (l j)
    simp only [HiddenLaw.average, f, w, mul_sub, sum_sub_distrib,
      ← sum_mul, (law m lo hi).total, one_mul] at h ⊢
    exact sub_eq_zero.mpr h
  have rhs : (∑ s, w.mass s) * (a 0 * a 1 * a 2) +
      b 0 * a 1 * a 2 * HiddenLaw.average w (f 0) +
      a 0 * b 1 * a 2 * HiddenLaw.average w (f 1) +
      a 0 * a 1 * b 2 * HiddenLaw.average w (f 2) = a 0 * a 1 * a 2 := by
    rw [w.total, zero, zero, zero]
    ring
  rw [← rhs, ← moments2 B m lo hi, ← moments2 B m lo hi, ← moments2 B m lo hi,
    ← moments3 B m lo hi]
  simp only [HiddenLaw.episode, Execution.listReturns_eq_prod, ENNReal.toReal_mul,
    Execution.root_mass, Fin.prod_univ_three, HiddenLaw.average, sum_mul, mul_sum,
    ← sum_add_distrib, w]
  apply sum_congr rfl
  intro s _
  dsimp only [a, b, f, bitMass, B]
  ring

private theorem short_agree (m : Fin n → ℝ) (lo : ∀ k, -1 < m k) (hi : ∀ k, m k < 1)
    (Q R : Routing (Fin n) p) (hv : Q.channel *ᵥ m = R.channel *ᵥ m)
    (hg : covMatrix Q.channel m = covMatrix R.channel m) {t r : ℕ} (small : t ≤ 3)
    (cols : 3 ≤ t → ∀ h, m h ≠ 0 → ∀ k, Q.channel k h = R.channel k h) :
    LawAgree Q R m lo hi t r := by
  intro k l ok x
  have kt := ok.1
  by_cases h : k ≤ 2
  · exact two_two_of_moments m lo hi Q R hv hg l h x
  obtain rfl : k = 3 := by omega
  have hs : slice Q.channel m = slice R.channel m := by
    funext a
    ext b d
    rw [slice, slice, Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    by_cases hz : m z = 0
    · simp [hz]
    simp only [cols kt z hz]
  rw [three_mass, three_mass]
  dsimp only
  rw [hv, hg, hs]

-- Put the unperturbed hit exactly at the price and choose the mixture so
-- the rotation changes the hit to first order.
private theorem plane_reversal (hn : 4 ≤ n) (hp' : p < 1) (m : Fin n → ℝ)
    (lo : ∀ k, -1 < m k) (hi : ∀ k, m k < 1) (i j : Fin n) (ne : i ≠ j)
    (c : ℝ) (hc : 0 < c) (hcp : c < p) (t r : ℕ)
    (normal : ¬ ∃ a, m i ≠ a ∧ ∀ k, k ≠ i → m k = a) (small : t ≤ 3)
    (big : 3 ≤ t → m i = 0 ∧ 3 ≤ #{k | m k = 0}) :
    ∃ Q R : Routing (Fin n) p, LawAgree Q R m lo hi t r ∧ Q.hit j i < c ∧ c < R.hit j i := by
  obtain ⟨x, y, xi, yi, ⟨d, yd⟩, x1, y1, xm, ym, support⟩ := price_plane hn m i normal _ big
  let f (k) := (1 - m k ^ 2) * y k
  have vp (k) : 0 < 1 - m k ^ 2 := by nlinarith [lo k, hi k]
  have total : ∑ k, y k = 0 := by simpa [dotProduct] using y1
  obtain ⟨a, _, ya⟩ := exists_pos_of_sum_zero_of_exists_nonzero y total ⟨d, mem_univ _, yd⟩
  obtain ⟨b, _, yb⟩ := exists_neg_of_sum_zero_of_exists_nonzero y total ⟨d, mem_univ _, yd⟩
  have ai : a ≠ i := fun h ↦ ya.ne ((congrArg y h).trans yi).symm
  have bi : b ≠ i := fun h ↦ yb.ne ((congrArg y h).trans yi)
  have diff : f a ≠ f b := ((mul_neg_of_pos_of_neg (vp b) yb).trans (mul_pos (vp a) ya)).ne'
  obtain ⟨q, cq, qp⟩ := exists_between hcp
  have q0 := hc.trans cq
  have q1 := sub_pos.mpr (qp.trans hp')
  have c1 := sub_pos.mpr (hcp.trans hp')
  let s := c * (1 - q) / (q * (1 - c))
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < 1 := (div_lt_iff₀ (mul_pos q0 c1)).mpr (by linarith)
  obtain ⟨w, wp, wt, wi, nz⟩ := choose_mix i hs hs' f ai bi diff
    ((1 - q) * f j) ((1 - c) * q) (mul_pos c1 q0).ne'
  obtain ⟨B, _, rows, mix, near⟩ := Routing.exists_interior_mixture hp' w wp wt q0 qp
  have base : B j i = c * B i i := by
    have b0 := mix (Pi.single i 1) j
    have b1 := mix (Pi.single i 1) i
    simp [Pi.single_apply, ne.symm, wi] at b0 b1
    rw [b0, b1]
    unfold s
    field_simp
    ring
  let K := vecMulVec y x - vecMulVec x y
  have skew : K + Kᵀ = 0 := by
    simp only [K, Matrix.transpose_sub, transpose_vecMulVec]
    abel
  have ones : K *ᵥ (1 : Fin n → ℝ) = 0 := by
    simp [K, Matrix.sub_mulVec, vecMulVec_mulVec, x1, y1]
  have centers : K *ᵥ m = 0 := by
    simp [K, Matrix.sub_mulVec, vecMulVec_mulVec, xm, ym]
  let L := diagonal (fun h ↦ 1 - m h ^ 2)
  let V := B * L * K
  have gap : V j i - c * V i i ≠ 0 := by
    have col (k) : V k i = (B *ᵥ f) k := by
      rw [show V = B * L * K from rfl, Matrix.mul_apply]
      simp [K, vecMulVec_apply, L, Matrix.mul_diagonal, xi, yi, Matrix.mulVec, dotProduct, f, mul_assoc]
    rw [col, col, mix, mix, show f i = 0 by simp [f, yi]]
    convert nz using 1
    ring
  have vnz : V ≠ 0 := fun h ↦ gap (by simp [h])
  have one : V *ᵥ (1 : Fin n → ℝ) = 0 := by
    simp only [V, ← Matrix.mulVec_mulVec, ones, Matrix.mulVec_zero]
  have vm : V *ᵥ m = 0 := by
    simp only [V, ← Matrix.mulVec_mulVec, centers, Matrix.mulVec_zero]
  obtain ⟨u, Q, R, up, _, hQ, hR⟩ := Routing.exists_opposite_channels rows near V vnz one
  have hv : Q.channel *ᵥ m = R.channel *ᵥ m := by
    simp only [hQ, hR, Matrix.add_mulVec, Matrix.smul_mulVec, vm, smul_zero]
  have shift : Q.channel - R.channel = (Q.channel + R.channel) * L * (u • K) := by
    have sum : Q.channel + R.channel = B + B := by rw [hQ, hR, neg_smul]; abel
    rw [sum, Matrix.mul_smul, Matrix.add_mul, Matrix.add_mul, smul_add, hQ, hR, neg_smul]
    dsimp only [V]
    abel
  have hg : covMatrix Q.channel m = covMatrix R.channel m := by
    have h := covMatrix_sub_add_self Q.channel R.channel (u • K) m shift
    have sk : u • K + (u • K)ᵀ = 0 := by
      rw [Matrix.transpose_smul, ← smul_add, skew, smul_zero]
    dsimp only at h
    rw [sk, Matrix.mul_zero, Matrix.zero_mul] at h
    ext i j
    simpa only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, add_self_eq_zero,
      sub_eq_zero] using congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) h
  have agreement : LawAgree Q R m lo hi t r := by
    apply short_agree m lo hi Q R hv hg small
    intro ht h mh k
    obtain ⟨xh, yh⟩ := support ht h mh
    have zero : V k h = 0 := by
      rw [show V = B * L * K from rfl, Matrix.mul_apply]
      simp [K, vecMulVec_apply, xh, yh]
    simp [hQ, hR, zero]
  have pos : (Q.hit j i - c) * Q.channel i i = u * (V j i - c * V i i) := by
    rw [sub_mul, ← Active.channel_entry_hit, hQ]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, base]
    ring
  have neg : (R.hit j i - c) * R.channel i i = -(u * (V j i - c * V i i)) := by
    rw [sub_mul, ← Active.channel_entry_hit, hR]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, base]
    ring
  have qp' := Q.channel_diag_pos i
  have rp' := R.channel_diag_pos i
  rcases lt_or_gt_of_ne (mul_ne_zero up.ne' gap) with h | h
  · exact ⟨Q, R, agreement, by nlinarith, by nlinarith⟩
  exact ⟨R, Q, fun l ok z ↦ (agreement l ok z).symm, by nlinarith, by nlinarith⟩

/-- Outside the decision region two fits strictly reverse the decision at
any prescribed interior price. -/
theorem exists_reversal_of_not_decision_budget (hn : 4 ≤ n) (hp' : p < 1) (m : Fin n → ℝ)
    (lo : ∀ k, -1 < m k) (hi : ∀ k, m k < 1) (i j : Fin n) (ne : i ≠ j)
    (c : ℝ) (hc : 0 < c) (hcp : c < p) (t r : ℕ) (hr : 2 ≤ r)
    (low : ¬ DecisionBudget m i j t r) :
    ∃ Q R : Routing (Fin n) p, LawAgree Q R m lo hi t r ∧ Q.hit j i < c ∧ c < R.hit j i := by
  by_cases plane : (¬ ∃ a, m i ≠ a ∧ ∀ k, k ≠ i → m k = a) ∧ t ≤ 3 ∧
      (3 ≤ t → m i = 0 ∧ 3 ≤ #{k | m k = 0})
  · exact plane_reversal hn hp' m lo hi i j ne c hc hcp t r plane.1 plane.2.1 plane.2.2
  have rest : t = 0 ∨ (m i = 0 ∧ 3 ≤ #{k | m k = 0} ∧ m j = 0 ∧ r = 2) := by
    unfold DecisionBudget at low
    split_ifs at low with ex fair
    · exact .inl (by omega)
    · have ht : 4 ≤ t := by
        by_contra! h
        exact plane ⟨ex, by omega, fun _ ↦ fair⟩
      by_cases mj : m j = 0
      · exact .inr ⟨fair.1, fair.2, mj, by
          apply le_antisymm _ hr
          by_contra! h
          exact low ⟨ht, fun _ ↦ h⟩⟩
      exact (low ⟨ht, fun z ↦ (mj z).elim⟩).elim
    exact (plane ⟨ex, by omega, fun h ↦ (low h).elim⟩).elim
  obtain ⟨u, u0, u1⟩ := Execution.label_pair (by omega : 3 ≤ n) ne
  obtain ⟨a, ha, ap, sq, ca, _, _⟩ := Execution.rate_at_price hc hcp hp'
  suffices ∃ v : Fin 3 ⊕ Fin (n - 3) ≃ Fin n, v (.inl 0) = i ∧ v (.inl 1) = j ∧
      LawAgree (Triangle.route v ha.le ap.le hp' false)
        (Triangle.route v ha.le ap.le hp' true) m lo hi t r by
    obtain ⟨v, v0, v1, data⟩ := this
    have hit := Triangle.triangle_hit v ha.le ap.le hp'
    simp only [v0, v1] at hit
    exact ⟨_, _, data, by rw [hit]; exact sq, by rw [hit]; exact ca⟩
  rcases rest with rfl | ⟨mi, count, mj, cap⟩
  · refine ⟨u, u0, u1, ?_⟩
    intro k l ok x
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero ok.1
    simp [HiddenLaw.episode, Execution.listReturns_eq_prod]
  obtain ⟨k, hk, out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i,j} : Finset (Fin n)) < #{k | m k = 0} by simp [ne]; omega)
  simp only [mem_insert, mem_singleton, not_or] at out
  let v := u.trans (Equiv.swap (u (.inl 2)) k)
  have i2 : i ≠ u (.inl 2) := by simp [← u0, u.injective.eq_iff]
  have j2 : j ≠ u (.inl 2) := by simp [← u1, u.injective.eq_iff]
  have v0 : v (.inl 0) = i := by simp [v, u0, Equiv.swap_apply_of_ne_of_ne i2 (Ne.symm out.1)]
  have v1 : v (.inl 1) = j := by simp [v, u1, Equiv.swap_apply_of_ne_of_ne j2 (Ne.symm out.2)]
  have v2 : v (.inl 2) = k := by simp [v]
  have fair (d) : m (v (.inl d)) = 0 := by
    fin_cases d <;> simp [v0, v1, v2, mi, mj, (mem_filter.mp hk).2]
  exact ⟨v, v0, v1, fun l ok x ↦ triangle_agree v ha.le ap.le hp' m lo hi fair (.inr cap.le) l ok x⟩

/-- The full decision diagram with repeats for four or more labels, including
indifference. The same budgets work for every interior price. -/
theorem decision_iff (hn : 4 ≤ n) (hp' : p < 1) (m : Fin n → ℝ)
    (lo : ∀ k, -1 < m k) (hi : ∀ k, m k < 1) (i j : Fin n) (ne : i ≠ j)
    (c : ℝ) (hc : 0 < c) (hcp : c < p) (t r : ℕ) (hr : 2 ≤ r) :
    (∀ Q R : Routing (Fin n) p, LawAgree Q R m lo hi t r →
      (c < Q.hit j i ↔ c < R.hit j i) ∧ (Q.hit j i < c ↔ R.hit j i < c)) ↔
      DecisionBudget m i j t r := by
  constructor
  · intro decides
    by_contra low
    obtain ⟨Q, R, agree, left, right⟩ :=
      exists_reversal_of_not_decision_budget hn hp' m lo hi i j ne c hc hcp t r hr low
    exact left.not_ge ((decides Q R agree).1.mpr right).le
  intro ok Q R agree
  rw [hit_eq_of_decision_budget m lo hi i j t r hr ok Q R agree]
  exact ⟨Iff.rfl, Iff.rfl⟩

end PolicyIdentification.Hetero
