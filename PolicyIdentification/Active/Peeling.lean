module

public import PolicyIdentification.Active.OneSource

/-!
# Identifying routing rows by peeling

One substituted root settles any caller covered against every other target. Starting with
such rows, a cut that leaves at most one unknown row free settles that row from distinct-root
covariances up to budget one third. `Peel` records the resulting certificates.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Active

open Matrix Finset
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Exchanging the coordinates in a set between two independent installations preserves
their joint uniform law. -/
private theorem average_mix (J : Finset ι) (f : (ι → Bool) → ℝ) :
    (𝔼 c, 𝔼 s, f (mix J c s)) = 𝔼 s, f s := by
  let swap (w : (ι → Bool) × (ι → Bool)) := (mix J w.1 w.2, mix J w.2 w.1)
  have inv : Function.Involutive swap := by
    intro w
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ J <;> simp [swap, mix, hi]
  have e := Fintype.expect_bijective swap inv.bijective
    (fun w ↦ f (mix J w.1 w.2)) (fun w ↦ f w.1) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product,
    Finset.expect_product] at e
  simpa [Fintype.expect_const] using e

/-- The data include the passive laws of every cut routing, by averaging the forced bits. -/
theorem DesignAgree.cut_passive {𝒥 : Finset (Finset ι)} {Q R : Routing ι p} {t r : ℕ}
    (h : DesignAgree 𝒥 Q R t r) {J : Finset ι} (hJ : J ∈ 𝒥) :
    PolicyIdentification.Agree (cut Q J).channel (cut R J).channel t r := by
  intro m labels cap bits
  unfold jointMass
  rw [← average_mix J (fun s ↦ conditionalMass (cut Q J).channel s labels bits),
    ← average_mix J (fun s ↦ conditionalMass (cut R J).channel s labels bits)]
  exact expect_congr rfl fun c _ ↦ h.2 J hJ c labels cap bits

/-- With one potentially different row, distinct-root covariances suffice up to one third. -/
theorem weight_eq_of_one_row {Q R : Routing ι p} (hp : p ≤ 1/3)
    (cross : ∀ j k, j ≠ k → probeGram Q.channel j k = probeGram R.channel j k)
    (i : ι) (rows : ∀ j, j ≠ i → Q.weight j = R.weight j) : Q.weight = R.weight := by
  apply Q.weight_eq_of_channel_eq
  apply channel_eq_of_one_source Q R i hp _ cross
  intro j hj k hk
  have row := rows j hj
  have stop : Q.stop j = R.stop j := by simp [Routing.stop, row]
  have inv (l : ι) : Q.channel⁻¹ j l = R.channel⁻¹ j l := by
    apply mul_left_cancel₀ (Q.stop_pos j).ne'
    rw [Q.inverse_entry, stop, R.inverse_entry, row]
  have unit := (Matrix.isUnit_iff_isUnit_det _).mp R.channel_unit
  calc
    _ = (R.channel⁻¹ * R.channel) j k := by simp only [Matrix.mul_apply, inv]
    _ = 0 := by rw [Matrix.nonsing_inv_mul _ unit, Matrix.one_apply_ne hk.symm]

/-- The empty substitution keeps every routing row. -/
theorem cut_empty (Q : Routing ι p) : cut Q ∅ = Q := by
  apply Routing.ext
  funext j k
  simp [cut]

/-- Two runs at distinct labels give the off-diagonal covariances of the passive network and of
every cut network of the design. -/
theorem DesignAgree.cut_gram {𝒥 : Finset (Finset ι)} {Q R : Routing ι p} {t r : ℕ}
    (h : DesignAgree 𝒥 Q R t r) (ht : 2 ≤ t) (hr : 1 ≤ r) {J : Finset ι} (hJ : J = ∅ ∨ J ∈ 𝒥)
    {j l : ι} (hjl : j ≠ l) : probeGram (cut Q J).channel j l = probeGram (cut R J).channel j l := by
  rcases hJ with rfl | hJ
  · rw [cut_empty, cut_empty]
    exact gram_off_eq h.1 ht hr hjl
  · exact gram_off_eq (h.cut_passive hJ) ht hr hjl

/-- Rows of the change of sources sum to one. -/
private theorem inv_mul_row_sum (Q R : Routing ι p) (i : ι) :
    ∑ k, (Q.channel⁻¹ * R.channel) i k = 1 := by
  have hdet : IsUnit Q.channel.det := (Matrix.isUnit_iff_isUnit_det _).mp Q.channel_unit
  have rs : (Q.channel⁻¹ * R.channel) *ᵥ (1 : ι → ℝ) = 1 := by
    rw [← Matrix.mulVec_mulVec, R.channel_mul_one, ← Q.channel_mul_one, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, Q.channel_mul_one]
  simpa [Matrix.mulVec, dotProduct] using congrFun rs i

/-- Conversely, a trivial row of the change of sources means equal routing rows. -/
private theorem weight_of_inv_mul_row {P P' : Routing ι p} {i : ι}
    (h : ∀ k, (P.channel⁻¹ * P'.channel) i k = (1 : Matrix ι ι ℝ) i k) (k : ι) :
    P.weight i k = P'.weight i k := by
  have hdet : IsUnit P'.channel.det := (Matrix.isUnit_iff_isUnit_det _).mp P'.channel_unit
  have row (j : ι) : P.channel⁻¹ i j = P'.channel⁻¹ i j := by
    have e : (P.channel⁻¹ * P'.channel * P'.channel⁻¹) i j = P.channel⁻¹ i j := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    rw [← e, Matrix.mul_apply]
    simp_rw [h]
    simp [Matrix.one_apply]
  have d1 := P.inverse_entry i i
  have d2 := P'.inverse_entry i i
  rw [Matrix.one_apply_eq, P.loopless, sub_zero] at d1
  rw [Matrix.one_apply_eq, P'.loopless, sub_zero] at d2
  have hs : P.stop i = P'.stop i := by
    have hn : P'.channel⁻¹ i i ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at d2
      exact zero_ne_one d2
    rw [row i] at d1
    exact mul_right_cancel₀ hn (d1.trans d2.symm)
  have e1 := P.inverse_entry i k
  have e2 := P'.inverse_entry i k
  rw [row k, hs] at e1
  linarith

/-- A player that is the source of no uncovered pair has a known routing row. -/
theorem DesignAgree.row_eq_of_minimal {𝒥 : Finset (Finset ι)} {Q R : Routing ι p} {t r : ℕ}
    (h : DesignAgree 𝒥 Q R t r) (ht : 1 ≤ t) (hr : 1 ≤ r) {i : ι}
    (hmin : ∀ k, k ≠ i → Covers 𝒥 i k) (k : ι) : Q.weight i k = R.weight i k := by
  have off (m : ι) (hm : m ≠ i) : (Q.channel⁻¹ * R.channel) i m = 0 := by
    obtain ⟨J, hJ, hmJ, hiJ⟩ := hmin m hm
    exact sep_entry Q R J (fun j k hk ↦ h.cut_eq ht hr hJ j hk) hiJ hmJ
  refine weight_of_inv_mul_row (fun m ↦ ?_) k
  by_cases hm : m = i
  · subst hm
    have rs := inv_mul_row_sum Q R m
    rw [Finset.sum_eq_single m (fun l _ hl ↦ off l hl) (by simp)] at rs
    rw [rs, Matrix.one_apply_eq]
  · rw [off m hm, Matrix.one_apply_ne (Ne.symm hm)]

/-- A cut that leaves at most one unknown routing row free identifies that row. -/
theorem cut_eq_of_rows {Q R : Routing ι p} (J : Finset ι) (i₀ : ι) (hp : p ≤ 1/3)
    (hrows : ∀ i, i ∉ J → i ≠ i₀ → ∀ k, Q.weight i k = R.weight i k)
    (hg : ∀ j l, j ≠ l → probeGram (cut Q J).channel j l = probeGram (cut R J).channel j l) :
    cut Q J = cut R J := by
  apply Routing.ext
  apply weight_eq_of_one_row hp hg i₀
  intro i hi
  funext k
  by_cases hJ : i ∈ J
  · simp [cut, hJ]
  · simpa [cut, hJ] using hrows i hJ hi k

/-- Sets of players whose routing rows the data of a design determine, built from the sources of
no uncovered pair by peeling steps. -/
inductive Peel (𝒥 : Finset (Finset ι)) : Finset ι → Prop
  | base (K : Finset ι) (hK : ∀ i ∈ K, ∀ k, k ≠ i → Covers 𝒥 i k) : Peel 𝒥 K
  | step (K J : Finset ι) (i₀ : ι) (hK : Peel 𝒥 K) (hJ : J = ∅ ∨ J ∈ 𝒥)
      (hcov : ∀ i, i ∉ J → i ≠ i₀ → i ∈ K) : Peel 𝒥 (K ∪ Jᶜ)

/-- Soundness of peeling: below one third, two runs at distinct labels determine every row that
peeling reaches. -/
theorem Peel.row_eq {𝒥 : Finset (Finset ι)} {K : Finset ι} (hP : Peel 𝒥 K) {Q R : Routing ι p}
    {t r : ℕ} (h : DesignAgree 𝒥 Q R t r) (ht : 2 ≤ t) (hr : 1 ≤ r) (hp : p ≤ 1/3) :
    ∀ i ∈ K, ∀ k, Q.weight i k = R.weight i k := by
  induction hP with
  | base K hK =>
    intro i hi k
    exact h.row_eq_of_minimal (by omega) hr (hK i hi) k
  | step K J i₀ _ hJ hcov ih =>
    intro i hi k
    have hcut : cut Q J = cut R J :=
      cut_eq_of_rows J i₀ hp (fun i hiJ hi0 k ↦ ih i (hcov i hiJ hi0) k)
        (fun j l hjl ↦ h.cut_gram ht hr hJ hjl)
    rcases Finset.mem_union.mp hi with hiK | hiJ
    · exact ih i hiK k
    · have hiJ' : i ∉ J := Finset.mem_compl.mp hiJ
      have e := congrArg (fun P : Routing ι p ↦ P.weight i k) hcut
      simpa only [cut_weight_of_notMem _ hiJ'] using e

/-- Peeling never reaches a player with a twin. -/
theorem Peel.notMem_of_twin {𝒥 : Finset (Finset ι)} {K : Finset ι} (hP : Peel 𝒥 K) {x y : ι}
    (hxy : x ≠ y) (txy : Twin 𝒥 x y) : x ∉ K ∧ y ∉ K := by
  induction hP with
  | base K hK =>
    constructor
    · intro hx
      obtain ⟨J, hJ, hyJ, hxJ⟩ := hK x hx y (Ne.symm hxy)
      exact hxJ ((txy J hJ).mpr hyJ)
    · intro hy
      obtain ⟨J, hJ, hxJ, hyJ⟩ := hK y hy x hxy
      exact hyJ ((txy J hJ).mp hxJ)
  | step K J i₀ _ hJ hcov ih =>
    have same : x ∈ J ↔ y ∈ J := by
      rcases hJ with rfl | hJ
      · simp
      · exact txy J hJ
    have out (hx : x ∉ J) : False := by
      have hy : y ∉ J := fun hy ↦ hx (same.mpr hy)
      by_cases hx0 : x = i₀
      · have hy0 : y ≠ i₀ := fun e ↦ hxy (hx0.trans e.symm)
        exact ih.2 (hcov y hy hy0)
      · exact ih.1 (hcov x hx hx0)
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact ih.1 h
      · exact out (Finset.mem_compl.mp h)
    · intro hy
      rcases Finset.mem_union.mp hy with h | h
      · exact ih.2 h
      · exact out (fun hx ↦ Finset.mem_compl.mp h (same.mp hx))

/-- **Peelable designs, upper bound.** If peeling reaches every player and no row calls with
probability above one third, two runs at distinct labels identify the routing. -/
theorem weight_eq_of_peel {𝒥 : Finset (Finset ι)} (hP : Peel 𝒥 univ) {Q R : Routing ι p}
    {t r : ℕ} (h : DesignAgree 𝒥 Q R t r) (ht : 2 ≤ t) (hr : 1 ≤ r) (hp : p ≤ 1/3) :
    Q.weight = R.weight := by
  ext i k
  exact hP.row_eq h ht hr hp i (mem_univ i) k

/-- **Peelable designs: the exact cutoff.** For a peelable design with some uncovered pair, the
routing is identified exactly when two runs are allowed, with a repeat unless no row calls with
probability above one third. -/
theorem design_peel_iff (𝒥 : Finset (Finset ι)) (hP : Peel 𝒥 univ)
    (missing : ¬ PairCondition 𝒥) (hp0 : 0 < p) (hp1 : p < 1) (t r : ℕ) :
    Identifies 𝒥 p t r ↔
      2 ≤ t ∧ (2 ≤ r ∨ (1 ≤ r ∧ p ≤ 1/3)) := by
  rw [pairCondition_iff] at missing
  push Not at missing
  obtain ⟨a, b, hab, hunc⟩ := missing
  constructor
  · intro identify
    by_contra hbad
    by_cases low : t ≤ 1 ∨ r = 0
    · obtain ⟨Q, R, hne, hagree⟩ := exists_uncovered_witness hab hunc hp0 hp1 low
      exact hne (identify Q R hagree)
    · have ht : 2 ≤ t := by omega
      have hr1 : r ≤ 1 := by
        by_contra hr
        exact hbad ⟨ht, Or.inl (by omega)⟩
      have hp3 : 1/3 < p := by
        by_contra hp
        exact hbad ⟨ht, Or.inr ⟨by omega, not_lt.mp hp⟩⟩
      obtain ⟨Q, R, hne, hagree⟩ := exists_third_design_witness hab hunc hp3 hp1 (t := t) hr1
      exact hne (identify Q R hagree)
  · rintro ⟨ht, hr | ⟨hr, hp⟩⟩ Q R h
    · refine weight_eq_of_design h ht hr fun x y w hxy _ ↦ ?_
      by_contra hne
      have hyx : x ≠ y := fun e ↦ hne (Or.inl e)
      exact (hP.notMem_of_twin hyx hxy).1 (mem_univ x)
    · exact weight_eq_of_peel hP h ht hr hp

/-- Peeling contains the shared-source family: if every uncovered pair has source `i₀`, one
passive step settles the only unknown row. -/
theorem peel_of_one_source (𝒥 : Finset (Finset ι)) (i₀ : ι)
    (hcov : ∀ i k, k ≠ i → i ≠ i₀ → Covers 𝒥 i k) : Peel 𝒥 univ := by
  have base : Peel 𝒥 (univ.erase i₀) :=
    Peel.base _ fun i hi k hk ↦ hcov i k hk (Finset.ne_of_mem_erase hi)
  have h := Peel.step (univ.erase i₀) ∅ i₀ base (Or.inl rfl)
    fun i _ hi ↦ Finset.mem_erase.mpr ⟨hi, mem_univ i⟩
  simpa using h

end PolicyIdentification.Active

namespace PolicyIdentification.Execution

open ProgramEquilibrium Finset
open scoped ENNReal BigOperators

variable {n : ℕ} {p : ℝ}

/-- **Peelable designs, for interpreter runs.** -/
theorem interpreter_design_peel (𝒥 : Finset (Finset (Fin n))) (hP : Active.Peel 𝒥 univ)
    (missing : ¬ Active.PairCondition 𝒥) (hp0 : 0 < p) (hp1 : p < 1)
    (t r : ℕ) :
    RunIdentifies 𝒥 p t r ↔
        2 ≤ t ∧ (2 ≤ r ∨ (1 ≤ r ∧ p ≤ 1/3)) := by
  simp only [RunIdentifies, designRunAgree_iff]
  exact Active.design_peel_iff 𝒥 hP missing hp0 hp1 t r

end PolicyIdentification.Execution
