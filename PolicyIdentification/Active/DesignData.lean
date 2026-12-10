module

public import PolicyIdentification.Active.Designs

/-!
# Designs of simultaneous substitutions: laws, witnesses and cutoffs

The observer's data for a design `𝒥` are the exact laws of permitted lists, run passively or
after substituting constants of her choice for the programs of all players of one set `J ∈ 𝒥`.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Active

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Installation after substituting the constants `c` on `J`. -/
def mix (J : Finset ι) (c s : ι → Bool) : ι → Bool := fun i ↦ if i ∈ J then c i else s i

/-- Law of a fixed root list after substituting the constants `c` for the programs of `J`. The
remaining signs stay fair and independent. -/
noncomputable def setMass (Q : Routing ι p) (J : Finset ι) (c : ι → Bool) {K : Type*}
    [Fintype K] (labels : K → ι) (bits : K → Bool) : ℝ :=
  𝔼 s, conditionalMass (cut Q J).channel (mix J c s) labels bits

/-- Equality of every permitted fixed-list law: passively, and after each substitution of
constants on a set of the design. -/
def DesignAgree (𝒥 : Finset (Finset ι)) (Q R : Routing ι p) (t r : ℕ) : Prop :=
  PolicyIdentification.Agree Q.channel R.channel t r ∧
    ∀ J ∈ 𝒥, ∀ (c : ι → Bool) {m : ℕ} (labels : Fin m → ι), Allowed labels t r →
      ∀ bits, setMass Q J c labels bits = setMass R J c labels bits

theorem sign_centered (h : ι) : (𝔼 s : ι → Bool, sign (s h)) = 0 := by
  have e := mean_centered (1 : Matrix ι ι ℝ) h
  simpa [mean, Matrix.one_apply] using e

/-- One substituted run reads a signed sum of absorption probabilities. -/
theorem setMass_single (Q : Routing ι p) (J : Finset ι) (c : ι → Bool) (j : ι) :
    setMass Q J c ![j] ![true] =
      (1 + ∑ h, (cut Q J).channel j h * (if h ∈ J then sign (c h) else 0)) / 2 := by
  have split (s : ι → Bool) : mean (cut Q J).channel (mix J c s) j =
      ∑ h, (cut Q J).channel j h * (if h ∈ J then sign (c h) else 0) +
        ∑ h, (cut Q J).channel j h * (if h ∈ J then 0 else sign (s h)) := by
    unfold mean mix
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hh : h ∈ J <;> simp [hh]
  have zero : (𝔼 s : ι → Bool, ∑ h, (cut Q J).channel j h * (if h ∈ J then 0 else sign (s h))) =
      0 := by
    rw [Finset.expect_sum_comm]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [← Finset.mul_expect]
    by_cases hh : h ∈ J
    · simp [hh]
    · simp [hh, sign_centered]
  have h1 : setMass Q J c ![j] ![true] =
      𝔼 s, (1 + mean (cut Q J).channel (mix J c s) j) / 2 := by
    unfold setMass conditionalMass
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    simp [bitMass, sign]
  rw [h1]
  simp only [split, ← expect_div, expect_add_distrib, Fintype.expect_const, zero, add_zero]

/-- Single substituted runs identify the absorption probabilities into every set of the
design. -/
theorem DesignAgree.cut_eq {𝒥 : Finset (Finset ι)} {Q R : Routing ι p} {t r : ℕ}
    (h : DesignAgree 𝒥 Q R t r) (ht : 1 ≤ t) (hr : 1 ≤ r) {J : Finset ι} (hJ : J ∈ 𝒥) (j : ι)
    {k : ι} (hk : k ∈ J) : (cut Q J).channel j k = (cut R J).channel j k := by
  have allowed : Allowed ![j] t r :=
    ⟨ht, fun x ↦ (card_filter_le _ _).trans (by simpa using hr)⟩
  have e1 := h.2 J hJ (fun i ↦ decide (i = k)) ![j] allowed ![true]
  have e0 := h.2 J hJ (fun _ ↦ false) ![j] allowed ![true]
  rw [setMass_single, setMass_single] at e1 e0
  have diff (P : Routing ι p) :
      (∑ h, (cut P J).channel j h * (if h ∈ J then sign (decide (h = k)) else 0)) -
        ∑ h, (cut P J).channel j h * (if h ∈ J then sign false else 0) =
          2 * (cut P J).channel j k := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp [hk, sign]
      ring
    · intro h _ hh
      by_cases hJ' : h ∈ J <;> simp [hJ', hh, sign]
    · simp
  have dq := diff Q
  have dr := diff R
  linarith

/-- **Upper bound for designs.** If no three players are mutual twins, two runs with a repeat
identify the routing. -/
theorem weight_eq_of_design {𝒥 : Finset (Finset ι)} {Q R : Routing ι p} {t r : ℕ}
    (h : DesignAgree 𝒥 Q R t r) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (hm : ∀ x y z, Twin 𝒥 x y → Twin 𝒥 x z → x = y ∨ x = z ∨ y = z) : Q.weight = R.weight := by
  apply Q.weight_eq_of_channel_eq
  have passive : PolicyIdentification.Agree Q.channel R.channel t r := h.1
  exact channel_eq_of_twins Q R 𝒥 (passive.gram_eq ht hr)
    (fun J hJ j k hk ↦ h.cut_eq (by omega) (by omega) hJ j hk) hm

namespace Isolated

variable {Q : Routing ι p} {k : ι}

theorem channel_col (h : Isolated Q k) (j : ι) : Q.channel j k = if j = k then 1 else 0 := by
  have e := h.hit j
  rwa [Routing.hit, h.replace_eq] at e

theorem channel_row (h : Isolated Q k) (l : ι) : Q.channel k l = if k = l then 1 else 0 := by
  have e := Q.channel_entry k l
  have row : ∀ j, Q.weight k j = 0 := fun j ↦ (h j).1
  have stop : Q.stop k = 1 := by simp [Routing.stop, row]
  simpa [row, stop] using e

end Isolated

theorem cut_eq_of_isolated {Q : Routing ι p} {J : Finset ι} (hJ : ∀ k ∈ J, Isolated Q k) :
    cut Q J = Q := by
  apply Routing.ext
  funext j l
  by_cases hj : j ∈ J
  · simp [cut, hj, (hJ j hj l).1]
  · simp [cut, hj]

/-- Substituting isolated players changes only their own answers. -/
theorem mean_mix_of_isolated {Q : Routing ι p} {J : Finset ι} (hJ : ∀ k ∈ J, Isolated Q k)
    (c s : ι → Bool) (j : ι) :
    mean Q.channel (mix J c s) j = if j ∈ J then sign (c j) else mean Q.channel s j := by
  unfold mean
  by_cases hj : j ∈ J
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · rw [(hJ j hj).channel_row, ite_eq_left rfl, one_mul]
      simp [mix, hj]
    · intro h _ hh
      rw [(hJ j hj).channel_row, ite_eq_right (Ne.symm hh), zero_mul]
    · simp
  · rw [ite_eq_right hj]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hh : h ∈ J
    · have hne : j ≠ h := fun e ↦ hj (e ▸ hh)
      rw [(hJ h hh).channel_col, ite_eq_right hne, zero_mul, zero_mul]
    · simp [mix, hh]

theorem setMass_isolated {Q : Routing ι p} {J : Finset ι} (hJ : ∀ k ∈ J, Isolated Q k)
    (c : ι → Bool) {m : ℕ} (labels : Fin m → ι) (bits : Fin m → Bool) :
    setMass Q J c labels bits =
      (∏ j ∈ univ.filter (fun j ↦ labels j ∈ J), bitMass (sign (c (labels j))) (bits j)) *
        𝔼 s, ∏ j ∈ univ.filter (fun j ↦ ¬ labels j ∈ J),
          bitMass (mean Q.channel s (labels j)) (bits j) := by
  unfold setMass conditionalMass
  rw [cut_eq_of_isolated hJ, Finset.mul_expect]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j ↦ labels j ∈ J)]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [mean_mix_of_isolated hJ, ite_eq_left (Finset.mem_filter.mp hj).2]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [mean_mix_of_isolated hJ, ite_eq_right (Finset.mem_filter.mp hj).2]

/-- Passive agreement extends to a design whose every set either produces the same cut network
on both sides or consists of players isolated on both sides. -/
theorem designAgree_of_passive {𝒥 : Finset (Finset ι)} {Q R : Routing ι p} {t r : ℕ}
    (h : PolicyIdentification.Agree Q.channel R.channel t r)
    (h𝒥 : ∀ J ∈ 𝒥, cut Q J = cut R J ∨ (∀ k ∈ J, Isolated Q k ∧ Isolated R k)) :
    DesignAgree 𝒥 Q R t r := by
  refine ⟨h, fun J hJ c m labels cap bits ↦ ?_⟩
  rcases h𝒥 J hJ with heq | hiso
  · simp only [setMass, heq]
  · rw [setMass_isolated (fun k hk ↦ (hiso k hk).1), setMass_isolated (fun k hk ↦ (hiso k hk).2),
      sub_agree h labels cap bits]

/-- **Two twins.** If some two players are twins and no three are, two runs with a repeat are
necessary and sufficient. -/
theorem design_two {𝒥 : Finset (Finset ι)} {x y : ι} (hxy : x ≠ y) (txy : Twin 𝒥 x y)
    (hm : ∀ x y z, Twin 𝒥 x y → Twin 𝒥 x z → x = y ∨ x = z ∨ y = z) (hp0 : 0 < p)
    (hp1 : p < 1) (t r : ℕ) :
    (∀ Q R : Routing ι p, DesignAgree 𝒥 Q R t r → Q.weight = R.weight) ↔ 2 ≤ t ∧ 2 ≤ r := by
  constructor
  · intro identify
    by_contra hbad
    have low : t ≤ 1 ∨ r ≤ 1 := by omega
    have passive : PolicyIdentification.Agree
        (pairNet x y hxy p 0 hp0.le le_rfl le_rfl hp0.le hp1).channel
        (pairNet x y hxy 0 p le_rfl hp0.le hp0.le le_rfl hp1).channel t r := by
      rcases low with ht | hr
      · exact passive_agree_low _ _ (Or.inl ht)
      · refine agree_of_pair hxy (fun i hx hy ↦ pairNet_isolated x y hxy _ _ _ _ _ _ hp1 hx hy)
          (fun i hx hy ↦ pairNet_isolated x y hxy _ _ _ _ _ _ hp1 hx hy) ?_ hr
        rw [pairNet_gram, pairNet_gram]
        simp
    have h := identify _ _ (designAgree_of_passive passive fun J hJ ↦ by
      by_cases hx : x ∈ J
      · left
        have hy : y ∈ J := (txy J hJ).mp hx
        apply Routing.ext
        funext i j
        by_cases hi : i ∈ J
        · simp [cut, hi]
        · have hix : i ≠ x := fun e ↦ hi (e ▸ hx)
          have hiy : i ≠ y := fun e ↦ hi (e ▸ hy)
          simp [cut, hi, pairNet, hix, hiy]
      · right
        have hy : y ∉ J := fun hy ↦ hx ((txy J hJ).mpr hy)
        intro k hk
        have hkx : k ≠ x := fun e ↦ hx (e ▸ hk)
        have hky : k ≠ y := fun e ↦ hy (e ▸ hk)
        exact ⟨pairNet_isolated x y hxy _ _ _ _ _ _ hp1 hkx hky,
          pairNet_isolated x y hxy _ _ _ _ _ _ hp1 hkx hky⟩)
    have e := congrFun (congrFun h x) y
    rw [pairNet_weight_xy, pairNet_weight_xy] at e
    exact hp0.ne' e
  · rintro ⟨ht, hr⟩ Q R h
    exact weight_eq_of_design h ht hr hm

/-- **Three twins.** If three players are mutual twins, the design does not lower the passive
cutoff. -/
theorem design_three {𝒥 : Finset (Finset ι)} {x y z : ι} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (txy : Twin 𝒥 x y) (txz : Twin 𝒥 x z) (hp0 : 0 < p) (hp1 : p < 1)
    (t r : ℕ) :
    (∀ Q R : Routing ι p, DesignAgree 𝒥 Q R t r → Q.weight = R.weight) ↔ 4 ≤ t ∧ 3 ≤ r := by
  classical
  constructor
  · intro identify
    by_contra hbad
    have low : t ≤ 3 ∨ r ≤ 2 := by omega
    let e : Fin 3 → ι := ![x, y, z]
    have einj : Function.Injective e := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [e]
    let u : Fin 3 ⊕ ↥(Set.range e)ᶜ ≃ ι :=
      ((Equiv.ofInjective e einj).sumCongr (Equiv.refl _)).trans
        (Equiv.Set.sumCompl (Set.range e))
    have ul (i : Fin 3) : u (.inl i) = e i := by simp [u]
    have weight_inr (bb : Bool) (w : ↥(Set.range e)ᶜ) (j : ι) :
        (Triangle.route u hp0.le le_rfl hp1 bb).weight (u (.inr w)) j = 0 := by
      simp [Triangle.route]
    have iso (bb : Bool) (w : ↥(Set.range e)ᶜ) :
        Isolated (Triangle.route u hp0.le le_rfl hp1 bb) (u (.inr w)) := by
      intro j
      refine ⟨weight_inr bb w j, ?_⟩
      obtain ⟨v, rfl⟩ := u.surjective j
      cases v <;> simp [Triangle.route]
    have h := identify _ _ (designAgree_of_passive (Triangle.agree u hp0.le le_rfl hp1 low)
      fun J hJ ↦ by
        by_cases hx : x ∈ J
        · left
          have hy : y ∈ J := (txy J hJ).mp hx
          have hz : z ∈ J := (txz J hJ).mp hx
          have emem : ∀ i, e i ∈ J := by
            intro i
            fin_cases i
            · exact hx
            · exact hy
            · exact hz
          apply Routing.ext
          funext i j
          by_cases hi : i ∈ J
          · simp [cut, hi]
          · obtain ⟨v, rfl⟩ := u.surjective i
            cases v with
            | inl a => exact absurd (ul a ▸ emem a) hi
            | inr w => simp only [cut, hi, ↓reduceIte, weight_inr]
        · right
          have hy : y ∉ J := fun hy ↦ hx ((txy J hJ).mpr hy)
          have hz : z ∉ J := fun hz ↦ hx ((txz J hJ).mpr hz)
          have enot : ∀ i, e i ∉ J := by
            intro i
            fin_cases i
            · exact hx
            · exact hy
            · exact hz
          intro k hk
          obtain ⟨v, rfl⟩ := u.surjective k
          cases v with
          | inl a => exact absurd hk (ul a ▸ enot a)
          | inr w => exact ⟨iso false w, iso true w⟩)
    exact Triangle.different u hp0.le le_rfl hp1 hp0 h
  · rintro ⟨ht, hr⟩ Q R h
    have passive : PolicyIdentification.Agree Q.channel R.channel t r := h.1
    exact weight_eq_of_agree Q R ht hr passive

end PolicyIdentification.Active
