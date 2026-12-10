module

public import PolicyIdentification.Active.OneUntouched
public import PolicyIdentification.Active.Pair
public import PolicyIdentification.HiddenLaw

/-!
# The intervention ladder

Let `I` be the set of players whose program the observer may replace by a constant, one player
per episode, and let `u = #Iᶜ` be the number of untouched players. Passive lists are always
permitted. The exact laws of all experiments with at most `t` runs per episode and at most `r`
at one player identify the routing exactly when

* `u = 0`: `1 ≤ t` and `1 ≤ r`;
* `u = 1`: `2 ≤ t`, and `2 ≤ r` or (`1 ≤ r` and `p ≤ 1/3`);
* `u = 2`: `2 ≤ t` and `2 ≤ r`;
* `u ≥ 3`: `4 ≤ t` and `3 ≤ r`, the passive cutoff.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Active

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Below two runs, or with no run allowed at any player, a call into an untouched player
is invisible. -/
theorem exists_low_witness {I : Finset ι} {x z : ι} (hxz : x ≠ z) (hz : z ∉ I) (hp0 : 0 < p)
    (hp1 : p < 1) {t r : ℕ} (low : t ≤ 1 ∨ r = 0) :
    ∃ Q R : Routing ι p, Q.weight ≠ R.weight ∧ SingleAgree I Q R t r := by
  refine ⟨pairNet x z hxz p 0 hp0.le le_rfl le_rfl hp0.le hp1,
    pairNet x z hxz 0 0 le_rfl le_rfl hp0.le hp0.le hp1, fun h ↦ ?_,
    agree_of_passive (passive_agree_low _ _ low) fun k hk ↦ ?_⟩
  · have e := congrFun (congrFun h x) z
    rw [pairNet_weight_xy, pairNet_weight_xy] at e
    exact hp0.ne' e
  · by_cases hkx : k = x
    · left
      rw [hkx]
      exact pairNet_replace_eq x z hxz p 0 0 hp0.le le_rfl le_rfl le_rfl hp0.le hp0.le hp1
    · have hkz : k ≠ z := fun h ↦ hz (h ▸ hk)
      exact Or.inr ⟨pairNet_isolated x z hxz _ _ _ _ _ _ hp1 hkx hkz,
        pairNet_isolated x z hxz _ _ _ _ _ _ hp1 hkx hkz⟩

/-- Above one third, two rates of calling into the untouched player have the same cross
covariance, so lists of distinct labels cannot separate them. -/
theorem exists_third_witness {I : Finset ι} {x z : ι} (hxz : x ≠ z) (hz : z ∉ I)
    (hp3 : 1/3 < p) (hp1 : p < 1) {t r : ℕ} (hr : r ≤ 1) :
    ∃ Q R : Routing ι p, Q.weight ≠ R.weight ∧ SingleAgree I Q R t r := by
  obtain ⟨b, hb3, hbp, hb25⟩ : ∃ b : ℝ, 1/3 < b ∧ b ≤ p ∧ b ≤ 2/5 :=
    ⟨min p (2/5), lt_min hp3 (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hb0 : 0 < b := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (3 * b - 1) / (b * (1 + b)) := ⟨_, rfl⟩
  have hden : 0 < b * (1 + b) := by positivity
  have key : a * (b * (1 + b)) = 3 * b - 1 := by
    rw [ha, div_mul_cancel₀ _ hden.ne']
  have ha0 : 0 < a := by
    rw [ha]
    exact div_pos (by linarith) hden
  have hab : a ≤ b := by
    rw [ha, div_le_iff₀ hden]
    have h1 : 0 ≤ 1 - 2 * b - b * b := by nlinarith
    have h2 : 0 ≤ (1 - b) * (1 - 2 * b - b * b) := mul_nonneg (by linarith) h1
    nlinarith
  refine ⟨pairNet x z hxz 0 b le_rfl hb0.le (hb0.le.trans hbp) hbp hp1,
    pairNet x z hxz a b ha0.le hb0.le (hab.trans hbp) hbp hp1, fun h ↦ ?_,
    agree_of_passive (agree_of_pair hxz
      (fun i hx hy ↦ pairNet_isolated x z hxz _ _ _ _ _ _ hp1 hx hy)
      (fun i hx hy ↦ pairNet_isolated x z hxz _ _ _ _ _ _ hp1 hx hy) ?_ hr) fun k hk ↦ ?_⟩
  · have e := congrFun (congrFun h x) z
    rw [pairNet_weight_xy, pairNet_weight_xy] at e
    exact ha0.ne e
  · rw [pairNet_gram, pairNet_gram]
    have hab1 : 1 - a * b ≠ 0 := by nlinarith
    rw [eq_div_iff (pow_ne_zero 2 hab1)]
    simp only [zero_mul, sub_zero, one_pow, add_zero, div_one, mul_one]
    linear_combination (-(a * (1 - b))) * key
  · by_cases hkx : k = x
    · left
      rw [hkx]
      exact pairNet_replace_eq x z hxz 0 a b le_rfl ha0.le hb0.le _ _ hbp hp1
    · have hkz : k ≠ z := fun h ↦ hz (h ▸ hk)
      exact Or.inr ⟨pairNet_isolated x z hxz _ _ _ _ _ _ hp1 hkx hkz,
        pairNet_isolated x z hxz _ _ _ _ _ _ hp1 hkx hkz⟩

/-- **No untouched player.** One run per episode identifies the routing. -/
theorem ladder_zero (hn : 1 < Fintype.card ι) (hp0 : 0 < p) (hp1 : p < 1) (t r : ℕ) :
    (∀ Q R : Routing ι p, SingleAgree univ Q R t r → Q.weight = R.weight) ↔ 1 ≤ t ∧ 1 ≤ r := by
  constructor
  · intro identify
    by_contra hlow
    obtain ⟨x, z, hxz⟩ := Fintype.one_lt_card_iff.mp hn
    have low : t = 0 ∨ r = 0 := by omega
    have h := identify (pairNet x z hxz p 0 hp0.le le_rfl le_rfl hp0.le hp1)
      (pairNet x z hxz 0 0 le_rfl le_rfl hp0.le hp0.le hp1) (agree_of_no_runs univ _ _ low)
    have e := congrFun (congrFun h x) z
    rw [pairNet_weight_xy, pairNet_weight_xy] at e
    exact hp0.ne' e
  · rintro ⟨ht, hr⟩ Q R h
    exact weight_eq_of_all h ht hr

/-- **One untouched player.** Two runs are needed. A repeat is needed exactly when some row
may call with probability above one third. -/
theorem ladder_one {I : Finset ι} (hI : #Iᶜ = 1) (hn : 1 < Fintype.card ι) (hp0 : 0 < p)
    (hp1 : p < 1) (t r : ℕ) :
    (∀ Q R : Routing ι p, SingleAgree I Q R t r → Q.weight = R.weight) ↔
      2 ≤ t ∧ (2 ≤ r ∨ (1 ≤ r ∧ p ≤ 1/3)) := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hI
  have hzI : z ∉ I := by
    have mem : z ∈ Iᶜ := by
      rw [hz]
      exact Finset.mem_singleton_self z
    exact Finset.mem_compl.mp mem
  obtain ⟨x, hxz⟩ : ∃ x, x ≠ z := by
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hn
    by_cases ha : a = z
    · exact ⟨b, fun hb ↦ hab (ha.trans hb.symm)⟩
    · exact ⟨a, ha⟩
  constructor
  · intro identify
    by_contra hbad
    by_cases low : t ≤ 1 ∨ r = 0
    · obtain ⟨Q, R, hne, hagree⟩ := exists_low_witness hxz hzI hp0 hp1 low
      exact hne (identify Q R hagree)
    · have ht : 2 ≤ t := by omega
      have hr1 : r ≤ 1 := by
        by_contra hr
        exact hbad ⟨ht, Or.inl (by omega)⟩
      have hp3 : 1/3 < p := by
        by_contra hp
        exact hbad ⟨ht, Or.inr ⟨by omega, not_lt.mp hp⟩⟩
      obtain ⟨Q, R, hne, hagree⟩ := exists_third_witness hxz hzI hp3 hp1 (t := t) hr1
      exact hne (identify Q R hagree)
  · rintro ⟨ht, hr | ⟨hr, hp⟩⟩ Q R h
    · exact weight_eq_of_two h (by omega) ht hr
    · exact weight_eq_of_one h (by omega) hp ht hr

/-- **Two untouched players.** Two runs with a repeat are necessary and sufficient. -/
theorem ladder_two {I : Finset ι} (hI : #Iᶜ = 2) (hp0 : 0 < p) (hp1 : p < 1) (t r : ℕ) :
    (∀ Q R : Routing ι p, SingleAgree I Q R t r → Q.weight = R.weight) ↔ 2 ≤ t ∧ 2 ≤ r := by
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hI
  have hout : ∀ k ∈ I, k ≠ x ∧ k ≠ y := by
    intro k hk
    have hx : x ∈ Iᶜ := by
      rw [hset]
      exact Finset.mem_insert_self x _
    have hy : y ∈ Iᶜ := by
      rw [hset]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    exact ⟨fun h ↦ Finset.mem_compl.mp hx (h ▸ hk), fun h ↦ Finset.mem_compl.mp hy (h ▸ hk)⟩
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
    have h := identify _ _ (agree_of_passive passive fun k hk ↦ Or.inr
      ⟨pairNet_isolated x y hxy _ _ _ _ _ _ hp1 (hout k hk).1 (hout k hk).2,
        pairNet_isolated x y hxy _ _ _ _ _ _ hp1 (hout k hk).1 (hout k hk).2⟩)
    have e := congrFun (congrFun h x) y
    rw [pairNet_weight_xy, pairNet_weight_xy] at e
    exact hp0.ne' e
  · rintro ⟨ht, hr⟩ Q R h
    exact weight_eq_of_two h (by omega) ht hr

/-- **Three or more untouched players.** Substitutions elsewhere do not lower the passive
cutoff: the two orientations of a triangle on untouched players remain indistinguishable. -/
theorem ladder_three {I : Finset ι} (hI : 3 ≤ #Iᶜ) (hp0 : 0 < p) (hp1 : p < 1) (t r : ℕ) :
    (∀ Q R : Routing ι p, SingleAgree I Q R t r → Q.weight = R.weight) ↔ 4 ≤ t ∧ 3 ≤ r := by
  classical
  constructor
  · intro identify
    by_contra hbad
    have low : t ≤ 3 ∨ r ≤ 2 := by omega
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card_iff.mp (show 2 < #Iᶜ by omega)
    let e : Fin 3 → ι := ![a, b, c]
    have einj : Function.Injective e := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [e]
    have emem : ∀ i, e i ∉ I := by
      intro i
      fin_cases i
      · exact Finset.mem_compl.mp ha
      · exact Finset.mem_compl.mp hb
      · exact Finset.mem_compl.mp hc
    let u : Fin 3 ⊕ ↥(Set.range e)ᶜ ≃ ι :=
      ((Equiv.ofInjective e einj).sumCongr (Equiv.refl _)).trans
        (Equiv.Set.sumCompl (Set.range e))
    have ul (i : Fin 3) : u (.inl i) = e i := by simp [u]
    have iso (bb : Bool) (k : ι) (hk : k ∈ I) :
        Isolated (Triangle.route u hp0.le le_rfl hp1 bb) k := by
      obtain ⟨w, rfl⟩ := u.surjective k
      cases w with
      | inl i => exact absurd hk (ul i ▸ emem i)
      | inr w =>
        intro j
        constructor
        · simp [Triangle.route]
        · obtain ⟨v, rfl⟩ := u.surjective j
          cases v <;> simp [Triangle.route]
    have h := identify _ _ (agree_of_passive (Triangle.agree u hp0.le le_rfl hp1 low)
      fun k hk ↦ Or.inr ⟨iso false k hk, iso true k hk⟩)
    exact Triangle.different u hp0.le le_rfl hp1 hp0 h
  · rintro ⟨ht, hr⟩ Q R h
    have passive : PolicyIdentification.Agree Q.channel R.channel t r := h.1
    exact weight_eq_of_agree Q R ht hr passive

/-- **The intervention ladder.** With `u = #Iᶜ` untouched players, the sharp budgets are
`(1,1)` at `u = 0`; `(2,1)` or `(2,2)` at `u = 1` according to whether `p ≤ 1/3`;
`(2,2)` at `u = 2`; and the passive `(4,3)` for every `u ≥ 3`. -/
theorem ladder (I : Finset ι) (hn : 1 < Fintype.card ι) (hp0 : 0 < p) (hp1 : p < 1)
    (t r : ℕ) :
    (∀ Q R : Routing ι p, SingleAgree I Q R t r → Q.weight = R.weight) ↔
      if #Iᶜ = 0 then 1 ≤ t ∧ 1 ≤ r
      else if #Iᶜ = 1 then 2 ≤ t ∧ (2 ≤ r ∨ (1 ≤ r ∧ p ≤ 1/3))
      else if #Iᶜ = 2 then 2 ≤ t ∧ 2 ≤ r
      else 4 ≤ t ∧ 3 ≤ r := by
  split_ifs with h0 h1 h2
  · have hI : I = univ := by
      ext k
      simp only [Finset.mem_univ, iff_true]
      by_contra hk
      have mem : k ∈ Iᶜ := Finset.mem_compl.mpr hk
      rw [Finset.card_eq_zero.mp h0] at mem
      exact Finset.notMem_empty k mem
    rw [hI]
    exact ladder_zero hn hp0 hp1 t r
  · exact ladder_one h1 hn hp0 hp1 t r
  · exact ladder_two h2 hp0 hp1 t r
  · exact ladder_three (by omega) hp0 hp1 t r

end PolicyIdentification.Active
