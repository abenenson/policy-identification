module

public import PolicyIdentification.Active.AnyLaw

/-!
# Without the pair condition some installation law defeats every budget

If the design never substitutes `a` while `b` is observed, let all players share one fair sign.
Then a call from `b` into `a` changes no answer law: when neither is substituted both return the
common sign, and when `b` is substituted its calls are gone. No list of any length, passive or
substituted, separates the two networks. The pair condition is therefore necessary for recovery uniformly over all
installation laws. Particular correlated laws can still permit passive recovery.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Active

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Passive law of a fixed root list when the hidden signs follow the weights `w`. -/
noncomputable def passiveMassLaw (Q : Routing ι p) (w : (ι → Bool) → ℝ) {K : Type*} [Fintype K]
    (labels : K → ι) (bits : K → Bool) : ℝ :=
  ∑ s, w s * conditionalMass Q.channel s labels bits

/-- If the installed signs of `a` and `b` coincide, a call from `b` to `a` changes no
conditional mean. -/
theorem pairNet_mean_of_eq (b a : ι) (hba : b ≠ a) (hp0 : 0 < p) (hp1 : p < 1) (s : ι → Bool)
    (hs : s a = s b) (j : ι) :
    mean (pairNet b a hba p 0 hp0.le le_rfl le_rfl hp0.le hp1).channel s j =
      mean (pairNet b a hba 0 0 le_rfl le_rfl hp0.le hp0.le hp1).channel s j := by
  change ((pairNet b a hba p 0 hp0.le le_rfl le_rfl hp0.le hp1).channel *ᵥ (sign ∘ s)) j =
    ((pairNet b a hba 0 0 le_rfl le_rfl hp0.le hp0.le hp1).channel *ᵥ (sign ∘ s)) j
  rw [pairNet_reward, pairNet_reward]
  by_cases hj : j = b
  · simp only [hj, ↓reduceIte, Function.comp_apply, hs]
    ring
  · by_cases hj' : j = a
    · simp [hj', Ne.symm hba]
    · simp [hj, hj']

/-- **No budget helps.** If `a` is never substituted while `b` is observed, and the installation
law gives `a` and `b` the same sign, then two different routings have identical laws for every
list of every length, passive or substituted. -/
theorem exists_common_sign_witness {𝒥 : Finset (Finset ι)} {a b : ι} (hab : a ≠ b)
    (hunc : ∀ J ∈ 𝒥, a ∈ J → b ∈ J) (hp0 : 0 < p) (hp1 : p < 1) (w : (ι → Bool) → ℝ)
    (hw : ∀ s, w s ≠ 0 → s a = s b) :
    ∃ Q R : Routing ι p, Q.weight ≠ R.weight ∧
      (∀ {m : ℕ} (labels : Fin m → ι) (bits : Fin m → Bool),
        passiveMassLaw Q w labels bits = passiveMassLaw R w labels bits) ∧
      ∀ J ∈ 𝒥, ∀ (c : ι → Bool) {m : ℕ} (labels : Fin m → ι) (bits : Fin m → Bool),
        setMassLaw Q w J c labels bits = setMassLaw R w J c labels bits := by
  have hba : b ≠ a := Ne.symm hab
  refine ⟨pairNet b a hba p 0 hp0.le le_rfl le_rfl hp0.le hp1,
    pairNet b a hba 0 0 le_rfl le_rfl hp0.le hp0.le hp1, fun h ↦ ?_, ?_, ?_⟩
  · have e := congrFun (congrFun h b) a
    rw [pairNet_weight_xy, pairNet_weight_xy] at e
    exact hp0.ne' e
  · intro m labels bits
    unfold passiveMassLaw
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hws : w s = 0
    · rw [hws, zero_mul, zero_mul]
    · have e : conditionalMass (pairNet b a hba p 0 hp0.le le_rfl le_rfl hp0.le hp1).channel s
          labels bits = conditionalMass
            (pairNet b a hba 0 0 le_rfl le_rfl hp0.le hp0.le hp1).channel s labels bits := by
        unfold conditionalMass
        exact Finset.prod_congr rfl fun j _ ↦ by
          rw [pairNet_mean_of_eq b a hba hp0 hp1 s (hw s hws)]
      rw [e]
  · intro J hJ c m labels bits
    unfold setMassLaw
    by_cases hb : b ∈ J
    · have heq : cut (pairNet b a hba p 0 hp0.le le_rfl le_rfl hp0.le hp1) J =
          cut (pairNet b a hba 0 0 le_rfl le_rfl hp0.le hp0.le hp1) J := by
        apply Routing.ext
        funext i j
        by_cases hi : i ∈ J
        · simp [cut, hi]
        · have hib : i ≠ b := fun e ↦ hi (e ▸ hb)
          simp [cut, hi, pairNet, hib]
      simp only [heq]
    · have ha : a ∉ J := fun ha ↦ hb (hunc J hJ ha)
      have iso (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxp : x ≤ p) (hyp : y ≤ p) :
          cut (pairNet b a hba x y hx hy hxp hyp hp1) J = pairNet b a hba x y hx hy hxp hyp hp1 :=
        cut_eq_of_isolated fun k hk ↦ pairNet_isolated b a hba x y hx hy hxp hyp hp1
          (fun e ↦ hb (e ▸ hk)) (fun e ↦ ha (e ▸ hk))
      rw [iso, iso]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hws : w s = 0
      · rw [hws, zero_mul, zero_mul]
      · have hmix : mix J c s a = mix J c s b := by simp [mix, ha, hb, hw s hws]
        have e : conditionalMass (pairNet b a hba p 0 hp0.le le_rfl le_rfl hp0.le hp1).channel
            (mix J c s) labels bits = conditionalMass
              (pairNet b a hba 0 0 le_rfl le_rfl hp0.le hp0.le hp1).channel (mix J c s)
                labels bits := by
          unfold conditionalMass
          exact Finset.prod_congr rfl fun j _ ↦ by
            rw [pairNet_mean_of_eq b a hba hp0 hp1 (mix J c s) hmix]
        rw [e]

/-- All players share one fair sign. -/
noncomputable def commonSign : (ι → Bool) → ℝ :=
  fun s ↦ (if s = fun _ ↦ true then 1 / 2 else 0) + (if s = fun _ ↦ false then 1 / 2 else 0)

omit [DecidableEq ι] in
theorem commonSign_nonneg (s : ι → Bool) : 0 ≤ commonSign s := by
  unfold commonSign
  split_ifs <;> norm_num

theorem commonSign_total : ∑ s : ι → Bool, commonSign s = 1 := by
  unfold commonSign
  rw [Finset.sum_add_distrib]
  simp
  norm_num

omit [DecidableEq ι] in
theorem commonSign_support {s : ι → Bool} (h : commonSign s ≠ 0) (a b : ι) : s a = s b := by
  unfold commonSign at h
  by_cases hT : s = fun _ ↦ true
  · rw [hT]
  · by_cases hF : s = fun _ ↦ false
    · rw [hF]
    · simp [hT, hF] at h

/-- **Law-free identification is the pair condition.** Single substituted runs identify the
routing under every installation law exactly when every ordered pair is covered. -/
theorem law_free_iff (𝒥 : Finset (Finset ι)) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ w : (ι → Bool) → ℝ, (∀ s, 0 ≤ w s) → ∑ s, w s = 1 → ∀ Q R : Routing ι p,
      (∀ J ∈ 𝒥, ∀ (c : ι → Bool) (j : ι),
        setMassLaw Q w J c ![j] ![true] = setMassLaw R w J c ![j] ![true]) →
          Q.weight = R.weight) ↔
      ∀ a b, a ≠ b → ∃ J ∈ 𝒥, a ∈ J ∧ b ∉ J := by
  constructor
  · intro identify a b hab
    by_contra hno
    have hunc : ∀ J ∈ 𝒥, a ∈ J → b ∈ J := by
      intro J hJ ha
      by_contra hb
      exact hno ⟨J, hJ, ha, hb⟩
    obtain ⟨Q, R, hne, -, hsub⟩ := exists_common_sign_witness hab hunc hp0 hp1 commonSign
      (fun s hs ↦ commonSign_support hs a b)
    exact hne (identify commonSign commonSign_nonneg commonSign_total Q R
      (fun J hJ c j ↦ hsub J hJ c ![j] ![true]))
  · intro hcov w _ hw Q R h
    exact weight_eq_of_covered_any_law w w hw hw h hcov

end PolicyIdentification.Active
