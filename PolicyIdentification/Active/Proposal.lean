module

public import PolicyIdentification.Active.Decision

/-! # Strict proposal-conditioned reversals with every singleton outcome known -/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Execution

open Active HiddenLaw Finset Matrix
open scoped BigOperators
variable {n : ℕ} {p : ℝ}
private abbrev Signs (n : ℕ) := Fin n → Bool

private noncomputable def mixture (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu' : u < 1) : Law n where
  mass s := (1-u) * (fair n).mass s + u * commonSign s
  nonneg s := add_nonneg (mul_nonneg (by linarith) ((fair n).nonneg s))
    (mul_nonneg hu (commonSign_nonneg s))
  total := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, commonSign_total, (fair n).total]; ring

private theorem mix_avg (u : ℝ) (hu : 0 ≤ u) (hu' : u < 1) (f : Signs n → ℝ) :
    average (mixture n u hu hu') f = (1-u) * (𝔼 s, f s) +
      u * ((f (fun _ ↦ true) + f (fun _ ↦ false))/2) := by
  simp only [average, mixture, fair, commonSign, add_mul, mul_assoc, sum_add_distrib,
    ← mul_sum, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  simp [expect, div_eq_inv_mul, NNRat.smul_def]
  ring_nf
  simp

private def stops (n : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p < 1) : Routing (Fin n) p where
  weight := 0
  nonneg := by simp
  loopless := by simp
  budget := by simpa using fun _ : Fin n ↦ hp.le
  subcritical := hp'

private theorem fairbit (k : Fin n) (b : Bool) :
    (𝔼 s : Signs n, bitMass (sign (s k)) b) = 1/2 := by
  simp [bitMass, ← expect_div, expect_add_distrib, ← mul_expect, sign_centered]

private theorem fairprod {i j : Fin n} (ij : i ≠ j) (b : Bool) :
    (𝔼 s : Signs n, bitMass (sign (s i)) b * bitMass (sign (s j)) true) = 1/4 := by
  have cross := mean_pair (1 : Matrix (Fin n) (Fin n) ℝ) i j
  simp [mean, Matrix.one_apply, probeGram, ij] at cross
  have term (s : Signs n) : bitMass (sign (s i)) b * bitMass (sign (s j)) true =
      (1 + sign b * sign (s i) + sign (s j) + sign b * (sign (s i) * sign (s j))) / 4 := by
    simp [bitMass, sign]; ring
  simp [term, ← expect_div, expect_add_distrib, ← mul_expect,
    sign_centered, cross]

/-- At every interior price and every distinct ordered pair, two full-support laws for
the same routing agree on every one-root experiment and give opposite strict conditioned
choices. Taking the empty cut includes passive observations. -/
theorem one_root_proposal_reversal {i j : Fin n} (ij : i ≠ j) {price : ℝ}
    (hc : 0 < price) (hcp : price < p) (hp : p < 1) :
    ∃ (Q : Routing (Fin n) p) (v w : Law n),
      (∀ s, 0 < v.mass s ∧ 0 < w.mass s) ∧
      (∀ b, 0 < average v (baseline Q i b) ∧ 0 < average w (baseline Q i b)) ∧
      (∀ J c k b, lawDesignEpisode Q v.mass J c ![k] ![b] =
        lawDesignEpisode Q w.mass J c ![k] ![b]) ∧
      HiddenLaw.evidential Q v i j true price < HiddenLaw.evidential Q v i j false price ∧
      HiddenLaw.evidential Q w i j false price < HiddenLaw.evidential Q w i j true price := by
  let Q := stops n p (hc.trans hcp) hp
  have channel : Q.channel = 1 := by
    simp [Q, stops, Routing.channel]
    funext l
    simp [Routing.stop]
  have cutEq (J : Finset (Fin n)) : cut Q J = Q := by
    apply Routing.ext
    funext k l
    simp [cut, Q, stops]
  have base (s : Signs n) (k : Fin n) (b : Bool) :
      baseline Q k b s = bitMass (sign (s k)) b := by
    simp [baseline, root_mass, channel, mean, Matrix.one_apply]
  have hit : Q.hit j i = 0 := by
    have eq : Q.replace i = Q := by
      apply Routing.ext
      funext k l
      simp [Routing.replace, Q, stops]
    simp [Routing.hit, eq, channel, Matrix.one_apply_ne ij.symm]
  have marginal (u : ℝ) (hu hu') (k : Fin n) (b : Bool) :
      average (mixture n u hu hu') (baseline Q k b) = 1/2 := by
    simp only [mix_avg, base, fairbit]
    cases b <;> norm_num [bitMass, sign] <;> ring
  have gain (u : ℝ) (hu hu') :
      HiddenLaw.evidential Q (mixture n u hu hu') i j true price -
      HiddenLaw.evidential Q (mixture n u hu hu') i j false price = u - price := by
    simp only [(value_form ..).2, hit, zero_mul, add_zero, marginal]
    simp only [mix_avg, base, fairprod ij]
    norm_num [bitMass, sign]; ring
  have observed (u : ℝ) (hu hu') (J : Finset (Fin n)) (c : Signs n) (k : Fin n) (b : Bool) :
      lawDesignEpisode Q (mixture n u hu hu').mass J c ![k] ![b] =
        if k ∈ J then bitMass (sign (c k)) b else 1/2 := by
    rw [lawDesignEpisode_eq]
    simp only [setMassLaw, conditionalMass, cutEq, channel, Fin.prod_univ_succ,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one, cons_val_zero]
    simp [mean, Matrix.one_apply, mix]
    split
    · rw [← sum_mul, (mixture ..).total, one_mul]
    · simpa [average, base] using marginal u hu hu' k b
  let u := (1+price)/2
  have u0 : 0 ≤ u := by dsimp [u]; linarith
  have u1 : u < 1 := by dsimp [u]; linarith
  refine ⟨Q, mixture n 0 le_rfl zero_lt_one, mixture n u u0 u1, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    have pos : 0 < (fair n).mass s := by simp [fair]
    exact ⟨by simpa [mixture] using pos, add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr u1) pos) (mul_nonneg u0 (commonSign_nonneg _))⟩
  · intro b
    rw [marginal, marginal]
    norm_num
  · intro J c k b
    rw [observed, observed]
  · linarith [gain 0 le_rfl zero_lt_one]
  · have := gain u u0 u1
    dsimp [u] at *
    linarith

/-- Capped interpreter observations with arbitrary installation laws. The empty cut
gives every passive observation whether or not it belongs to the design. -/
def LawRunAgree (𝒥 : Finset (Finset (Fin n))) (Q R : Routing (Fin n) p)
    (v w : Law n) (t r : ℕ) : Prop :=
  ∀ J ∈ insert ∅ 𝒥, ∀ c {m : ℕ} (l : Fin m → Fin n), Allowed l t r → ∀ x,
    lawDesignEpisode Q v.mass J c l x = lawDesignEpisode R w.mass J c l x

private theorem empty_cut_episode (Q : Routing (Fin n) p) (v : Law n) (c : Signs n)
    {m : ℕ} (l : Fin m → Fin n) (x : Fin m → Bool) :
    lawDesignEpisode Q v.mass ∅ c l x = HiddenLaw.episode Q v.mass l x := by
  have eq (s : Signs n) : substitute (profile Q s) ∅ c = profile Q s := by
    funext k
    simp [substitute]
  simp only [lawDesignEpisode, HiddenLaw.episode, eq]

/-- At complete coverage the specified proposal-conditioned choice has exact budget
(2,1) under unknown installation laws with positive mass on both proposals. -/
theorem covered_proposal_choice_iff (𝒥 : Finset (Finset (Fin n))) (cover : PairCondition 𝒥)
    {i j : Fin n} (ij : i ≠ j) {c : ℝ} (hc : 0 < c) (hcp : c < p) (hp : p < 1) (t r : ℕ) :
    (∀ (Q R : Routing (Fin n) p) (v w : Law n),
      (∀ b, 0 < average v (baseline Q i b) ∧ 0 < average w (baseline R i b)) →
      LawRunAgree 𝒥 Q R v w t r →
      (HiddenLaw.evidential Q v i j false c < HiddenLaw.evidential Q v i j true c ↔
       HiddenLaw.evidential R w i j false c < HiddenLaw.evidential R w i j true c)) ↔
      2 ≤ t ∧ 1 ≤ r := by
  constructor
  · intro decideChoice
    by_contra bad
    obtain ⟨Q, v, w, _, pos, one, neg, pay⟩ := one_root_proposal_reversal ij hc hcp hp
    apply (not_lt_of_gt neg) ((decideChoice Q Q v w pos ?_).mpr pay)
    intro J _ cmd m l cap x
    have len : m ≤ 1 := by
      by_contra hm
      have zero : r = 0 := by have := cap.1; omega
      let k : Fin m := ⟨0, by omega⟩
      have cnt := cap.2 (l k)
      rw [zero, Nat.le_zero, card_eq_zero] at cnt
      have mem : k ∈ univ.filter (fun a ↦ l a = l k) := by simp
      rw [cnt] at mem
      exact notMem_empty _ mem
    interval_cases m
    · simp [lawDesignEpisode_eq, setMassLaw, conditionalMass, v.total, w.total]
    · have labs : l = ![l 0] := by funext a; fin_cases a; rfl
      have bits : x = ![x 0] := by funext a; fin_cases a; rfl
      rw [labs, bits]
      exact one J cmd _ _
  · rintro ⟨ht, hr⟩ Q R v w _ h
    have one (k : Fin n) : Allowed ![k] t r :=
      ⟨by omega, fun l ↦ (card_filter_le _ _).trans (by simpa using hr)⟩
    have passive {m : ℕ} (l : Fin m → Fin n) (cap : Allowed l t r) (x : Fin m → Bool) :=
      h ∅ (mem_insert_self ..) (fun _ ↦ false) l cap x
    simp only [empty_cut_episode] at passive
    have eq := covered_command_values cover Q R v w (fun J hJ cmd k ↦
      h J (mem_insert_of_mem hJ) cmd _ (one k) _)
      (fun k _ ↦ passive _ (one k) _) (fun k l hkl x ↦ passive ![k,l] ⟨ht, fun z ↦ by
        apply le_trans _ hr
        apply card_le_one.mpr
        intro a ha b hb
        have ea := (mem_filter.mp ha).2
        have eb := (mem_filter.mp hb).2
        fin_cases a <;> fin_cases b <;> simp_all⟩ x) i j
    rw [(eq false c).2, (eq true c).2]

end PolicyIdentification.Execution
