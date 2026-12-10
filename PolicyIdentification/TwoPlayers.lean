module

public import PolicyIdentification.Command

/-! # The two-player boundary

Pair moments recover the two labelled rows. Their difference has a known sign from
the strict column maximum. With one probe per label the two one-way networks agree.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.TwoPlayers

open Matrix Finset
open scoped BigOperators

variable {p : ℝ}
local notation "Net" => Routing (Fin 2) p

private theorem second_entry (Q : Net) (i : Fin 2) : Q.channel i 1 = 1 - Q.channel i 0 := by
  have h := Q.row_sum_channel i
  rw [Fin.sum_univ_two] at h
  linarith

private theorem pair_formula (Q : Net) (i j : Fin 2) :
    probeGram Q.channel i j = 2 * Q.channel i 0 * Q.channel j 0 -
      Q.channel i 0 - Q.channel j 0 + 1 := by
  simp only [probeGram, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, second_entry]
  ring

private theorem recover (Q R : Net) (h : probeGram Q.channel = probeGram R.channel) :
    Q.weight = R.weight := by
  let x := Q.channel 0 0
  let y := Q.channel 1 0
  let u := R.channel 0 0
  let v := R.channel 1 0
  have pairs (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) h
  simp only [pair_formula] at pairs
  have xx : 2*x*x-x-x+1 = 2*u*u-u-u+1 := pairs 0 0
  have xy : 2*x*y-x-y+1 = 2*u*v-u-v+1 := pairs 0 1
  have yy : 2*y*y-y-y+1 = 2*v*v-v-v+1 := pairs 1 1
  have hxy : y < x := Q.channel_lt_diag (by decide : (1 : Fin 2) ≠ 0)
  have huv : v < u := R.channel_lt_diag (by decide : (1 : Fin 2) ≠ 0)
  have sq : (x-y)^2 = (u-v)^2 := by nlinarith
  have diff : x-y = u-v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h
    · exact h
    · linarith
  have prod : (x-u)*(x-y) = 0 := by
    have hmul : u*(x-y) = u*(u-v) := congrArg (u * ·) diff
    nlinarith
  have hx := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr hxy.ne')
  have hx' : x = u := sub_eq_zero.mp hx
  have hy' : y = v := by linarith
  apply Q.weight_eq_of_channel_eq
  ext i j
  have col (k : Fin 2) : Q.channel k 0 = R.channel k 0 := by
    fin_cases k <;> first | exact hx' | exact hy'
  fin_cases j
  · exact col i
  · change Q.channel i 1 = R.channel i 1
    rw [second_entry, second_entry, col]

/-- A single edge of weight p, oriented away from the chosen source. -/
private def oneWay (hp : 0 < p) (hp' : p < 1) (src : Fin 2) : Net where
  weight i j := if i = src ∧ j ≠ src then p else 0
  nonneg _ _ := by split <;> positivity
  loopless _ := by simp
  budget i := by fin_cases src <;> fin_cases i <;> simp [Fin.sum_univ_two, hp.le]
  subcritical := hp'

private theorem oneWay_cross (hp : 0 < p) (hp' : p < 1) (src : Fin 2) :
    probeGram (oneWay hp hp' src).channel 0 1 = p := by
  let Q := oneWay hp hp' src
  have a := Q.channel_entry 0 0
  have b := Q.channel_entry 1 0
  rw [pair_formula]
  fin_cases src <;> norm_num [Routing.stop, Fin.sum_univ_two, Q, oneWay] at a b ⊢
  · rw [a, b]
    ring
  · rw [b, a]
    ring

private theorem oneWay_agree (hp : 0 < p) (hp' : p < 1) {t r : ℕ}
    (low : t ≤ 1 ∨ r ≤ 1) :
    Agree (oneWay hp hp' 0).channel (oneWay hp hp' 1).channel t r := by
  apply agree_of_powerMoments
  intro e ht hr
  rw [Fin.sum_univ_two] at ht
  have h₀ := hr 0
  have h₁ := hr 1
  have zero : e 0 = 0 ∨ e 0 = 1 := by omega
  have one : e 1 = 0 ∨ e 1 = 1 := by omega
  rcases zero with a | a <;> rcases one with b | b <;>
    simp [powerMoment, Fin.prod_univ_two, a, b, mean_centered, mean_pair, oneWay_cross]

/-- With exactly two players, the sharp total and per-label budgets are both two. -/
theorem interpreter_identification_iff (hp : 0 < p) (hp' : p < 1) (t r : ℕ) :
    (∀ Q R : Net, Execution.RunAgree Q R t r → Q.weight = R.weight) ↔ 2 ≤ t ∧ 2 ≤ r := by
  simp only [Execution.runAgree_iff]
  constructor
  · intro identify
    by_contra h
    have eq := identify _ _ (oneWay_agree hp hp' (t := t) (r := r) (by omega))
    have atEdge := congrArg (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ W 0 1) eq
    simp [oneWay, hp.ne'] at atEdge
  · rintro ⟨ht, hr⟩ Q R h
    exact recover Q R (h.gram_eq ht hr)

/-- The one-edge witness can have rational weight even when the budget is irrational. -/
theorem interpreter_identification_iff_rational (hp : 0 < p) (hp' : p < 1) (t r : ℕ) :
    (∀ Q R : Net, (∀ i j, ∃ w : ℚ, Q.weight i j = w) →
      (∀ i j, ∃ w : ℚ, R.weight i j = w) →
      Execution.RunAgree Q R t r → Q.weight = R.weight) ↔ 2 ≤ t ∧ 2 ≤ r := by
  constructor
  · intro identify
    by_contra h
    obtain ⟨a, ha, hap⟩ := exists_rat_btwn hp
    let smaller := oneWay ha (hap.trans hp')
    let witness (x : Fin 2) : Net := { smaller x with
      budget := fun i ↦ ((smaller x).budget i).trans hap.le
      subcritical := hp' }
    have rational (x i j : Fin 2) : ∃ w : ℚ, (witness x).weight i j = w := by
      by_cases edge : i = x ∧ j ≠ x
      · exact ⟨a, by simp [witness, smaller, oneWay, edge]⟩
      · exact ⟨0, by simp [witness, smaller, oneWay, edge]⟩
    have agree : Execution.RunAgree (witness 0) (witness 1) t r :=
      (Execution.runAgree_iff ..).mpr (oneWay_agree ha (hap.trans hp') (by omega))
    have eq := identify _ _ (rational 0) (rational 1) agree
    have atEdge := congrArg (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ W 0 1) eq
    simp [witness, smaller, oneWay, ha.ne'] at atEdge
  · intro high Q R _ _ agree
    exact ((interpreter_identification_iff hp hp' t r).mpr high) Q R agree

/-- On two loopless players the first call to the other label is the only route there. -/
theorem hit_eq_edge (Q : Net) {i j : Fin 2} (hij : i ≠ j) : Q.hit j i = Q.weight j i := by
  have root := (Q.replace i).channel_entry i i
  have other := (Q.replace i).channel_entry j i
  fin_cases i <;> fin_cases j <;> simp_all [Routing.hit, Routing.replace,
    Routing.stop, Fin.sum_univ_two, Q.loopless]

private theorem single_edge_iff {i j : Fin 2} (ij : i ≠ j) (hp : 0 < p) (hp' : p < 1)
    {c : ℝ} (hc : 0 ≤ c) (hcp : c < p) (t r : ℕ) :
    (∀ Q R : Net, Execution.RunAgree Q R t r → (c < Q.weight j i ↔ c < R.weight j i)) ↔
      2 ≤ t ∧ 2 ≤ r := by
  constructor
  · intro obs
    by_contra h
    have same := obs _ _ ((Execution.runAgree_iff ..).mpr
      (oneWay_agree hp hp' (t := t) (r := r) (by omega)))
    fin_cases i <;> fin_cases j <;> simp_all [oneWay, not_lt.mpr hc]
  · intro high Q R data
    rw [((interpreter_identification_iff hp hp' t r).mpr high) Q R data]

/-- Every fixed off-diagonal causal choice on two players has sharp cutoff (2,2)
at every cost from zero inclusive to the row budget exclusive. -/
theorem fixed_causal_choice_iff {i j : Fin 2} (ij : i ≠ j) (hp' : p < 1)
    {c : ℝ} (hc : 0 ≤ c) (hcp : c < p) (t r : ℕ) :
    (∀ Q R : Net, Execution.RunAgree Q R t r →
      (Execution.causal Q i j false c < Execution.causal Q i j true c ↔
        Execution.causal R i j false c < Execution.causal R i j true c)) ↔ 2 ≤ t ∧ 2 ≤ r := by
  have gain (Q : Net) : Execution.causal Q i j false c < Execution.causal Q i j true c ↔
      c < Q.weight j i := by
    simp only [Execution.causal_eq]
    have h := Q.causal_gain i j c
    rw [hit_eq_edge Q ij] at h
    constructor <;> intro _ <;> linarith
  simpa only [gain] using single_edge_iff ij (hc.trans_lt hcp) hp' hc hcp t r

/-- Even a single specified off-diagonal weight has the two-player routing cutoff. -/
theorem edge_iff {i j : Fin 2} (ij : i ≠ j) (hp : 0 < p) (hp' : p < 1) (t r : ℕ) :
    (∀ Q R : Net, Execution.RunAgree Q R t r → Q.weight j i = R.weight j i) ↔
      2 ≤ t ∧ 2 ≤ r := by
  constructor
  · intro h
    apply (single_edge_iff ij hp hp' (c := 0) le_rfl hp t r).mp
    intro Q R data
    rw [h Q R data]
  · intro high Q R data
    rw [((interpreter_identification_iff hp hp' t r).mpr high) Q R data]

private theorem cross_agree (Q R : Net) {t r : ℕ} (low : t ≤ 1 ∨ r ≤ 1)
    (cross : probeGram Q.channel 0 1 = probeGram R.channel 0 1) :
    Execution.RunAgree Q R t r := by
  apply (Execution.runAgree_iff ..).mpr
  apply agree_of_powerMoments
  intro e ht hr
  rw [Fin.sum_univ_two] at ht
  have h₀ := hr 0
  have h₁ := hr 1
  have zero : e 0 = 0 ∨ e 0 = 1 := by omega
  have one : e 1 = 0 ∨ e 1 = 1 := by omega
  rcases zero with a | a <;> rcases one with b | b <;>
    simp [powerMoment, Fin.prod_univ_two, a, b, mean_centered, mean_pair, cross]

/-- The evidential threshold on two players is the same in both directions.
It equals one minus the difference between the two rows' probabilities of stopping at 0. -/
theorem evidential_gain_two (Q : Net) {i j : Fin 2} (ij : i ≠ j) (c : ℝ) :
    Execution.evidential Q i j true c - Execution.evidential Q i j false c =
      1 - (Q.channel 0 0 - Q.channel 1 0) - c := by
  have factor (u v : Fin 2) : Q.channel v u = Q.hit v u * Q.channel u u := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M v u) Q.channel_eq_hit_mul_diag
  simp only [Execution.evidential_eq, Routing.evidential_gain, pair_formula]
  fin_cases i <;> fin_cases j <;> try contradiction
  · have eq := factor 0 1
    change Q.hit 1 0 + (2 * Q.channel 0 0 * Q.channel 1 0 - Q.channel 0 0 - Q.channel 1 0 + 1) -
      Q.hit 1 0 * (2 * Q.channel 0 0 * Q.channel 0 0 - Q.channel 0 0 - Q.channel 0 0 + 1) - c = _
    linear_combination (2*Q.channel 0 0 - 2)*eq
  · have eq := factor 1 0
    simp only [second_entry] at eq
    change Q.hit 0 1 + (2 * Q.channel 1 0 * Q.channel 0 0 - Q.channel 1 0 - Q.channel 0 0 + 1) -
      Q.hit 0 1 * (2 * Q.channel 1 0 * Q.channel 1 0 - Q.channel 1 0 - Q.channel 1 0 + 1) - c = _
    linear_combination (-2*Q.channel 1 0)*eq

private def Feasible (p a b : ℝ) : Prop :=
  -1 < a ∧ a < 1 ∧ -1 < b ∧ b < 1 ∧ 1-a < p*(1-b) ∧ 1+b < p*(1+a)

private noncomputable def fromCoords (p a b : ℝ) (hp : p < 1) (ok : Feasible p a b) : Routing (Fin 2) p where
  weight := !![0, (1-a)/(1-b); (1+b)/(1+a), 0]
  nonneg i j := by
    rcases ok with ⟨_,_,_,_,_,_⟩
    fin_cases i <;> fin_cases j <;> simp <;> apply div_nonneg <;> linarith
  loopless i := by fin_cases i <;> rfl
  budget i := by
    rcases ok with ⟨_,_,_,_,_,_⟩
    fin_cases i <;> simp [Fin.sum_univ_two] <;> apply (div_le_iff₀ (by linarith)).mpr <;> linarith
  subcritical := hp

private theorem coord_col {a b : ℝ} (hp : p < 1) (ok : Feasible p a b) :
    (fromCoords p a b hp ok).channel 0 0 = (1+a)/2 ∧
    (fromCoords p a b hp ok).channel 1 0 = (1+b)/2 := by
  let Q := fromCoords p a b hp ok
  rcases ok with ⟨h1,h2,h3,h4,_,_⟩
  have h := Q.reward_unique (Pi.single 0 1) ![(1+a)/2,(1+b)/2] (by
    funext i
    fin_cases i <;>
      simp [Fin.sum_univ_two, Q, fromCoords, Routing.stop] <;>
      field_simp [show 1-b ≠ 0 by linarith, show 1+a ≠ 0 by linarith]; ring)
  rw [Matrix.mulVec_single_one] at h
  exact ⟨congrFun h 0, congrFun h 1⟩

open Filter Topology in
private theorem nearby_coords {c : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hc : 0 < c) (hc' : c < 2*p/(1+p)) :
    ∃ z : ℝ, 0 < z ∧ ∀ b : Bool,
      Feasible p ((1-c+z)*(1+(if b then z else -z)))
        ((c-1+z)*(1-(if b then z else -z))) := by
  have bound := (lt_div_iff₀ (by linarith : 0 < 1+p)).mp hc'
  have c1 : c < 1 := hc'.trans ((div_lt_one (by linarith : 0 < 1+p)).mpr (by linarith))
  have near (s : ℝ) : ∀ᶠ z : ℝ in 𝓝 0,
      Feasible p ((1-c+z)*(1+s*z)) ((c-1+z)*(1-s*z)) := by
    let a (z : ℝ) := (1-c+z)*(1+s*z)
    let b (z : ℝ) := (c-1+z)*(1-s*z)
    have A : Continuous a := by unfold a; fun_prop
    have B : Continuous b := by unfold b; fun_prop
    have base : Feasible p (a 0) (b 0) := by
      simp only [a,b,mul_zero,add_zero,sub_zero,mul_one,Feasible]
      refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
    obtain ⟨a₁,a₂,b₁,b₂,ab,ba⟩ := base
    have H (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (h : f 0 < g 0) :
        ∀ᶠ z in 𝓝 (0:ℝ), f z < g z :=
      hf.continuousAt.eventually_lt hg.continuousAt h
    filter_upwards [H _ _ (continuous_const (y := -1)) A a₁, H _ _ A continuous_const a₂,
      H _ _ (continuous_const (y := -1)) B b₁, H _ _ B continuous_const b₂,
      H (fun z ↦ 1-a z) (fun z ↦ p*(1-b z)) (by fun_prop) (by fun_prop) ab,
      H (fun z ↦ 1+b z) (fun z ↦ p*(1+a z)) (by fun_prop) (by fun_prop) ba]
      with z h₁ h₂ h₃ h₄ h₅ h₆ using ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  have both := (near 1).and (near (-1))
  have pos : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  obtain ⟨z, hz, good⟩ := (pos.and (both.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨z,hz,fun b ↦ ?_⟩
  cases b
  · simpa using good.2
  · simpa using good.1

/-- For two players the sharp evidential cutoff at each interior attainable price is (2,2).
Both admissible models have identical cross moments but strictly opposite preferences. -/
theorem fixed_evidential_choice_iff {i j : Fin 2} (ij : i ≠ j) (hp : 0 < p) (hp' : p < 1)
    {c : ℝ} (hc : 0 < c) (hc' : c < 2*p/(1+p)) (t r : ℕ) :
    (∀ Q R : Net, Execution.RunAgree Q R t r →
      (Execution.evidential Q i j false c < Execution.evidential Q i j true c ↔
        Execution.evidential R i j false c < Execution.evidential R i j true c)) ↔ 2 ≤ t ∧ 2 ≤ r := by
  constructor
  · intro obs
    by_contra low
    obtain ⟨z, hz, ok⟩ := nearby_coords hp hp' hc hc'
    let Q (b : Bool) := fromCoords p _ _ hp' (ok b)
    have col (b : Bool) := coord_col hp' (ok b)
    have cross : probeGram (Q false).channel 0 1 = probeGram (Q true).channel 0 1 := by
      rw [pair_formula, pair_formula]
      dsimp only [Q]
      rw [(col false).1, (col false).2, (col true).1, (col true).2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    have obs' := obs _ _ (cross_agree _ _ (by omega) cross)
    have gain (b : Bool) := evidential_gain_two (Q b) ij c
    have pos := gain false
    have neg := gain true
    dsimp only [Q] at pos neg
    rw [(col false).1, (col false).2] at pos
    rw [(col true).1, (col true).2] at neg
    simp only [Bool.false_eq_true, ↓reduceIte] at pos neg
    change (_ < _ ↔ _ < _) at obs'
    have pay : Execution.evidential (Q false) i j false c < Execution.evidential (Q false) i j true c := by
      simp only [Q, Bool.false_eq_true, ↓reduceIte]; nlinarith only [pos, sq_pos_of_pos hz]
    have wrong := obs'.mp pay
    simp only [Q, ↓reduceIte] at wrong
    nlinarith only [wrong, neg, sq_pos_of_pos hz]
  · intro high Q R data
    rw [Routing.ext (((interpreter_identification_iff hp hp' t r).mpr high) Q R data)]

end PolicyIdentification.TwoPlayers

namespace PolicyIdentification.Execution

/-- The full real-weight classification on two or more labelled players. -/
theorem identification_by_size {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (t r : ℕ) :
    (∀ Q R : Routing (Fin n) p, RunAgree Q R t r → Q.weight = R.weight) ↔
      if n = 2 then 2 ≤ t ∧ 2 ≤ r else 4 ≤ t ∧ 3 ≤ r := by
  split_ifs with h
  · subst n
    exact TwoPlayers.interpreter_identification_iff hp hp' t r
  · exact interpreter_identification_iff (by omega) hp hp' t r

/-- Even the presence of a single specified edge has the full identification cutoff.
More generally the observer may ask whether its weight exceeds a fixed interior threshold. -/
theorem edge_threshold_by_size {n : ℕ} {p : ℝ} (hp' : p < 1)
    {i j : Fin n} (ij : i ≠ j) {c : ℝ} (hc : 0 ≤ c) (hcp : c < p) (t r : ℕ) :
    (∀ Q R : Routing (Fin n) p, RunAgree Q R t r → (c < Q.weight i j ↔ c < R.weight i j)) ↔
      if n = 2 then 2 ≤ t ∧ 2 ≤ r else 4 ≤ t ∧ 3 ≤ r := by
  have hn : 1 < n := by simpa using Fintype.one_lt_card_iff.mpr ⟨i, j, ij⟩
  have hp := hc.trans_lt hcp
  by_cases two : n = 2
  · subst n
    simpa using TwoPlayers.single_edge_iff ij.symm hp hp' hc hcp t r
  rw [ite_eq_right two]
  constructor
  · intro obs
    by_contra h
    let base : Fin 3 ⊕ Fin (n-3) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
    let v := base.trans (Equiv.swap (base (.inl 0)) i)
    have v0 : v (.inl 0) = i := by simp [v]
    have v1 : i ≠ v (.inl 1) := by simp [← v0, v.injective.eq_iff]
    let u := v.trans (Equiv.swap (v (.inl 1)) j)
    have u0 : u (.inl 0) = i := by simp [u, v0, Equiv.swap_apply_of_ne_of_ne v1 ij]
    have u1 : u (.inl 1) = j := by simp [u]
    let T := Triangle.route u hp.le le_rfl hp'
    have diff := obs (T false) (T true) ((runAgree_iff ..).mpr
      (Triangle.agree u hp.le le_rfl hp' (by omega)))
    rw [← u0, ← u1] at diff
    simp [T, Triangle.route, Triangle.next, show (0-1 : Fin 3) = 2 by decide,
      hcp, not_lt.mpr hc] at diff
  · rintro ⟨ht, hr⟩ Q R data
    rw [weight_eq_of_runAgree Q R ht hr data]

end PolicyIdentification.Execution
