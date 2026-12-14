module

public import PolicyIdentification.Hetero
public import PolicyIdentification.Reduced

/-! # Three probes for independent signs with common nonzero bias

`weight_eq_of_three` specializes the identification theorem for known heterogeneous
means. The common bias also permits a matching triangle obstruction in `identification_iff`.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Skew

open Matrix Finset
open scoped BigOperators

variable {n : ℕ} {p : ℝ}
private abbrev Bits (n : ℕ) := Fin n → Bool

/-- Product law with the same signed mean m at each label. -/
noncomputable def law (n : ℕ) (m : ℝ) (lo : -1 < m) (hi : m < 1) : HiddenLaw.Law n where
  mass s := ∏ i, bitMass m (s i)
  nonneg s := prod_nonneg fun i _ ↦ by cases s i <;> simp [bitMass, sign] <;> linarith
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) b ↦ bitMass m b)]
    refine prod_eq_one fun _ _ ↦ ?_
    simpa [Hetero.atom] using (Hetero.atoms m).1

/-- The common-mean law is the product law for a constant mean vector. -/
theorem law_eq_hetero (n : ℕ) (m : ℝ) (lo : -1 < m) (hi : m < 1) :
    law n m lo hi = Hetero.law (fun _ ↦ m) (fun _ ↦ lo) (fun _ ↦ hi) := by
  simp only [law, Hetero.law]

private noncomputable def av (m : ℝ) (f : Bits n → ℝ) : ℝ :=
  ∑ s, (∏ i, bitMass m (s i)) * f s

/-- Common independent bias cancels from the difference between positive and
negative command values, for forcing and for proposal conditioning. -/
theorem command_gains (Q : Routing (Fin n) p) (m : ℝ) (lo : -1 < m) (hi : m < 1)
    (i j : Fin n) (c : ℝ) :
    let v := law n m lo hi
    HiddenLaw.causal Q v i j true c - HiddenLaw.causal Q v i j false c = Q.hit j i-c ∧
    HiddenLaw.evidential Q v i j true c - HiddenLaw.evidential Q v i j false c =
      Q.hit j i + probeGram Q.channel i j-Q.hit j i*probeGram Q.channel i i-c := by
  let v := law n m lo hi
  let centeredMean (i : Fin n) (s : Bits n) := mean Q.channel s i - m
  let A := HiddenLaw.average v
  have keep (h : Fin n) : (Q.channel *ᵥ fun _ ↦ m) h = m := by
    simp [Matrix.mulVec, dotProduct, ← sum_mul, Q.row_sum_channel]
  have zero (h : Fin n) : A (centeredMean h) = 0 := by
    have eq : A (fun s ↦ mean Q.channel s h) = m :=
      (Hetero.average_mean Q.channel (fun _ ↦ m) (fun _ ↦ lo) (fun _ ↦ hi) h).trans (keep h)
    simp only [A, HiddenLaw.average, centeredMean, mul_sub, sum_sub_distrib, ← sum_mul,
      v.total, one_mul] at eq ⊢
    exact sub_eq_zero.mpr eq
  have cross (h k : Fin n) : A (fun s ↦ centeredMean h s * centeredMean k s) =
      (1-m^2)*probeGram Q.channel h k := by
    have eq := Hetero.moments2 Q.channel (fun _ ↦ m) (fun _ ↦ lo) (fun _ ↦ hi) h k
    rw [keep, keep, Hetero.covMatrix, ← Matrix.smul_eq_mul_diagonal, Matrix.smul_mul] at eq
    exact eq
  have add (f g : Bits n → ℝ) : A (fun s ↦ f s+g s) = A f + A g := by
    simp [A,HiddenLaw.average,mul_add,sum_add_distrib]
  have scale (a : ℝ) (f : Bits n → ℝ) : A (fun s ↦ a*f s) = a*A f := by
    simp [A, HiddenLaw.average, mul_sum, mul_left_comm]
  have const (a : ℝ) : A (fun _ ↦ a) = a := by
    simp [A,HiddenLaw.average,←sum_mul,v.total]
  let base (b : Bool) := (1+sign b*m)/2
  let slope (b : Bool) := sign b/2
  have cell (k : Fin n) (b : Bool) (s : Bits n) :
      HiddenLaw.baseline Q k b s = base b + slope b * centeredMean k s := by
    simp [HiddenLaw.baseline,Execution.root_mass,bitMass,base,slope,centeredMean]; ring
  have marginal (k : Fin n) (b : Bool) : A (HiddenLaw.baseline Q k b) = base b := by
    simp_rw [show HiddenLaw.baseline Q k b = _ from funext (cell k b)]
    rw [add,const,scale,zero,mul_zero,add_zero]
  have pair (k : Fin n) (b : Bool) :
      A (fun s ↦ HiddenLaw.baseline Q i b s * HiddenLaw.baseline Q k true s) =
      base b * base true + slope b * slope true *((1-m^2)*probeGram Q.channel i k) := by
    have expand (s : Bits n) : HiddenLaw.baseline Q i b s * HiddenLaw.baseline Q k true s =
        base b * base true + (base b*slope true)*centeredMean k s +
        (slope b*base true)*centeredMean i s +
        (slope b*slope true)*(centeredMean i s*centeredMean k s) := by
      rw [cell,cell]; ring
    simp_rw [expand]
    rw [add,add,add,const,scale,scale,scale,zero,zero,cross]
    ring
  have ⟨ct,et⟩ := HiddenLaw.value_form Q v i j true c
  have ⟨cf,ef⟩ := HiddenLaw.value_form Q v i j false c
  dsimp only at ct et cf ef ⊢
  change _ ∧ HiddenLaw.evidential Q v i j true c - HiddenLaw.evidential Q v i j false c = _
  rw [ct,cf,et,ef]
  dsimp only [A] at marginal pair
  simp [marginal,pair,base,slope,sign]
  constructor
  · ring
  · field_simp [show 1+m ≠ 0 by linarith,show 1+ -1*m ≠ 0 by linarith,
      show 1-m ≠ 0 by linarith,show 1+-m ≠ 0 by linarith]
    ring

/-- For independent signs of common nonzero signed mean, three fresh runs with at most
two per label identify the routing from interpreter laws. -/
theorem weight_eq_of_three (Q R : Routing (Fin n) p) (m : ℝ) (lo : -1 < m) (hi : m < 1)
    (skew : m ≠ 0)
    (data : ∀ {k : ℕ} (l : Fin k → Fin n), Allowed l 3 2 → ∀ x,
      HiddenLaw.episode Q (law n m lo hi).mass l x = HiddenLaw.episode R (law n m lo hi).mass l x) :
    Q.weight = R.weight := by
  exact Hetero.weight_eq_of_three_two Q R (fun _ ↦ m) (fun _ ↦ lo) (fun _ ↦ hi)
    (by simp [skew]) data

private theorem agree_of_powers (Q R : Routing (Fin n) p) (m : ℝ) (lo : -1 < m) (hi : m < 1)
    {t r : ℕ} (eq : ∀ e : Fin n → ℕ, (∑ i, e i) ≤ t → (∀ i, e i ≤ r) →
      av m (fun s ↦ ∏ i, mean Q.channel s i ^ e i) =
      av m (fun s ↦ ∏ i, mean R.channel s i ^ e i)) {k : ℕ} (l : Fin k → Fin n)
    (cap : Allowed l t r) (x : Fin k → Bool) :
    HiddenLaw.episode Q (law n m lo hi).mass l x =
      HiddenLaw.episode R (law n m lo hi).mass l x := by
  have expand (P : Routing (Fin n) p) :
      HiddenLaw.episode P (law n m lo hi).mass l x =
      (∑ U ∈ (univ : Finset (Fin k)).powerset, (∏ j ∈ U, sign (x j)) *
        av m (fun s ↦ ∏ i, mean P.channel s i ^ #{j ∈ U | l j = i})) / 2^k := by
    simp only [HiddenLaw.episode, Execution.listReturns_eq_prod, ENNReal.toReal_prod,
      Execution.root_mass, bitMass, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
      mul_div_assoc', ← sum_div]
    congr 1
    simp_rw [add_comm (1 : ℝ), Finset.prod_add]
    simp only [prod_const_one, mul_one, prod_mul_distrib, av, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro U _
    apply sum_congr rfl
    intro s _
    rw [mul_left_comm]
    congr 2
    simpa only [prod_const] using (U.prod_fiberwise' l (mean P.channel s)).symm
  rw [expand, expand]
  congr 1
  apply sum_congr rfl
  intro U _
  congr 1
  apply eq
  · rw [← card_eq_sum_card_fiberwise (f := l) (s := U) (t := univ) (by simp)]
    exact (le_trans (by simpa using U.card_le_univ : U.card ≤ k) cap.1)
  · intro i
    exact (card_le_card (Finset.filter_subset_filter _ (subset_univ U))).trans (cap.2 i)

private theorem reflected {d : ℕ} (u : Fin 3 ⊕ Fin d ≃ Fin n) {a : ℝ} (ha : 0 ≤ a)
    (ap : a ≤ p) (hp' : p < 1) (m : ℝ) (e : Fin n → ℕ) {x y : Fin 3}
    (xy : x ≠ y) (same : e (u (.inl x)) = e (u (.inl y))) :
    let T := Triangle.route u ha ap hp'
    av m (fun s ↦ ∏ i, mean (T false).channel s i ^ e i) =
    av m (fun s ↦ ∏ i, mean (T true).channel s i ^ e i) := by
  dsimp only
  let w := Equiv.swap x y
  let perm := u.symm.trans ((w.sumCongr (Equiv.refl _)).trans u)
  have active (i : Fin 3) : perm (u (.inl i)) = u (.inl (w i)) := by simp [perm]
  have isolated (j : Fin d) : perm (u (.inr j)) = u (.inr j) := by simp [perm]
  have he (i : Fin n) : e (perm i) = e i := by
    obtain ⟨z,rfl⟩ := u.surjective i
    cases z with
    | inl i =>
      rw [active]
      by_cases hx : i=x
      · simp [w, hx, same]
      by_cases hy : i=y
      · simp [w, hy, same]
      simp [w, Equiv.swap_apply_of_ne_of_ne hx hy]
    | inr j => rw [isolated]
  have flipEdge : ∀ i j : Fin 3, i ≠ j → ∀ z,
      Equiv.swap i j (Triangle.next true z) = Triangle.next false (Equiv.swap i j z) := by decide
  have hw (i : Fin 3) : w (Triangle.next true i) = Triangle.next false (w i) := flipEdge x y xy i
  let T := Triangle.route u ha ap hp'
  have entry (s : Bits n) (i : Fin n) :
      mean (T false).channel s (perm i) = mean (T true).channel (s ∘ perm) i := by
    change ((T false).channel *ᵥ (sign ∘ s)) _ = ((T true).channel *ᵥ _) _
    obtain ⟨z,rfl⟩ := u.surjective i
    cases z with
    | inl i =>
      rw [active]
      simp only [T, Triangle.active_reward, Triangle.reward, Function.comp_apply, active, hw]
    | inr j =>
      rw [isolated]
      simp only [T, Triangle.isolated_reward, Function.comp_apply, isolated]
  unfold av
  let E := perm.symm.arrowCongr (Equiv.refl Bool)
  apply Fintype.sum_equiv E
  intro s
  change (∏ i, bitMass m (s i)) * (∏ i, mean (T false).channel s i ^ e i) =
    (∏ i, bitMass m (s (perm i))) * (∏ i, mean (T true).channel (s ∘ perm) i ^ e i)
  rw [perm.prod_comp (fun i ↦ bitMass m (s i)), ← perm.prod_comp
    (fun i ↦ mean (T false).channel s i ^ e i)]
  simp only [entry, he]

private theorem triangle_agree {d : ℕ} (u : Fin 3 ⊕ Fin d ≃ Fin n) {a : ℝ} (ha : 0 ≤ a)
    (ap : a ≤ p) (hp' : p < 1) (m : ℝ) (lo : -1 < m) (hi : m < 1) {t r : ℕ}
    (low : t ≤ 2 ∨ r ≤ 1) :
    let W := Triangle.route u ha ap hp'
    ∀ {k : ℕ} (l : Fin k → Fin n), Allowed l t r → ∀ x,
      HiddenLaw.episode (W false) (law n m lo hi).mass l x =
      HiddenLaw.episode (W true) (law n m lo hi).mass l x := by
  intro W k l cap x
  apply agree_of_powers _ _ m lo hi _ l cap x
  intro e ht hr
  let f (i : Fin 3) := e (u (.inl i))
  have sum : (∑ i, f i) ≤ t := by
    rw [← u.sum_comp, Fintype.sum_sum_type] at ht
    exact (Nat.le_add_right ..).trans ht
  have repeated : f 0 = f 1 ∨ f 0 = f 2 ∨ f 1 = f 2 := by
    simp only [Fin.sum_univ_three] at sum
    have bound (i : Fin 3) : f i ≤ r := hr _
    have := bound 0
    have := bound 1
    have := bound 2
    omega
  rcases repeated with h | h | h
  · exact reflected u ha ap hp' m e (by decide : (0:Fin 3) ≠ 1) h
  · exact reflected u ha ap hp' m e (by decide : (0:Fin 3) ≠ 2) h
  · exact reflected u ha ap hp' m e (by decide : (1:Fin 3) ≠ 2) h

/-- The common nonzero bias changes the sharp cutoff to (3,2). Both directions concern
exact laws of interpreter root lists at a shared installation. -/
theorem identification_iff (hn : 3 ≤ n) (hp : 0 < p) (hp' : p < 1) (m : ℝ)
    (lo : -1 < m) (hi : m < 1) (skew : m ≠ 0) (t r : ℕ) :
    (∀ Q R : Routing (Fin n) p, (∀ {k : ℕ} (l : Fin k → Fin n), Allowed l t r → ∀ x,
      HiddenLaw.episode Q (law n m lo hi).mass l x = HiddenLaw.episode R (law n m lo hi).mass l x) →
      Q.weight = R.weight) ↔ 3 ≤ t ∧ 2 ≤ r := by
  constructor
  · intro identify
    by_contra high
    let u : Fin 3 ⊕ Fin (n-3) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
    apply Triangle.different u hp.le le_rfl hp' hp
    apply identify
    exact triangle_agree u hp.le le_rfl hp' m lo hi (by omega)
  · rintro ⟨ht,hr⟩ Q R data
    apply weight_eq_of_three Q R m lo hi skew
    intro k l cap
    exact data l ⟨cap.1.trans ht, fun i ↦ (cap.2 i).trans hr⟩

/-- With a common known nondegenerate bias, a specified interior-price decision
has the three-run, two-repeat cutoff under either rule. -/
theorem fixed_choice_iff (hn : 3 ≤ n) (hp : p < 1) {i j : Fin n} (ij : i ≠ j)
    {c : ℝ} (hc : 0 < c) (cp : c < p) (m : ℝ) (lo : -1 < m) (hi : m < 1) (skew : m ≠ 0)
    (useEvidence : Bool) (t r : ℕ) :
    let v := law n m lo hi
    let value := if useEvidence then @HiddenLaw.evidential n p else @HiddenLaw.causal n p
    (∀ Q R : Routing (Fin n) p,
      (∀ {k : ℕ} (l : Fin k → Fin n), Allowed l t r → ∀ x,
        HiddenLaw.episode Q v.mass l x = HiddenLaw.episode R v.mass l x) →
      (value Q v i j false c < value Q v i j true c ↔
        value R v i j false c < value R v i j true c)) ↔ 3 ≤ t ∧ 2 ≤ r := by
  intro v value
  constructor
  · intro determine
    by_contra high
    obtain ⟨u,u0,u1⟩ := Execution.label_pair hn ij
    obtain ⟨a,ha,ap,sq,ca,ef,er⟩ := Execution.rate_at_price hc cp hp
    let W := Triangle.route u ha.le ap.le hp
    have eq := determine (W false) (W true) (triangle_agree u ha.le ap.le hp m lo hi (by omega))
    have gains (b : Bool) := command_gains (W b) m lo hi i j c
    have hit (b : Bool) : (W b).hit j i = if b then a else a^2 := by
      simpa only [u0,u1] using Triangle.triangle_hit u ha.le ap.le hp b
    have eg (b : Bool) :
        HiddenLaw.evidential (W b) v i j true c - HiddenLaw.evidential (W b) v i j false c =
          (if b then a*(1+2*a) else a*(1+2*a^2))/(1+a+a^2) - c := by
      rw [(gains b).2,← Routing.evidential_gain]
      simpa only [u0,u1] using Triangle.triangle_evidential_gain u ha.le ap.le hp b c
    cases h : useEvidence
    · simp only [value,h,Bool.false_eq_true,↓reduceIte] at eq
      have f := (gains false).1
      have g := (gains true).1
      simp only [hit,Bool.false_eq_true,↓reduceIte] at f g
      change HiddenLaw.causal _ v _ _ _ _ - _ = _ at f g
      exact (not_lt_of_gt (show HiddenLaw.causal (W false) v i j true c <
        HiddenLaw.causal (W false) v i j false c by linarith)) (eq.mpr (by linarith))
    · simp only [value,h,↓reduceIte] at eq
      have f := eg false
      have g := eg true
      simp only [Bool.false_eq_true,↓reduceIte] at f g
      exact (not_lt_of_gt (show HiddenLaw.evidential (W false) v i j true c <
        HiddenLaw.evidential (W false) v i j false c by linarith)) (eq.mpr (by linarith))
  · intro high Q R data
    rw [Routing.ext (((identification_iff hn (hc.trans cp) hp m lo hi skew t r).mpr high) Q R data)]

end PolicyIdentification.Skew
