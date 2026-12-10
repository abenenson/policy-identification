module

public import PolicyIdentification.Runs
public import PolicyIdentification.Entry
public import PolicyIdentification.Reversal

/-! # Policy changes in the installed interpreter -/

@[expose] public section
open PolicyIdentification (sign)
namespace PolicyIdentification.Execution

open ProgramEquilibrium Finset Matrix
open scoped ENNReal BigOperators

variable {n : ℕ} {p : ℝ} (Q : PolicyIdentification.Routing (Fin n) p)

/-- The compiler's immediate-return program for the command b. -/
noncomputable def constant (i : Fin n) (b : Bool) : Program (OpenCalls n) i :=
  install (G := OpenCalls n) (fun _ ↦ PMF.pure (.stop b)) i

/-- Installation at a player depends only on the plan distribution at that player. -/
theorem install_congr_at {S T : Policies (OpenCalls n)} {i : Fin n} (h : S i = T i) :
    install S i = install T i := by
  funext k
  simp only [install, h]

/-- Zeroing the row and installing its bit compiles to code substitution at that player,
including in every recursive call back to it. -/
theorem replace_profile (s : Fin n → Bool) (i : Fin n) (b : Bool) :
    ProgramEquilibrium.replace (profile Q s) i (constant i b) =
      profile (Q.replace i) (Function.update s i b) := by
  classical
  funext j
  by_cases hj : j = i
  · subst j
    have hz : choice (Q.replace i) i = PMF.pure none := by
      apply PMF.ext
      intro o
      cases o <;> simp [choice, PolicyIdentification.Routing.replace,
        PMF.pure_apply]
    rw [ProgramEquilibrium.replace, Function.update_self]
    apply install_congr_at
    simp only [policies, hz, PMF.pure_map, plan, Function.update_self]
  · have hw : choice (Q.replace i) j = choice Q j := by
      apply PMF.ext
      intro o
      cases o <;> simp [choice, PolicyIdentification.Routing.replace,
        hj]
    have hs : plan (Function.update s i b) j = plan s j := by
      funext o
      cases o <;> simp [plan, Function.update_of_ne hj]
    rw [ProgramEquilibrium.replace, Function.update_of_ne hj]
    apply install_congr_at
    simp only [policies, hw, hs]

/-- Success following a code change, read from the modified interpreter's return law. -/
noncomputable def success (s : Fin n → Bool) (i j : Fin n) (b : Bool) :=
  (mass (ProgramEquilibrium.replace (profile Q s) i (constant i b)) j true).toReal

theorem success_eq (s : Fin n → Bool) (i j : Fin n) (b : Bool) :
    success Q s i j b = Q.postSuccess i j s b := by
  rw [success, replace_profile, root_mass]
  unfold PolicyIdentification.Routing.postSuccess
  congr 1
  have h : sign ∘ Function.update s i b = Function.update (sign ∘ s) i (sign b) := by
    ext k
    by_cases hk : k = i <;> simp [hk, Function.update_of_ne]
  change ((Q.replace i).channel *ᵥ (sign ∘ Function.update s i b)) j = _
  rw [h]

/-- Force the command, then measure the modified machine's positive return. -/
noncomputable def causal (i j : Fin n) (b : Bool) (c : ℝ) :=
  (𝔼 s, success Q s i j b) - if b then c else 0

/-- Condition on the original machine's proposal in the same installation before
running the modified machine with fresh coins. -/
noncomputable def evidential (i j : Fin n) (b : Bool) (c : ℝ) :=
  (𝔼 s, (mass (profile Q s) i b).toReal * success Q s i j b) /
    (𝔼 s, (mass (profile Q s) i b).toReal) - if b then c else 0

theorem causal_eq (i j : Fin n) (b : Bool) (c : ℝ) :
    causal Q i j b c = Q.causalValue i j b c := by
  simp only [causal, success_eq, Routing.causalValue]

theorem evidential_eq (i j : Fin n) (b : Bool) (c : ℝ) :
    evidential Q i j b c = Q.evidentialValue i j b c := by
  simp only [evidential, success_eq, root_mass, Routing.evidentialValue]

/-- The force-versus-condition values of actual code substitutions are both identified. -/
theorem interpreter_policy_values_eq (R : PolicyIdentification.Routing (Fin n) p) {t r : ℕ}
    (ht : 4 ≤ t) (hr : 3 ≤ r) (h : RunAgree Q R t r) :
    causal Q = causal R ∧ evidential Q = evidential R := by
  obtain ⟨hc, he⟩ := Q.policy_values_eq ht hr ((runAgree_iff ..).mp h)
  constructor <;> funext i j b c
  · simp only [causal_eq, hc]
  · simp only [evidential_eq, he]

/-- The causal gain is an actual first-entry probability in the original machine, less cost. -/
theorem causal_gain_entry (hp : 0 < p) (s : Fin n → Bool) (i j : Fin n) (c : ℝ) :
    causal Q i j true c - causal Q i j false c = (rootEntry (profile Q s) j i).toReal - c := by
  rw [causal_eq, causal_eq, Routing.causal_gain, hit_eq_root_entry Q hp s]

/-- The same cutoff is necessary and sufficient to decide, from passive interpreter
laws, whether every binary code change strictly pays at every rational cost. -/
theorem interpreter_causal_choices_iff (hn : 3 ≤ n) (hp : 0 < p) (hp' : p < 1) (t r : ℕ) :
    (∀ Q R : PolicyIdentification.Routing (Fin n) p, RunAgree Q R t r →
      ∀ (i j : Fin n) (c : ℚ), causal Q i j false c < causal Q i j true c ↔
        causal R i j false c < causal R i j true c) ↔ 4 ≤ t ∧ 3 ≤ r := by
  constructor
  · intro choices
    apply (interpreter_identification_iff hn hp hp' t r).mp
    intro Q R h
    apply Q.weight_eq_of_causal_choices
    simpa only [causal_eq] using choices Q R h
  · rintro ⟨ht, hr⟩ Q R h i j c
    rw [(interpreter_policy_values_eq Q R ht hr h).1]

/-- Below either cutoff a single indistinguishable pair reverses both comparisons,
with a rational cost for each rule. The two costs need not coincide. -/
theorem choice_reversals (hn : 3 ≤ n) (hp : 0 < p) (hp' : p < 1) {t r : ℕ}
    (low : t ≤ 3 ∨ r ≤ 2) :
    ∃ (Q R : PolicyIdentification.Routing (Fin n) p) (i j : Fin n) (c e : ℚ),
      RunAgree Q R t r ∧
      causal Q i j true c < causal Q i j false c ∧ causal R i j false c < causal R i j true c ∧
      evidential Q i j true e < evidential Q i j false e ∧
      evidential R i j false e < evidential R i j true e := by
  let u : Fin 3 ⊕ Fin (n-3) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  obtain ⟨c, hl, hu⟩ := exists_rat_btwn (show p^2 < p by nlinarith [mul_pos hp (sub_pos.mpr hp')])
  obtain ⟨agree, cf, cr⟩ := Triangle.reversal u hp.le le_rfl hp' low hl hu
  obtain ⟨e, ef, er⟩ := Triangle.evidential_reversal u hp.le le_rfl hp' hp
  refine ⟨Triangle.route u hp.le le_rfl hp' false, Triangle.route u hp.le le_rfl hp' true,
    u (.inl 0), u (.inl 1), c, e, (runAgree_iff ..).mpr agree, ?_⟩
  simpa only [causal_eq, evidential_eq] using And.intro cf ⟨cr, ef, er⟩

/-- Passive interpreter laws decide all strict evidential choices at rational costs
exactly at the same joint cutoff as strict causal choices. -/
theorem interpreter_evidential_choices_iff (hn : 3 ≤ n) (hp : 0 < p) (hp' : p < 1) (t r : ℕ) :
    (∀ Q R : PolicyIdentification.Routing (Fin n) p, RunAgree Q R t r →
      ∀ (i j : Fin n) (c : ℚ), evidential Q i j false c < evidential Q i j true c ↔
        evidential R i j false c < evidential R i j true c) ↔ 4 ≤ t ∧ 3 ≤ r := by
  constructor
  · intro decideAll
    by_contra notEnough
    obtain ⟨Q, R, i, j, _, e, h, _, _, ef, er⟩ := choice_reversals hn hp hp'
      (t := t) (r := r) (by omega)
    exact (not_lt_of_gt ef) ((decideAll Q R h i j e).mpr er)
  · rintro ⟨ht, hr⟩ Q R h i j c
    rw [(interpreter_policy_values_eq Q R ht hr h).2]

/-- Put two distinct named players at vertices zero and one of the triangle. -/
theorem label_pair (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ∃ u : Fin 3 ⊕ Fin (n-3) ≃ Fin n, u (.inl 0) = i ∧ u (.inl 1) = j := by
  let base : Fin 3 ⊕ Fin (n-3) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let v := base.trans (Equiv.swap (base (.inl 0)) i)
  have v0 : v (.inl 0) = i := by simp [v]
  have v1 : i ≠ v (.inl 1) := by simp [← v0, v.injective.eq_iff]
  let u := v.trans (Equiv.swap (v (.inl 1)) j)
  have u0 : u (.inl 0) = i := by simp [u, v0, Equiv.swap_apply_of_ne_of_ne v1 hij]
  have u1 : u (.inl 1) = j := by simp [u]
  exact ⟨u,u0,u1⟩

/-- For any specified distinct command and outcome labels and any cost in (0,p),
indistinguishable networks can give opposite strict causal incentives. -/
theorem fixed_reversal (hn : 3 ≤ n) (hp' : p < 1) {i j : Fin n} (hij : i ≠ j)
    {c : ℝ} (hc : 0 < c) (hcp : c < p) {t r : ℕ} (low : t ≤ 3 ∨ r ≤ 2) :
    ∃ Q R : PolicyIdentification.Routing (Fin n) p, RunAgree Q R t r ∧
      causal Q i j true c < causal Q i j false c ∧ causal R i j false c < causal R i j true c := by
  obtain ⟨u,u0,u1⟩ := label_pair hn hij
  have hs := Real.sq_sqrt hc.le
  have hs' : c < Real.sqrt c := by
    nlinarith [mul_pos hc (sub_pos.mpr (hcp.trans hp')), Real.sqrt_nonneg c,
      sq_nonneg (c - Real.sqrt c)]
  obtain ⟨a, ca, bound⟩ := exists_between (lt_min hcp hs')
  have ap := (lt_min_iff.mp bound).1.le
  have asq : a^2 < c := by
    nlinarith [mul_pos (sub_pos.mpr (lt_min_iff.mp bound).2)
      (add_pos (hc.trans ca) (Real.sqrt_pos.mpr hc))]
  obtain ⟨data, neg, pos⟩ := Triangle.reversal u (hc.trans ca).le ap hp' low asq ca
  exact ⟨_, _, (runAgree_iff ..).mpr data, by simpa only [u0,u1,causal_eq] using neg,
    by simpa only [u0,u1,causal_eq] using pos⟩

/-- Passive laws decide this single interior-cost change uniformly exactly at (4,3). -/
theorem fixed_causal_choice_iff (hn : 3 ≤ n) (hp' : p < 1) {i j : Fin n} (hij : i ≠ j)
    {c : ℝ} (hc : 0 < c) (hcp : c < p) (t r : ℕ) :
    (∀ Q R : PolicyIdentification.Routing (Fin n) p, RunAgree Q R t r →
      (causal Q i j false c < causal Q i j true c ↔ causal R i j false c < causal R i j true c))
      ↔ 4 ≤ t ∧ 3 ≤ r := by
  constructor
  · intro prices
    by_contra h
    obtain ⟨Q, R, data, neg, pos⟩ := fixed_reversal hn hp' hij hc hcp (t := t) (r := r) (by omega)
    exact neg.not_gt ((prices Q R data).mpr pos)
  · rintro ⟨ht, hr⟩ Q R data
    rw [(interpreter_policy_values_eq Q R ht hr data).1]

open Filter Topology in
/-- A triangle rate gives strict reversals on both rules at the prescribed price. -/
theorem rate_at_price {c : ℝ} (hc : 0 < c) (hcp : c < p) (hp : p < 1) :
    ∃ a : ℝ, 0 < a ∧ a < p ∧ a^2 < c ∧ c < a ∧
      a*(1+2*a^2)/(1+a+a^2) < c ∧ c < a*(1+2*a)/(1+a+a^2) := by
  have gap := mul_pos (sq_pos_of_pos hc) (sub_pos.mpr (hcp.trans hp))
  have near (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (h : f c < g c) :
      ∀ᶠ a in 𝓝 c, f a < g a := hf.continuousAt.eventually_lt hg.continuousAt h
  have good : ∀ᶠ a : ℝ in 𝓝 c, a < p ∧ a^2 < c ∧
      a*(1+2*a^2) < c*(1+a+a^2) ∧ c*(1+a+a^2) < a*(1+2*a) :=
    (near id _ continuous_id continuous_const hcp).and <|
    (near (fun x ↦ x^2) _ (by fun_prop) continuous_const
      (by nlinarith [mul_pos hc (sub_pos.mpr (hcp.trans hp))])).and <|
    (near (fun x ↦ x*(1+2*x^2)) (fun x ↦ c*(1+x+x^2)) (by fun_prop) (by fun_prop)
      (by nlinarith)).and <|
    near (fun x ↦ c*(1+x+x^2)) (fun x ↦ x*(1+2*x)) (by fun_prop) (by fun_prop)
      (by nlinarith)
  have pos : ∀ᶠ a : ℝ in 𝓝[>] c, c < a := self_mem_nhdsWithin
  obtain ⟨a,ca,ap,sq,ef,er⟩ := (pos.and (good.filter_mono nhdsWithin_le_nhds)).exists
  have ha := hc.trans ca
  have den : 0 < 1+a+a^2 := by positivity
  exact ⟨a,ha,ap,sq,ca,(div_lt_iff₀ den).mpr ef,(lt_div_iff₀ den).mpr er⟩

/-- One indistinguishable pair reverses both decisions at any prescribed interior price. -/
theorem fixed_joint_reversal (hn : 3 ≤ n) (hp : p < 1) {i j : Fin n} (ij : i ≠ j)
    {c : ℝ} (hc : 0 < c) (hcp : c < p) {t r : ℕ} (low : t ≤ 3 ∨ r ≤ 2) :
    ∃ Q R : PolicyIdentification.Routing (Fin n) p, RunAgree Q R t r ∧
      causal Q i j true c < causal Q i j false c ∧ causal R i j false c < causal R i j true c ∧
      evidential Q i j true c < evidential Q i j false c ∧
      evidential R i j false c < evidential R i j true c := by
  obtain ⟨u,u0,u1⟩ := label_pair hn ij
  obtain ⟨a,ha,ap,sq,ca,ef,er⟩ := rate_at_price hc hcp hp
  obtain ⟨data,neg,pos⟩ := Triangle.reversal u ha.le ap.le hp low sq ca
  have f := Triangle.triangle_evidential_gain u ha.le ap.le hp false c
  have g := Triangle.triangle_evidential_gain u ha.le ap.le hp true c
  simp only [u0,u1,Bool.false_eq_true,↓reduceIte] at neg pos f g
  refine ⟨_,_,(runAgree_iff ..).mpr data,?_,?_,?_,?_⟩
  all_goals simp only [causal_eq,evidential_eq]
  all_goals linarith

/-- Every price below the reverse triangle benefit has the sharp evidential cutoff. -/
theorem fixed_evidential_choice_iff (hn : 3 ≤ n) (hpos : 0 < p) (hp : p < 1)
    {i j : Fin n} (ij : i ≠ j) {c : ℝ} (hc : 0 < c) (hcap : c < p*(1+2*p)/(1+p+p^2))
    (t r : ℕ) :
    (∀ Q R : PolicyIdentification.Routing (Fin n) p, RunAgree Q R t r →
      (evidential Q i j false c < evidential Q i j true c ↔
        evidential R i j false c < evidential R i j true c)) ↔ 4 ≤ t ∧ 3 ≤ r := by
  constructor
  · intro obs
    by_contra high
    have low : t ≤ 3 ∨ r ≤ 2 := by omega
    by_cases cp : c < p
    · obtain ⟨Q,R,data,_,_,neg,pos⟩ := fixed_joint_reversal hn hp ij hc cp low
      exact neg.not_gt ((obs Q R data).mpr pos)
    · obtain ⟨u,u0,u1⟩ := label_pair hn ij
      let W := Triangle.route u hpos.le le_rfl hp
      have data : RunAgree (W false) (W true) t r :=
        (runAgree_iff ..).mpr (Triangle.agree u hpos.le le_rfl hp low)
      have f := Triangle.triangle_evidential_gain u hpos.le le_rfl hp false c
      have g := Triangle.triangle_evidential_gain u hpos.le le_rfl hp true c
      simp only [u0,u1,Bool.false_eq_true,↓reduceIte] at f g
      have less : p*(1+2*p^2)/(1+p+p^2) < p := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [mul_pos (sq_pos_of_pos hpos) (sub_pos.mpr hp)]
      have eq := obs _ _ data
      simp only [evidential_eq,W] at eq
      exact (show ¬ _ from not_lt_of_gt (show (W false).evidentialValue i j true c <
        (W false).evidentialValue i j false c by dsimp [W]; linarith)).elim
        (eq.mpr (by linarith))
  · rintro ⟨ht,hr⟩ Q R data
    rw [(interpreter_policy_values_eq Q R ht hr data).2]

end PolicyIdentification.Execution
