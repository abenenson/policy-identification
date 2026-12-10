module

public import PolicyIdentification.Adaptive
public import PolicyIdentification.Command
public import PolicyIdentification.Reversal
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! # History-dependent experiments with independent episode resets -/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Execution

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

variable {n : ℕ} {p : ℝ} (Q : Routing (Fin n) p)

/-- Record the first answer ahead of the remaining transcript. -/
def prepend (b : Bool) : List Bool ↪ List Bool := ⟨List.cons b, List.cons_injective⟩

/-- All terminal answer strings, including those of probability zero. -/
def answers : Experiment (Fin n) → Finset (List Bool)
  | .stop => {[]}
  | .query _ child =>
    ((answers (child false)).map (prepend false)) ∪ ((answers (child true)).map (prepend true))

private theorem sum_conditional (s : Fin n → Bool) (T : Experiment (Fin n)) :
    ∑ bs ∈ answers T, Experiment.conditionalLeaf Q.channel s T bs = 1 := by
  induction T with
  | stop => simp [answers, Experiment.conditionalLeaf]
  | query i child ih =>
    have disj : Disjoint ((answers (child false)).map (prepend false))
        ((answers (child true)).map (prepend true)) := by
      simp [Finset.disjoint_left, prepend]
    rw [answers, Finset.sum_union disj]
    simp only [Finset.sum_map, prepend, Function.Embedding.coeFn_mk, Experiment.conditionalLeaf,
      ← Finset.mul_sum, ih, mul_one, bitMass, sign]
    ring

private theorem conditional_nonneg (s : Fin n → Bool) (T : Experiment (Fin n)) (bs : List Bool) :
    0 ≤ Experiment.conditionalLeaf Q.channel s T bs := by
  induction T generalizing bs with
  | stop => cases bs <;> simp [Experiment.conditionalLeaf]
  | query i child ih =>
    cases bs with
    | nil => rfl
    | cons b bs => exact mul_nonneg (root_mass Q s i b ▸ ENNReal.toReal_nonneg) (ih b bs)

private theorem conditional_off_tree (s : Fin n → Bool) (T : Experiment (Fin n)) (bs : List Bool)
    (h : bs ∉ answers T) : Experiment.conditionalLeaf Q.channel s T bs = 0 := by
  induction T generalizing bs with
  | stop => cases bs <;> simp_all [answers, Experiment.conditionalLeaf]
  | query i child ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have hb : bs ∉ answers (child b) := by
        cases b <;> simpa [answers, prepend] using h
      simp [Experiment.conditionalLeaf, ih b bs hb]

/-- At a fresh fair installation the observer receives the terminal string of the chosen tree. -/
noncomputable def leafLaw (T : Experiment (Fin n)) : PMF (List Bool) :=
  PMF.ofFinset (fun bs ↦ ENNReal.ofReal (𝔼 s, Experiment.conditionalLeaf Q.channel s T bs))
    (answers T) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun bs _ ↦
        Finset.expect_nonneg fun s _ ↦ conditional_nonneg Q s T bs),
        ← Finset.expect_sum_comm]
      simp [sum_conditional]) (by
        intro bs hb
        simp [conditional_off_tree Q _ T bs hb])

/-- A deterministic capped tree yields the same probability distribution at its leaves. -/
theorem leafLaw_eq_of_runAgree {R : Routing (Fin n) p} {t r : ℕ} (h : RunAgree Q R t r)
    (T : Experiment (Fin n)) (cap : T.Capped t r) : leafLaw Q T = leafLaw R T := by
  ext bs
  have he := Experiment.leafMass_eq_of_agree (PMF.pure ()) (fun _ ↦ T) (fun _ ↦ cap)
    ((runAgree_iff Q R t r).mp h) bs
  simp [Experiment.leafMass] at he
  simp only [leafLaw, PMF.ofFinset_apply, he]

scoped instance : MeasurableSpace (List Bool) := ⊤
scoped instance : MeasurableSingletonClass (List Bool) := ⟨fun _ ↦ trivial⟩

/-- A fixed private seed specifies a first tree and a next tree at every observed history. -/
structure Schedule (n : ℕ) where
  first : Experiment (Fin n)
  next (k : ℕ) : (Finset.Iic k → List Bool) → Experiment (Fin n)

/-- The next episode resamples the installation independently given the chosen tree. -/
noncomputable def nextKernel (A : Schedule n) (k : ℕ) :
    Kernel (Finset.Iic k → List Bool) (List Bool) :=
  Kernel.ofFunOfCountable fun hist ↦ (leafLaw Q (A.next k hist)).toMeasure

noncomputable instance (A : Schedule n) (k : ℕ) : IsMarkovKernel (nextKernel Q A k) :=
  ⟨fun h ↦ (inferInstance : IsProbabilityMeasure ((leafLaw Q (A.next k h)).toMeasure))⟩

/-- Law of the entire countable sequence of answer strings under an adaptive schedule. -/
noncomputable def transcriptLaw (A : Schedule n) : Measure (ℕ → List Bool) :=
  Kernel.trajMeasure (X := fun _ ↦ List Bool) (leafLaw Q A.first).toMeasure (nextKernel Q A)

noncomputable instance (A : Schedule n) : IsProbabilityMeasure (transcriptLaw Q A) :=
  inferInstanceAs (IsProbabilityMeasure (Kernel.trajMeasure _ _))

/-- Single-episode agreement survives countably many fresh installations, even when the
observer chooses each next experiment from all preceding transcripts. -/
theorem transcriptLaw_eq_of_runAgree {R : Routing (Fin n) p} {t r : ℕ} (h : RunAgree Q R t r)
    (A : Schedule n) (hf : A.first.Capped t r) (hn : ∀ k hist, (A.next k hist).Capped t r) :
    transcriptLaw Q A = transcriptLaw R A := by
  have hk : nextKernel Q A = nextKernel R A := by
    funext k
    apply DFunLike.ext
    intro hist
    exact congrArg PMF.toMeasure (leafLaw_eq_of_runAgree Q h _ (hn k hist))
  simp only [transcriptLaw, leafLaw_eq_of_runAgree Q h _ hf, hk]

/-- Mix over an independent private seed for the whole schedule. The seed can be a
stream of private coins, so choices can remain correlated across episodes. -/
noncomputable def mixedTranscriptLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Schedule n) : Measure (ℕ → List Bool) :=
  μ.bind fun z ↦ transcriptLaw Q (A z)

theorem mixedTranscriptLaw_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Ω → Schedule n)
    (hm : AEMeasurable (fun z ↦ transcriptLaw Q (A z)) μ) :
    IsProbabilityMeasure (mixedTranscriptLaw Q μ A) := by
  constructor
  rw [mixedTranscriptLaw, Measure.bind_apply MeasurableSet.univ hm]
  simp

/-- The two complete transcript measures agree after private randomization. -/
theorem mixedTranscriptLaw_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Schedule n) {R : Routing (Fin n) p} {t r : ℕ} (h : RunAgree Q R t r)
    (hf : ∀ z, (A z).first.Capped t r)
    (hn : ∀ z k hist, ((A z).next k hist).Capped t r) :
    mixedTranscriptLaw Q μ A = mixedTranscriptLaw R μ A := by
  simp only [mixedTranscriptLaw, transcriptLaw_eq_of_runAgree Q h _ (hf _) (hn _)]

/-- Below either cutoff two networks give the same infinite law for every capped
schedule, while the same code replacement has strictly opposite causal incentives. -/
theorem transcript_reversal (hn : 3 ≤ n) {a c : ℝ} (ha : 0 < a) (hap : a ≤ p)
    (hp : p < 1) (hl : a^2 < c) (hu : c < a) {t r : ℕ} (low : t ≤ 3 ∨ r ≤ 2) :
    ∃ (Q R : Routing (Fin n) p) (i j : Fin n),
      causal Q i j true c < causal Q i j false c ∧
      causal R i j false c < causal R i j true c ∧
      ∀ A : Schedule n, A.first.Capped t r → (∀ k hist, (A.next k hist).Capped t r) →
        transcriptLaw Q A = transcriptLaw R A := by
  let u : Fin 3 ⊕ Fin (n-3) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  obtain ⟨agree, forward, reverse⟩ := Triangle.reversal u ha.le hap hp low hl hu
  refine ⟨Triangle.route u ha.le hap hp false, Triangle.route u ha.le hap hp true,
    u (.inl 0), u (.inl 1), ?_, ?_, ?_⟩
  · simpa only [causal_eq] using forward
  · simpa only [causal_eq] using reverse
  · exact transcriptLaw_eq_of_runAgree _ ((runAgree_iff ..).mpr agree)

/-- Even the complete randomized transcript law leaves a rational-cost causal choice
and a rational-cost evidential choice undecided. The same two networks work for all
observers. Each gain compares the two constants in the installed interpreter. -/
theorem infinite_choice_reversals (hn : 3 ≤ n) (hp : 0 < p) (hp' : p < 1) {t r : ℕ}
    (low : t ≤ 3 ∨ r ≤ 2) :
    ∃ (Q R : Routing (Fin n) p) (i j : Fin n) (c e : ℚ),
      (causal Q i j true c < causal Q i j false c ∧ causal R i j false c < causal R i j true c) ∧
      (evidential Q i j true e < evidential Q i j false e ∧
        evidential R i j false e < evidential R i j true e) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → Schedule n),
        (∀ z, (A z).first.Capped t r) → (∀ z k hist, ((A z).next k hist).Capped t r) →
        mixedTranscriptLaw Q μ A = mixedTranscriptLaw R μ A := by
  obtain ⟨Q, R, i, j, c, e, agree, cf, cr, ef, er⟩ := choice_reversals hn hp hp' low
  exact ⟨Q, R, i, j, c, e, ⟨cf, cr⟩, ⟨ef, er⟩, fun μ A ↦ mixedTranscriptLaw_eq Q μ A agree⟩

/-- One rational price separates both rules against every measurable randomized
schedule at the lower budgets. The mixed transcript is a probability measure. -/
theorem joint_transcript_reversal (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a) (hap : a ≤ p)
    (hp : p < 1) {t r : ℕ} (low : t ≤ 3 ∨ r ≤ 2) :
    ∃ (Q R : Routing (Fin n) p) (i j : Fin n) (c : ℚ), a^2 < (c : ℝ) ∧ (c : ℝ) < a ∧
      (causal Q i j true c < causal Q i j false c ∧ causal R i j false c < causal R i j true c) ∧
      (evidential Q i j true c < evidential Q i j false c ∧
        evidential R i j false c < evidential R i j true c) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Ω → Schedule n), (∀ z, (A z).first.Capped t r) →
        (∀ z k hist, ((A z).next k hist).Capped t r) →
        AEMeasurable (fun z ↦ transcriptLaw Q (A z)) μ →
        IsProbabilityMeasure (mixedTranscriptLaw Q μ A) ∧
          mixedTranscriptLaw Q μ A = mixedTranscriptLaw R μ A := by
  let u : Fin 3 ⊕ Fin (n-3) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  obtain ⟨c, hl, hu, ef, er⟩ := Triangle.joint_reversal u ha.le hap hp ha
  obtain ⟨data, cf, cr⟩ := Triangle.reversal u ha.le hap hp low hl hu
  refine ⟨Triangle.route u ha.le hap hp false, Triangle.route u ha.le hap hp true,
    u (.inl 0), u (.inl 1), c, hl, hu, ?_, ?_, ?_⟩
  · simpa only [causal_eq] using And.intro cf cr
  · simpa only [evidential_eq] using And.intro ef er
  · intro Ω _ μ _ A hf hx hm
    exact ⟨mixedTranscriptLaw_probability _ μ A hm,
      mixedTranscriptLaw_eq _ μ A ((runAgree_iff ..).mpr data) hf hx⟩

/-- At each prescribed pair and interior price, the two strict reversals survive
every capped randomized schedule with a sampled probability law on transcripts. -/
theorem fixed_joint_transcript_reversal (hn : 3 ≤ n) (hp : p < 1) {i j : Fin n} (ij : i ≠ j)
    {c : ℝ} (hc : 0 < c) (cp : c < p) {t r : ℕ} (low : t ≤ 3 ∨ r ≤ 2) :
    ∃ Q R : Routing (Fin n) p,
      (causal Q i j true c < causal Q i j false c ∧ causal R i j false c < causal R i j true c) ∧
      (evidential Q i j true c < evidential Q i j false c ∧
        evidential R i j false c < evidential R i j true c) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Ω → Schedule n), (∀ z, (A z).first.Capped t r) →
        (∀ z k hist, ((A z).next k hist).Capped t r) →
        AEMeasurable (fun z ↦ transcriptLaw Q (A z)) μ →
        IsProbabilityMeasure (mixedTranscriptLaw Q μ A) ∧
          mixedTranscriptLaw Q μ A = mixedTranscriptLaw R μ A := by
  obtain ⟨Q,R,data,cf,cr,ef,er⟩ := fixed_joint_reversal hn hp ij hc cp low
  refine ⟨Q,R,⟨cf,cr⟩,⟨ef,er⟩,?_⟩
  intro Ω _ μ _ A hf hx hm
  exact ⟨mixedTranscriptLaw_probability _ μ A hm,mixedTranscriptLaw_eq _ μ A data hf hx⟩

end PolicyIdentification.Execution
