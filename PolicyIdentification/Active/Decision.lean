module

public import PolicyIdentification.Active.Chain
public import PolicyIdentification.HiddenCommand

/-! # Command values from substitutions under unknown installation laws -/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Execution

open Active HiddenLaw Finset
variable {n : ℕ} {p : ℝ}

/-- Individual replacements are the design of singleton replacement sets. -/
theorem singleton_design_iff (I : Finset (Fin n)) (Q R : Routing (Fin n) p) (t r : ℕ) :
    DesignRunAgree (I.image fun i ↦ {i}) Q R t r ↔ ActiveRunAgree I Q R t r := by
  have single (P : Routing (Fin n) p) (i : Fin n) (c : Fin n → Bool) {m : ℕ}
      (l : Fin m → Fin n) (x : Fin m → Bool) :
      designEpisode P {i} c l x = doEpisode P i (c i) l x := by
    simp [designEpisode, doEpisode, substitute_singleton]
  constructor
  · intro h
    refine ⟨h.1, fun i hi b m l cap x ↦ ?_⟩
    simpa only [single] using h.2 {i} (mem_image.mpr ⟨i, hi, rfl⟩) (fun _ ↦ b) l cap x
  · intro h
    refine ⟨h.1, fun J hJ c m l cap x ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hJ
    simpa only [single] using h.2 i hi (c i) l cap x

/-- The abstract single-target and design data have the same singleton specialization. -/
theorem singleton_abstract_iff (I : Finset (Fin n)) (Q R : Routing (Fin n) p) (t r : ℕ) :
    DesignAgree (I.image fun i ↦ {i}) Q R t r ↔ Active.SingleAgree I Q R t r := by
  rw [← designRunAgree_iff, ← activeRunAgree_iff, singleton_design_iff]

/-- Under any law a single root at the outcome reads the value of the assigned command. -/
theorem singleton_command_value (Q : Routing (Fin n) p) (v : Law n) (i j : Fin n)
    (b : Bool) (c : ℝ) :
    HiddenLaw.causal Q v i j b c =
      lawDesignEpisode Q v.mass {i} (fun _ ↦ b) ![j] ![true] - (if b then c else 0) := by
  simp [HiddenLaw.causal, average, lawDesignEpisode, substitute_singleton, listReturns_eq_prod,
    success]

/-- A contrast of assignments measures one absorption probability under any installation law. -/
theorem absorption_contrast (Q : Routing (Fin n) p) (v : Law n) (J : Finset (Fin n))
    {k : Fin n} (hk : k ∈ J) (j : Fin n) :
    lawDesignEpisode Q v.mass J (fun i ↦ decide (i = k)) ![j] ![true] -
      lawDesignEpisode Q v.mass J (fun _ ↦ false) ![j] ![true] = (cut Q J).channel j k := by
  simp only [lawDesignEpisode_eq, setMassLaw_single Q v.mass v.total]
  linarith [absorb_diff Q J j hk]

/-- Covering just the command target suffices for all its causal choices under unknown laws. -/
theorem covered_command_gain {𝒥 : Finset (Finset (Fin n))} (Q R : Routing (Fin n) p)
    (v w : Law n) (i j : Fin n) (price : ℝ) (cover : ∀ k, k ≠ i → Covers 𝒥 k i)
    (data : ∀ J ∈ 𝒥, ∀ c k, lawDesignEpisode Q v.mass J c ![k] ![true] =
      lawDesignEpisode R w.mass J c ![k] ![true]) :
    HiddenLaw.causal Q v i j true price - HiddenLaw.causal Q v i j false price =
    HiddenLaw.causal R w i j true price - HiddenLaw.causal R w i j false price := by
  have hit := hit_col_eq_of_covered (Q := Q) (R := R) (𝒥 := 𝒥) (by
    intro J hJ l k hk
    rw [← absorption_contrast Q v J hk, ← absorption_contrast R w J hk, data J hJ, data J hJ])
    i (fun k h ↦ cover k h.symm) j
  simp only [(value_form ..).1, hit, ite_true]
  ring

/-- Complete coverage and passive pairs of distinct roots identify both command values. -/
theorem covered_command_values {𝒥 : Finset (Finset (Fin n))} (cover : PairCondition 𝒥)
    (Q R : Routing (Fin n) p) (v w : Law n)
    (data : ∀ J ∈ 𝒥, ∀ c k, lawDesignEpisode Q v.mass J c ![k] ![true] =
      lawDesignEpisode R w.mass J c ![k] ![true])
    (single : ∀ k b, HiddenLaw.episode Q v.mass ![k] ![b] = HiddenLaw.episode R w.mass ![k] ![b])
    (cross : ∀ k l, k ≠ l → ∀ x : Fin 2 → Bool,
      HiddenLaw.episode Q v.mass ![k,l] x = HiddenLaw.episode R w.mass ![k,l] x)
    (i j : Fin n) (b : Bool) (price : ℝ) :
    HiddenLaw.causal Q v i j b price = HiddenLaw.causal R w i j b price ∧
    HiddenLaw.evidential Q v i j b price = HiddenLaw.evidential R w i j b price := by
  obtain rfl := Routing.ext (interpreter_pair_condition_any_law 𝒥
    cover Q R v w data)
  apply HiddenLaw.values_of_pairs Q v w single (complete_pair_laws Q v w single cross)

/-- A repeat and two roots identify exactly when no three labels are twins. -/
theorem two_repeat_iff (𝒥 : Finset (Finset (Fin n))) (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1) :
    RunIdentifies 𝒥 p 2 2 ↔ ¬ ThreeTwins 𝒥 := by
  obtain ⟨triple, twins, covered, rest⟩ := interpreter_design_ladder 𝒥 hn hp hp' 2 2
  constructor
  · intro ident three
    have := ((triple three).mp ident).1
    omega
  · intro three
    by_cases two : HasTwins 𝒥
    · exact (twins three two).2 (by decide)
    by_cases all : PairCondition 𝒥
    · exact (covered all).2 (by decide)
    · exact (rest two all).1 (by decide)

open scoped Classical in
/-- Complete classification of every three-player design at every subcritical budget. -/
theorem three_player_classification (𝒥 : Finset (Finset (Fin 3))) (hp : 0 < p) (hp' : p < 1)
    (t r : ℕ) : RunIdentifies 𝒥 p t r ↔
      if ThreeTwins 𝒥 then 4 ≤ t ∧ 3 ≤ r
      else if HasTwins 𝒥 then 2 ≤ t ∧ 2 ≤ r
      else if PairCondition 𝒥 then 1 ≤ t ∧ 1 ≤ r
      else 2 ≤ t ∧ (if p ≤ 1/3 then 1 ≤ r else 2 ≤ r) :=
  classification_up_to_four (by decide) (by decide) 𝒥 hp hp' t r

end PolicyIdentification.Execution
