module

public import PolicyIdentification.Active.CommonSign

/-!
# The law-free dichotomy for actual stack executions
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Execution

open ProgramEquilibrium Finset
open scoped ENNReal BigOperators

variable {n : ℕ} {p : ℝ}

theorem hiddenEpisode_eq (Q : PolicyIdentification.Routing (Fin n) p) (w : (Fin n → Bool) → ℝ)
    {m : ℕ} (labels : Fin m → Fin n) (bits : Fin m → Bool) :
    HiddenLaw.episode Q w labels bits = Active.passiveMassLaw Q w labels bits := by
  unfold HiddenLaw.episode Active.passiveMassLaw conditionalMass
  simp only [listReturns_eq_prod, ENNReal.toReal_prod, root_mass]

/-- **Law-free identification is the pair condition, for interpreter runs.** Single substituted
runs identify the routing under every installation law exactly when, for every ordered pair,
some substitution replaces the second player while the first is observed. -/
theorem interpreter_law_free_iff (𝒥 : Finset (Finset (Fin n))) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ (v : HiddenLaw.Law n) (Q R : PolicyIdentification.Routing (Fin n) p),
      (∀ J ∈ 𝒥, ∀ (c : Fin n → Bool) (j : Fin n),
        lawDesignEpisode Q v.mass J c ![j] ![true] = lawDesignEpisode R v.mass J c ![j] ![true]) →
          Q.weight = R.weight) ↔
      Active.PairCondition 𝒥 := by
  rw [Active.pairCondition_iff]
  rw [← Active.law_free_iff 𝒥 hp0 hp1]
  constructor
  · intro h w wnn wsum Q R hdata
    exact h ⟨w, wnn, wsum⟩ Q R (by simpa only [lawDesignEpisode_eq] using hdata)
  · intro h v Q R hdata
    exact h v.mass v.nonneg v.total Q R (by simpa only [lawDesignEpisode_eq] using hdata)

/-- **No budget helps without the pair condition.** If `a` is never substituted while `b` is
observed, then under the law in which all players share one fair sign two different routings
have identical laws for every interpreter list of every length, passive or substituted. -/
theorem interpreter_common_sign (𝒥 : Finset (Finset (Fin n))) {a b : Fin n} (hab : a ≠ b)
    (hunc : ∀ J ∈ 𝒥, a ∈ J → b ∈ J) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (v : HiddenLaw.Law n) (Q R : PolicyIdentification.Routing (Fin n) p),
      Q.weight ≠ R.weight ∧
      (∀ {m : ℕ} (labels : Fin m → Fin n) (bits : Fin m → Bool),
        HiddenLaw.episode Q v.mass labels bits = HiddenLaw.episode R v.mass labels bits) ∧
      ∀ J ∈ 𝒥, ∀ (c : Fin n → Bool) {m : ℕ} (labels : Fin m → Fin n) (bits : Fin m → Bool),
        lawDesignEpisode Q v.mass J c labels bits = lawDesignEpisode R v.mass J c labels bits := by
  obtain ⟨Q, R, hne, hpass, hsub⟩ := Active.exists_common_sign_witness hab hunc hp0 hp1
    Active.commonSign (fun s hs ↦ Active.commonSign_support hs a b)
  refine ⟨⟨Active.commonSign, Active.commonSign_nonneg, Active.commonSign_total⟩, Q, R, hne,
    fun labels bits ↦ ?_, fun J hJ c m labels bits ↦ ?_⟩
  · rw [hiddenEpisode_eq, hiddenEpisode_eq]
    exact hpass labels bits
  · rw [lawDesignEpisode_eq, lawDesignEpisode_eq]
    exact hsub J hJ c labels bits

end PolicyIdentification.Execution
