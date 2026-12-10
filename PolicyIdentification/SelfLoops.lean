module

public import PolicyIdentification.Command

/-! # Erasing unobserved self-calls in copy programs

The upstream routing type allows diagonal weights. Removing self-calls preserves
the return law at every installation and under constant command substitution.
-/

@[expose] public section
namespace PolicyIdentification.SelfLoops

open Finset Matrix ProgramEquilibrium
open scoped BigOperators ENNReal

variable {n : ℕ} {p : ℝ} (W : ProgramEquilibrium.Routing (Fin n) p)

/-- Each draw has a positive chance of stopping or selecting a different player. -/
theorem escape_pos (i : Fin n) : 0 < 1 - W.weight i i :=
  sub_pos.mpr ((single_le_sum (fun j _ ↦ W.nonneg i j) (mem_univ i)).trans_lt
    ((W.row_le i).trans_lt W.lt_one))

/-- Off-diagonal call weights before normalization. -/
def off (i j : Fin n) := if j = i then 0 else W.weight i j

/-- Removing a self-call subtracts its contribution to a weighted continuation. -/
theorem off_sum (i : Fin n) (v : Fin n → ℝ) :
    ∑ j, off W i j * v j = ∑ j, W.weight i j * v j - W.weight i i * v i := by
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j ↦ W.weight i j * v j)
    (mem_univ i)]
  simp only [off, ite_true, zero_mul, add_zero, add_sub_cancel_right]
  exact sum_congr rfl fun j hj ↦ by simp [ne_of_mem_erase hj]

/-- The off-diagonal row sum equals its original total less its self-call weight. -/
theorem off_total (i : Fin n) : ∑ j, off W i j = ∑ j, W.weight i j - W.weight i i := by
  simpa using off_sum W i (fun _ ↦ 1)

/-- Condition each row on the first draw that does not call itself. -/
noncomputable def erase : PolicyIdentification.Routing (Fin n) p where
  weight i j := off W i j / (1 - W.weight i i)
  nonneg i j := div_nonneg (by unfold off; split <;> simp [W.nonneg]) (escape_pos W i).le
  loopless i := by simp [off]
  budget i := by
    rw [← sum_div, div_le_iff₀ (escape_pos W i), off_total]
    nlinarith [W.row_le i, mul_nonneg (W.nonneg i i) (sub_nonneg.mpr W.lt_one.le)]
  subcritical := W.lt_one

private theorem stop_erase (i : Fin n) :
    (erase W).stop i = (1 - ∑ j, W.weight i j) / (1-W.weight i i) := by
  simp only [Routing.stop, erase, ← sum_div, off_total]
  field_simp [(escape_pos W i).ne']
  ring

/-- Removing the diagonal term gives the same local first-step equation, for any
reward and continuation. This also applies at every non-target row of a first-hit problem. -/
private theorem balance_iff (i : Fin n) (v : Fin n → ℝ) (u : ℝ) :
    (v i = (1 - ∑ j, W.weight i j) * u + ∑ j, W.weight i j * v j) ↔
    (v i = (erase W).stop i * u + ∑ j, (erase W).weight i j * v j) := by
  rw [stop_erase]
  simp only [erase, div_mul_eq_mul_div, ← sum_div, off_sum, ← add_div]
  rw [eq_div_iff (escape_pos W i).ne']
  constructor <;> intro h <;> linarith

/-- Marking the target gives identical first-entry probabilities in the two routings. -/
theorem firstHit_erase (x i : Fin n) : W.firstHit x i = (erase W).hit x i := by
  rw [Execution.hit_eq_firstHit _ W.positive]
  apply congrFun (W.first_hit_unique i _ ?_).symm
  funext j
  by_cases hj : j = i
  · subst j
    simp [ProgramEquilibrium.Routing.hitStep]
  · simp only [ProgramEquilibrium.Routing.hitStep, ite_eq_right hj]
    symm
    let A := Execution.routing (erase W) W.positive
    simpa only [mul_zero, zero_add] using
      ((balance_iff W j (fun k ↦ A.firstHit k i) 0).mpr (by
        simp only [mul_zero, zero_add]; exact A.first_hit_of_ne hj))

/-- Install the raw stop-or-call row, including a fresh recursive call on a diagonal draw. -/
noncomputable def policies (s : Fin n → Bool) : Policies (OpenCalls n) := fun i ↦
  (Execution.rowChoice (W.weight i) (W.nonneg i) ((W.row_le i).trans W.lt_one.le)).map
    (Execution.plan s i)

noncomputable def profile (s : Fin n → Bool) : Profile (OpenCalls n) := install (policies W s)

/-- Equality of the actual root answer laws at each fixed installation. In particular
marking one stopping label gives identical endpoint probabilities. -/
theorem root_erase (s : Fin n → Bool) (i : Fin n) (b : Bool) :
    (mass (profile W s) i b).toReal = (mass (Execution.profile (erase W) s) i b).toReal := by
  rw [congrFun (Execution.root_channel (erase W) s b) i]
  let m j := (mass (profile W s) j b).toReal
  let v (j : Fin n) : ℝ := if b = s j then 1 else 0
  apply congrFun (((erase W).reward_unique v m ?_).symm) i
  funext j
  rw [Pi.add_apply, mulVec_diagonal]
  apply (balance_iff W j m (v j)).mp
  exact Execution.copy_mass_balance W.weight W.nonneg (fun k ↦ (W.row_le k).trans W.lt_one.le)
    s (profile W s) j rfl b

/-- The fresh-run list laws agree after averaging over the shared installation. -/
theorem episode_erase {J : Type*} [Fintype J] (labels : J → Fin n) (bits : J → Bool) :
    (𝔼 s, (Execution.listReturns (profile W s) labels bits).toReal) =
      Execution.episode (erase W) labels bits := by
  simp only [Execution.episode, Execution.listReturns_eq_prod, ENNReal.toReal_prod, root_erase]

private def kill (i : Fin n) : ProgramEquilibrium.Routing (Fin n) p where
  weight j k := if j = i then 0 else W.weight j k
  nonneg j k := by split <;> simp [W.nonneg]
  row_le j := by by_cases h : j = i <;> simp [h, W.positive.le, W.row_le]
  positive := W.positive
  lt_one := W.lt_one


private theorem erase_kill (i : Fin n) : erase (kill W i) = (erase W).replace i := by
  apply PolicyIdentification.Routing.ext
  funext j k
  by_cases h : j = i <;> simp [erase, kill, Routing.replace, off, h]

private theorem profile_kill (s : Fin n → Bool) (i : Fin n) (b : Bool) :
    replace (profile W s) i (Execution.constant i b) = profile (kill W i) (Function.update s i b) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [replace, Function.update_self]
    apply Execution.install_congr_at
    have hz : Execution.rowChoice ((kill W i).weight i) ((kill W i).nonneg i)
        (((kill W i).row_le i).trans W.lt_one.le) = PMF.pure none := by
      ext o
      cases o <;> simp [kill, PMF.pure_apply]
    simp [policies, hz, Execution.plan, PMF.pure_map]
  · rw [replace, Function.update_of_ne hj]
    apply Execution.install_congr_at
    have row : (kill W i).weight j = W.weight j := by simp [kill, hj]
    have plan : Execution.plan (Function.update s i b) j = Execution.plan s j := by
      funext o
      cases o <;> simp [Execution.plan, Function.update_of_ne hj]
    simp [policies, row, plan]

/-- Forcing either constant at any label preserves the complete post-command return law. -/
theorem command_erase (s : Fin n → Bool) (i j : Fin n) (b out : Bool) :
    (mass (replace (profile W s) i (Execution.constant i b)) j out).toReal =
      (mass (replace (Execution.profile (erase W) s) i (Execution.constant i b)) j out).toReal := by
  rw [profile_kill, Execution.replace_profile, root_erase, erase_kill]

/-- First entry in the raw stack program equals first entry in the loopless program,
including when the root is the target. -/
theorem entry_erase (s : Fin n → Bool) (x i : Fin n) :
    (rootEntry (profile W s) x i).toReal =
      (rootEntry (Execution.profile (erase W) s) x i).toReal := by
  rw [← Execution.hit_eq_root_entry _ W.positive, ← firstHit_erase]
  let P := profile W s
  apply congrFun (W.first_hit_unique i (fun j ↦ (rootEntry P j i).toReal) ?_) x
  funext j
  by_cases hj : j = i
  · subst j
    rw [ProgramEquilibrium.Routing.hitStep, ite_eq_left rfl, rootEntry, entry_prob_step]
    simp [enter, entryStep]
  · rw [ProgramEquilibrium.Routing.hitStep, ite_eq_right hj]
    have step : rootEntry P j i = ∑ k, ENNReal.ofReal (W.weight j k) * rootEntry P k i :=
      Execution.copy_entry_row (fun x ↦ Execution.rowChoice (W.weight x) (W.nonneg x)
        ((W.row_le x).trans W.lt_one.le)) s hj
    rw [step, ENNReal.toReal_sum]
    · simp [ENNReal.toReal_mul, W.nonneg]
    · intro k _
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (entry_prob_le_one ..))

/-- Passive agreement for programs that may call themselves. -/
def RunAgree (R : ProgramEquilibrium.Routing (Fin n) p) (t r : ℕ) : Prop :=
  ∀ {k : ℕ} (L : Fin k → Fin n), Allowed L t r → ∀ bs,
    (𝔼 s : Fin n → Bool, (Execution.listReturns (profile W s) L bs).toReal) =
    (𝔼 s : Fin n → Bool, (Execution.listReturns (profile R s) L bs).toReal)

theorem runAgree_erase (R : ProgramEquilibrium.Routing (Fin n) p) (t r : ℕ) :
    RunAgree W R t r ↔ Execution.RunAgree (erase W) (erase R) t r := by
  simp only [RunAgree, Execution.RunAgree, episode_erase]

/-- Price a constant command by forcing it, or by conditioning on its baseline proposal. -/
noncomputable def value (condition : Bool) (i j : Fin n) (b : Bool) (c : ℝ) :=
  let success s := (mass (replace (profile W s) i (Execution.constant i b)) j true).toReal
  let proposal s := (mass (profile W s) i b).toReal
  (if condition then (𝔼 s, proposal s * success s) / (𝔼 s, proposal s) else 𝔼 s, success s) -
    if b then c else 0

theorem value_erase (condition : Bool) (i j : Fin n) (b : Bool) (c : ℝ) :
    value W condition i j b c =
      (if condition then Execution.evidential else Execution.causal) (erase W) i j b c := by
  cases condition <;> simp only [value, command_erase, root_erase, Execution.causal,
    Execution.evidential, Execution.success, Bool.false_eq_true, ↓reduceIte]

private theorem erase_surjective (hp : 0 < p) :
    Function.Surjective (erase (n := n) (p := p)) := by
  intro Q
  refine ⟨Execution.routing Q hp, PolicyIdentification.Routing.ext ?_⟩
  funext i j
  by_cases h : j = i <;> simp [erase, off, Execution.routing, Q.loopless, h]

/-- Exact raw root laws identify the normalized routing exactly at (4,3). -/
theorem identification_iff (hn : 3 ≤ n) (hp : 0 < p) (hp' : p < 1) (t r : ℕ) :
    (∀ W V : ProgramEquilibrium.Routing (Fin n) p, RunAgree W V t r →
      (erase W).weight = (erase V).weight) ↔ 4 ≤ t ∧ 3 ≤ r := by
  simp only [runAgree_erase]
  exact ((erase_surjective (n := n) hp).forall₂ (p := fun Q R ↦
    Execution.RunAgree Q R t r → Q.weight = R.weight)).symm.trans
      (Execution.interpreter_identification_iff hn hp hp' t r)

/-- For either decision rule, allowing unobserved self-calls leaves the sharp (4,3)
cutoff for all strict choices intact. The statements refer to actual raw stack programs. -/
theorem choices_iff (condition : Bool) (hn : 3 ≤ n) (hp : 0 < p) (hp' : p < 1) (t r : ℕ) :
    (∀ Q R : ProgramEquilibrium.Routing (Fin n) p, RunAgree Q R t r →
      ∀ (i j : Fin n) (c : ℚ), value Q condition i j false c < value Q condition i j true c ↔
        value R condition i j false c < value R condition i j true c) ↔ 4 ≤ t ∧ 3 ≤ r := by
  simp only [runAgree_erase, value_erase]
  let V := if condition then @Execution.evidential n p else @Execution.causal n p
  refine ((erase_surjective (n := n) hp).forall₂ (p := fun Q R ↦ Execution.RunAgree Q R t r →
    ∀ (i j : Fin n) (c : ℚ), V Q i j false c < V Q i j true c ↔
      V R i j false c < V R i j true c)).symm.trans ?_
  dsimp only [V]
  cases condition <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first | exact Execution.interpreter_causal_choices_iff hn hp hp' t r
          | exact Execution.interpreter_evidential_choices_iff hn hp hp' t r

private def diagonalOnly (hp : 0 < p) (hp' : p < 1) (a : ℝ) (ha : 0 ≤ a) (hle : a ≤ p) :
    ProgramEquilibrium.Routing (Fin n) p where
  weight i j := if j = i then a else 0
  nonneg i j := by split <;> simp [ha]
  row_le i := by simpa using hle
  positive := hp
  lt_one := hp'

/-- A diagonal-only call and an immediate return have the same passive laws at
every budget, although the raw weights differ. -/
theorem raw_not_identified (hn : 0 < n) (hp : 0 < p) (hp' : p < 1) :
    ∃ Q R : ProgramEquilibrium.Routing (Fin n) p, Q.weight ≠ R.weight ∧
      ∀ t r, RunAgree Q R t r := by
  let Q := diagonalOnly (n := n) hp hp' p hp.le le_rfl
  let R := diagonalOnly (n := n) hp hp' 0 le_rfl hp.le
  have erased : erase Q = erase R := by
    apply PolicyIdentification.Routing.ext
    funext i j
    by_cases h : j = i <;> simp [erase, off, Q, R, diagonalOnly, h]
  refine ⟨Q, R, ?_, fun t r ↦ (runAgree_erase Q R t r).mpr ?_⟩
  · intro h
    let i : Fin n := ⟨0, hn⟩
    have eq := congrArg (fun w : Fin n → Fin n → ℝ ↦ w i i) h
    exact hp.ne' (by simpa [Q, R, diagonalOnly] using eq)
  · rw [erased]
    exact fun _ _ _ ↦ rfl

/-- Once the normalized routing is known, its compatible raw self-call probabilities
form independent closed intervals. A row at the budget has no hidden self-call. -/
theorem diagonal_fiber (Q : PolicyIdentification.Routing (Fin n) p) (hp : 0 < p)
    (z : Fin n → ℝ) :
    (∃ W : ProgramEquilibrium.Routing (Fin n) p, erase W = Q ∧ ∀ i, W.weight i i = z i) ↔
      ∀ i, 0 ≤ z i ∧ z i ≤ (p - ∑ j, Q.weight i j) / (1 - ∑ j, Q.weight i j) := by
  let total (i) := ∑ j, Q.weight i j
  have positive (i) : 0 < 1 - total i := Q.stop_pos i
  constructor
  · rintro ⟨W, rfl, diag⟩ i
    refine ⟨diag i ▸ W.nonneg i i, (le_div_iff₀ ((erase W).stop_pos i)).mpr ?_⟩
    have row : (∑ j, (erase W).weight i j) * (1-W.weight i i) = ∑ j, W.weight i j - W.weight i i := by
      simp [erase, ← sum_div, off_total, (escape_pos W i).ne']
    rw [← diag i]
    change W.weight i i * (1 - ∑ j, (erase W).weight i j) ≤ _
    linarith [W.row_le i]
  · intro bounds
    have upper (i) : z i < 1 := (bounds i).2.trans_lt
      ((div_lt_one (positive i)).mpr (sub_lt_sub_right Q.subcritical _))
    let W : ProgramEquilibrium.Routing (Fin n) p := {
      weight := fun i j ↦ (if j = i then z i else 0) + (1-z i) * Q.weight i j
      nonneg := fun i j ↦ add_nonneg (by split <;> simp [(bounds i).1])
        (mul_nonneg (sub_nonneg.mpr (upper i).le) (Q.nonneg ..))
      row_le := by
        intro i
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← mul_sum]
        have h := (le_div_iff₀ (positive i)).mp (bounds i).2
        dsimp [total] at h
        linarith
      positive := hp
      lt_one := Q.subcritical }
    have diag (i) : W.weight i i = z i := by simp [W, Q.loopless]
    refine ⟨W, PolicyIdentification.Routing.ext ?_, diag⟩
    funext i j
    by_cases hij : j = i
    · subst j
      simp [erase, off, Q.loopless]
    · simp [erase, off, hij, W, Q.loopless, (sub_pos.mpr (upper i)).ne']

end PolicyIdentification.SelfLoops
