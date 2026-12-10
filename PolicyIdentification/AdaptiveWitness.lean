module

public import PolicyIdentification.Command
public import ProgramEquilibrium.Recovery
public import Mathlib.Tactic.DeriveCountable
public import Mathlib.Data.NNRat.BigOperators

/-! # A terminating adaptive counterexample

A three-player script can remember a reference and use a fresh second response.
The two programs coincide at every installation before substitution. Their causal
and evidential choices at price 7/64 are both opposite.
-/

@[expose] public section
namespace PolicyIdentification.AdaptiveWitness

open ProgramEquilibrium Finset
open scoped ENNReal NNReal NNRat BigOperators

/-- A finite script with a fair private branch and a fresh call with two continuations. -/
inductive Tree
  | stop (b : Bool)
  | fair (left right : Tree)
  | ask (j : Fin 3) (no yes : Tree)
  deriving Countable

noncomputable instance : Encodable Tree := Encodable.ofCountable Tree

/-- Positive work states encode subtrees. State zero is reserved for entry. -/
noncomputable abbrev pc (t : Tree) := Encodable.encode t + 1

/-- Compile one node to a stack-machine instruction distribution. -/
noncomputable def instruction (x : Fin 3) : Tree → PMF (Instruction (OpenCalls 3) x)
  | .stop b => PMF.pure (.finish b)
  | .fair l r => Recovery.mix (1/2) (by norm_num) (.advance (pc l)) (.advance (pc r))
  | .ask j no yes => PMF.pure (.call j trivial (fun b ↦ if b then pc yes else pc no))

/-- A compiled finite tree starts at state zero and resumes at an encoded subtree. -/
noncomputable def machine (x : Fin 3) (root : Tree) : Program (OpenCalls 3) x
  | 0 => instruction x root
  | k+1 => instruction x ((Encodable.decode k).getD (.stop false))

private noncomputable def lift (q : ℚ≥0) : ℝ≥0∞ := ((q : ℝ≥0) : ℝ≥0∞)

/-- A finite reward interpreter. A missing outcome asks for the direct-call count. -/
private def eval (child : Fin 3 → Bool → ℚ≥0) (out : Option Bool) : Tree → ℚ≥0
  | .stop b => if out = some b then 1 else 0
  | .fair l r => (1/2)*eval child out l + (1/2)*eval child out r
  | .ask j no yes => (if out.isNone then 1 else 0) +
      child j false * eval child out no + child j true * eval child out yes

private noncomputable def readout (P : Recovery.OpenProfile 3) (x : Fin 3) (s : ℕ) :
    Option Bool → ℝ≥0∞
  | some b => resultMass P (.running x s []) b
  | none => occupation P (directReward P x (fun _ ↦ 1)) (.running x s [])

private def usesOnly (ok : Fin 3 → Prop) : Tree → Prop
  | .stop _ => True
  | .fair l r => usesOnly ok l ∧ usesOnly ok r
  | .ask j l r => ok j ∧ usesOnly ok l ∧ usesOnly ok r

private theorem law (P : Recovery.OpenProfile 3) (x : Fin 3) (root : Tree)
    (row : P x = machine x root) (child : Fin 3 → Bool → ℚ≥0)
    (out : Option Bool) (t : Tree) (s : ℕ) (code : P x s = instruction x t)
    (valid : usesOnly (fun j ↦ ∀ b, mass P j b = lift (child j b)) t) :
    readout P x s out = lift (eval child out t) := by
  have next (v : Tree) : P x (pc v) = instruction x v := by simp [row, pc, machine]
  induction t generalizing s with
  | stop b =>
    cases out with
    | none => simp [readout, direct_occupation_step P x s, code, instruction, eval, lift]
    | some o =>
      rw [readout, result_mass_step]
      by_cases h : o = b <;> simp [step, code, instruction, avg_map, dispatch, eval, lift, h]
  | fair l r hl hr =>
    have el := hl _ (next l) valid.1
    have er := hr _ (next r) valid.2
    have half : ENNReal.ofReal (1/2) = (2:ℝ≥0∞)⁻¹ := by norm_num [ENNReal.ofReal_div_of_pos]
    cases out with
    | none =>
      rw [readout, direct_occupation_step]
      simp only [code, instruction, Recovery.avg_mix, half, ENNReal.one_sub_inv_two]
      change _ * readout P x _ none + _ * readout P x _ none = _
      simp [el, er, eval, lift, div_eq_mul_inv]
    | some o =>
      rw [readout, result_mass_step]
      simp only [step, code, instruction, avg_map, Recovery.avg_mix, half, ENNReal.one_sub_inv_two]
      change _ * readout P x _ (some o) + _ * readout P x _ (some o) = _
      simp [el, er, eval, lift, div_eq_mul_inv]
  | ask j no yes hn hy =>
    have en := hn _ (next no) valid.2.1
    have ey := hy _ (next yes) valid.2.2
    have childLaw := valid.1
    let k := fun b : Bool ↦ if b then pc yes else pc no
    cases out with
    | none =>
      rw [readout, direct_occupation_step]
      simp only [code, instruction, avg_pure, returned, result_mass_enter, childLaw,
        Bool.false_eq_true, ↓reduceIte]
      change 1 + (_ * readout P x _ none + _ * readout P x _ none) = _
      simp [en, ey, eval, lift, add_assoc]
    | some o =>
      rw [readout, result_mass_step]
      simp only [step, code, instruction, avg_map, avg_pure]
      change resultMass P (graft [(x,k)] (enter j [])) o = _
      rw [result_mass_graft]
      simp only [returned, result_mass_enter, childLaw, resumeCallers, k, Bool.false_eq_true, ↓reduceIte]
      change _ * readout P x _ (some o) + _ * readout P x _ (some o) = _
      simp [en, ey, eval, lift]

private theorem uses_mono {v w : Fin 3 → Prop} (h : ∀ i, v i → w i) (t : Tree) :
    usesOnly v t → usesOnly w t := by
  induction t with
  | stop => exact id
  | fair _ _ hl hr => exact fun ok ↦ ⟨hl ok.1, hr ok.2⟩
  | ask j _ _ hl hr => exact fun ok ↦ ⟨h j ok.1, hl ok.2.1, hr ok.2.2⟩

abbrev Installation := Bool × Bool × Bool

/-- Copy a named child's returned bit. -/
def copy (j : Fin 3) : Tree := .ask j (.stop false) (.stop true)

/-- Player 0 supplies the reference, 1 receives the replacement, and 2 supplies the payoff. -/
def scripts (twoCalls : Bool) (s : Installation) (command : Option Bool) : Fin 3 → Tree :=
  let fallback := Tree.stop s.2.2
  let queried := if twoCalls then
    Tree.ask 0 (.ask 1 (.stop false) (copy 1)) (.ask 1 (copy 1) (.stop true))
    else Tree.fair (copy 1) (copy 0)
  ![.stop s.1, (match command with
    | some b => .stop b
    | none => .fair (copy 0) (.stop s.2.1)),
    .fair (.fair (.fair queried fallback) fallback) fallback]

/-- Install all three compiled scripts, optionally forcing player 1 to a constant. -/
noncomputable def profile (w : Bool) (s : Installation) (cmd : Option Bool) :
    Recovery.OpenProfile 3 := fun x ↦ machine x (scripts w s cmd x)

private def prediction (T : Fin 3 → Tree) : ℕ → Fin 3 → Option Bool → ℚ≥0
  | 0, _, _ => 0
  | k+1, x, out => eval (fun j b ↦ prediction T k j (some b)) out (T x)

private theorem ranked (w : Bool) (s : Installation) (cmd : Option Bool) (x : Fin 3) :
    usesOnly (· < x) (scripts w s cmd x) := by
  fin_cases x <;> cases cmd <;> cases w <;> simp [scripts, copy, usesOnly]

private theorem ranked_law (T : Fin 3 → Tree) (order : ∀ x, usesOnly (· < x) (T x))
    (k : ℕ) (x : Fin 3) (hx : x.val < k) (out : Option Bool) :
    readout (fun i ↦ machine i (T i)) x 0 out = lift (prediction T k x out) := by
  induction k generalizing x out with
  | zero => omega
  | succ k ih =>
    apply law _ _ _ rfl _ _ _ _ rfl
    apply uses_mono _ _ (order x)
    intro j hj b
    exact ih j (by change j.val < x.val at hj; omega) (some b)

private theorem prediction_correct (w : Bool) (s : Installation) (cmd : Option Bool)
    (k : ℕ) (x : Fin 3) (hx : x.val < k) (out : Option Bool) :
    readout (profile w s cmd) x 0 out = lift (prediction (scripts w s cmd) k x out) :=
  ranked_law _ (ranked w s cmd) k x hx out

private def prob (w : Bool) (s : Installation) (cmd : Option Bool) (x : Fin 3) (b : Bool) :=
  prediction (scripts w s cmd) 3 x (some b)

private theorem prob_mass (w : Bool) (s : Installation) (cmd : Option Bool) (x : Fin 3) (b : Bool) :
    mass (profile w s cmd) x b = lift (prob w s cmd x b) :=
  prediction_correct w s cmd 3 x x.isLt (some b)

/-- A player that returns the fixed command immediately. -/
noncomputable def fixed (b : Bool) := machine 1 (.stop b)

/-- Installing a fixed command edits every invocation of player 1 in the stack profile. -/
theorem substitution (w : Bool) (s : Installation) (b : Bool) :
    replace (profile w s none) 1 (fixed b) = profile w s (some b) := by
  funext x
  fin_cases x <;> simp [replace, profile, scripts, fixed, Function.update_of_ne]

/-- At each installation both worlds terminate, satisfy an expected direct-call bound
of one half and give identical root-answer laws at all three labels. -/
theorem passive (s : Installation) :
    (∀ w, Terminates (profile w s none) ∧ ExpectedBudget (profile w s none) (1/2)) ∧
      ∀ x b, mass (profile false s none) x b = mass (profile true s none) x b := by
  have cert : ∀ w s (x : Fin 3),
      prob w s none x false + prob w s none x true = 1 ∧
      prediction (scripts w s none) 3 x none ≤ 1/2 := by decide +kernel
  have eq : ∀ s x b, prob false s none x b = prob true s none x b := by decide +kernel
  refine ⟨fun w ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩, fun x b ↦ by rw [prob_mass, prob_mass, eq]⟩
  · rw [prob_mass, prob_mass]
    simpa [lift] using congrArg lift (cert w s x).1
  · have h := prediction_correct w s none 3 x x.isLt none
    change occupation _ _ (enter x []) = _ at h
    rw [occupation_weighted] at h
    simp only [mul_one] at h
    rw [h]
    have bound := (cert w s x).2
    change (↑(prediction (scripts w s none) 3 x none : ℝ≥0) : ℝ≥0∞) ≤ _
    rw [show ENNReal.ofReal (1/2) = ((1/2 : ℝ≥0) : ℝ≥0∞) by norm_num [ENNReal.ofReal_div_of_pos]]
    apply ENNReal.coe_le_coe.mpr
    have mono : Monotone (fun q : ℚ≥0 ↦ (q : ℝ≥0)) := by
      intro a b hab
      obtain ⟨k, rfl⟩ := exists_add_of_le hab
      simp
    simpa using mono bound

/-- Fresh lists of any length agree even conditional on the entire sign installation. -/
theorem list_eq (s : Installation) {m : ℕ} (labels : Fin m → Fin 3) (bits : Fin m → Bool) :
    Execution.listReturns (profile false s none) labels bits =
      Execution.listReturns (profile true s none) labels bits := by
  simp only [Execution.listReturns_eq_prod, (passive s).2]

/-- Both substituted profiles terminate on every installation. -/
theorem command_terminates (w : Bool) (s : Installation) (b : Bool) :
    Terminates (replace (profile w s none) 1 (fixed b)) := by
  rw [substitution]
  intro x
  rw [prob_mass, prob_mass]
  have cert : ∀ w s b x, prob w s (some b) x false + prob w s (some b) x true = 1 :=
    by decide +kernel
  simpa [lift] using congrArg lift (cert w s b x)

/-- Price the literal substitution at player 1 by the positive return mass at player 2.
Uniform installation weights cancel between numerator and denominator. -/
noncomputable def value (w conditional command : Bool) (cost : ℝ) : ℝ :=
  let weight (s : Installation) := if conditional then (mass (profile w s none) 1 command).toReal else 1
  let success (s : Installation) :=
    (mass (replace (profile w s none) 1 (fixed command)) 2 true).toReal
  (∑ s, weight s * success s) / (∑ s, weight s) - if command then cost else 0

private def weight (w conditional b : Bool) (s : Installation) : ℚ≥0 :=
  if conditional then prob w s none 1 b else 1

private def success (w conditional b : Bool) : ℚ≥0 :=
  (∑ s, weight w conditional b s * prob w s (some b) 2 true) /
    ∑ s, weight w conditional b s

private theorem price (w conditional b : Bool) (c : ℝ) :
    value w conditional b c = (success w conditional b : ℝ) - if b then c else 0 := by
  simp only [value, substitution, prob_mass, lift, ENNReal.coe_toReal]
  cases conditional <;> simp [success, weight, NNRat.cast_sum] <;> rfl

/-- At price 7/64 the same literal code substitution is strictly preferred in
the two-query world and strictly dispreferred in the other world under both rules. -/
theorem reversal (conditional : Bool) :
    value false conditional true (7/64) < value false conditional false (7/64) ∧
    value true conditional false (7/64) < value true conditional true (7/64) := by
  have cert : ∀ w d b, success w d b =
      if w then (if b then 9/16 else 7/16)
      else if d then (if b then 35/64 else 29/64)
      else if b then 17/32 else 15/32 := by decide +kernel
  cases conditional <;> norm_num [price, cert]

namespace TwoCalls

/-- Largest possible number of calls from a single invocation along a script branch. -/
def calls : Tree → ℕ
  | .stop _ => 0
  | .fair l r => max (calls l) (calls r)
  | .ask _ l r => 1 + max (calls l) (calls r)

/-- Only players 1 and 2 participate. Player 1 mixes its sign with a positive constant.
On its exceptional branch player 2 either takes the disjunction of two fresh replies,
or mixes a positive constant with a single reply. -/
def rows (twice : Bool) (s : Installation) (cmd : Option Bool) : Fin 3 → Tree :=
  let target := match cmd with
    | some b => Tree.stop b
    | none => .fair (.stop true) (.stop s.2.1)
  let branch := if twice then Tree.ask 1 (copy 1) (.stop true) else .fair (.stop true) (copy 1)
  let own := Tree.stop s.2.2
  ![.stop s.1, target, .fair (.fair branch own) own]

/-- Install the at-most-two-call scripts in the same stack interpreter. -/
noncomputable def installed (w : Bool) (s : Installation) (cmd : Option Bool) :
    Recovery.OpenProfile 3 := fun x ↦ machine x (rows w s cmd x)

private theorem ordered (w : Bool) (s : Installation) (cmd : Option Bool) (x : Fin 3) :
    usesOnly (· < x) (rows w s cmd x) := by
  fin_cases x <;> cases cmd <;> cases w <;> simp [rows, copy, usesOnly]

private def answer (w : Bool) (s : Installation) (cmd : Option Bool) (x : Fin 3) (b : Bool) :=
  prediction (rows w s cmd) 3 x (some b)

private theorem mass_eq (w : Bool) (s : Installation) (cmd : Option Bool) (x : Fin 3) (b : Bool) :
    mass (installed w s cmd) x b = lift (answer w s cmd x b) :=
  ranked_law _ (ordered w s cmd) 3 x x.isLt (some b)

private theorem subst_eq (w : Bool) (s : Installation) (b : Bool) :
    replace (installed w s none) 1 (fixed b) = installed w s (some b) := by
  funext x
  fin_cases x <;> simp [installed, replace, rows, fixed, Function.update_of_ne]

/-- Termination, a pathwise two-call cap, a half-call expected budget, and identical passive
list laws at each installation. All substituted profiles terminate as well. -/
theorem passive (s : Installation) :
    (∀ w cmd x, calls (rows w s cmd x) ≤ 2) ∧
    (∀ w cmd, Terminates (installed w s cmd)) ∧
    (∀ w, ExpectedBudget (installed w s none) (1/2)) ∧
    ∀ {m : ℕ} (l : Fin m → Fin 3) (x : Fin m → Bool),
      Execution.listReturns (installed false s none) l x =
        Execution.listReturns (installed true s none) l x := by
  have cert : ∀ w s cmd x, calls (rows w s cmd x) ≤ 2 ∧
      answer w s cmd x false + answer w s cmd x true = 1 ∧
      prediction (rows w s cmd) 3 x none ≤ 1/2 := by decide +kernel
  have eq : ∀ s x b, answer false s none x b = answer true s none x b := by decide +kernel
  refine ⟨fun w cmd x ↦ (cert w s cmd x).1, ?_, ?_, ?_⟩
  · intro w cmd x
    rw [mass_eq, mass_eq]
    simpa [lift] using congrArg lift (cert w s cmd x).2.1
  · intro w x
    have h := ranked_law _ (ordered w s none) 3 x x.isLt none
    change occupation _ _ (enter x []) = _ at h
    rw [occupation_weighted] at h
    simp only [mul_one] at h
    unfold installed
    rw [h]
    change (↑(prediction (rows w s none) 3 x none : ℝ≥0) : ℝ≥0∞) ≤ _
    rw [show ENNReal.ofReal (1/2) = ((1/2 : ℝ≥0) : ℝ≥0∞) by norm_num [ENNReal.ofReal_div_of_pos]]
    apply ENNReal.coe_le_coe.mpr
    have mono : Monotone (fun q : ℚ≥0 ↦ (q : ℝ≥0)) := by
      intro a b hab
      obtain ⟨k, rfl⟩ := exists_add_of_le hab
      simp
    simpa using mono (cert w s none x).2.2
  · intro m l x
    simp only [Execution.listReturns_eq_prod, mass_eq, eq]

/-- Forced and proposal-conditioned values of replacing the target at player 1. -/
noncomputable def commandValue (w conditional command : Bool) (cost : ℝ) : ℝ :=
  let P (s) := installed w s none
  let wt (s) := if conditional then (mass (P s) 1 command).toReal else 1
  (∑ s, wt s * (mass (replace (P s) 1 (fixed command)) 2 true).toReal) /
    (∑ s, wt s) - if command then cost else 0

private def beforeCost (w cond b : Bool) : ℚ≥0 :=
  let wt (s) := if cond then answer w s none 1 b else 1
  (∑ s, wt s * answer w s (some b) 2 true) / ∑ s, wt s

/-- Two fresh replies suffice for opposite strict choices at the same cost under both rules. -/
theorem reversal (conditional : Bool) :
    commandValue false conditional true (3/16) < commandValue false conditional false (3/16) ∧
    commandValue true conditional false (3/16) < commandValue true conditional true (3/16) := by
  have price (w d b : Bool) (c : ℝ) :
      commandValue w d b c = (beforeCost w d b : ℝ) - if b then c else 0 := by
    simp only [commandValue, subst_eq, mass_eq, lift, ENNReal.coe_toReal]
    cases d <;> simp [beforeCost, NNRat.cast_sum] <;> rfl
  have cert : ∀ w d b, beforeCost w d b =
      if b then 5/8 else if w then 3/8 else 1/2 := by decide +kernel
  cases conditional <;> norm_num [price, cert]

end TwoCalls

end PolicyIdentification.AdaptiveWitness
