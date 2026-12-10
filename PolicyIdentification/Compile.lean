module

public import PolicyIdentification.Probe
public import ProgramEquilibrium.HonestReturn

/-! # Compiling a hidden installation to fresh one-call copy programs -/

@[expose] public section
open PolicyIdentification (sign)
namespace PolicyIdentification.Execution

open ProgramEquilibrium Finset Matrix
open scoped ENNReal BigOperators

variable {n : ℕ} {p : ℝ} (Q : PolicyIdentification.Routing (Fin n) p)

/-- Draw a child from a substochastic row or stop with the remaining probability. -/
noncomputable def rowChoice (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j ≤ 1) :
    PMF (Option (Fin n)) :=
  PMF.ofFintype (fun o ↦ ENNReal.ofReal (o.elim (1 - ∑ j, w j) w)) (by
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw j),
      ← ENNReal.ofReal_add (sub_nonneg.mpr hs) (sum_nonneg fun j _ ↦ hw j)]
    simp)

/-- A neighbour has its edge mass and stopping has the remaining mass. -/
@[simp] theorem rowChoice_apply (w : Fin n → ℝ) (hw hs) (o : Option (Fin n)) :
    rowChoice w hw hs o = ENNReal.ofReal (o.elim (1 - ∑ j, w j) w) := rfl

/-- The row's only random choice is to stop or call a single neighbour. -/
noncomputable def choice (i : Fin n) : PMF (Option (Fin n)) :=
  rowChoice (Q.weight i) (Q.nonneg i) ((Q.budget i).trans Q.subcritical.le)

/-- A stop returns the installed bit. A caller copies its child verbatim. -/
def plan (s : Fin n → Bool) (i : Fin n) : Option (Fin n) → Plan (OpenCalls n) i
  | none => .stop (s i)
  | some j => .ask (j := j) (allowed := trivial) (reply := id)

/-- Each invocation resamples the row choice while retaining the episode's signs. -/
noncomputable def policies (s : Fin n → Bool) : Policies (OpenCalls n) :=
  fun i ↦ (choice Q i).map (plan s i)

/-- A profile of actual stack-machine programs compiled by the interpreter's installer. -/
noncomputable def profile (s : Fin n → Bool) : Profile (OpenCalls n) := install (policies Q s)

/-- Expand the expectation over stopping and the possible children of a row. -/
theorem choice_avg (i : Fin n) (f : Option (Fin n) → ℝ≥0∞) :
    avg (choice Q i) f = ENNReal.ofReal (Q.stop i) * f none +
      ∑ j, ENNReal.ofReal (Q.weight i j) * f (some j) := by
  simp [avg, tsum_fintype, Fintype.sum_option, choice, PolicyIdentification.Routing.stop]

/-- First-step decomposition with the actual return mass at the suspended caller's stack. -/
theorem root_step (s : Fin n → Bool) (i : Fin n) (b : Bool) :
    mass (profile Q s) i b = ENNReal.ofReal (Q.stop i) * (if b = s i then 1 else 0) +
      ∑ j, ENNReal.ofReal (Q.weight i j) *
        subcallMass (profile Q s) j [(i, fun a ↦ if a then 1 else 2)] b := by
  rw [mass_honest (policies Q s) (profile Q s) (x := i) rfl b]
  simp only [policies, avg_map, choice_avg, plan, Plan.action, id_eq, subcall_mass_eq_mass]
  cases b <;> simp

/-- The real first-step equation at an honest copy row, including a possible call
to itself. The other installed programs may be arbitrary. -/
theorem copy_mass_balance (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i, ∑ j, w i j ≤ 1) (s : Fin n → Bool) (P : Profile (OpenCalls n))
    (i : Fin n) (hx : P i = install (fun k ↦ (rowChoice (w k) (hw k) (hs k)).map (plan s k)) i)
    (b : Bool) :
    let m := fun j ↦ (mass P j b).toReal
    m i = (1 - ∑ j, w i j) * (if b = s i then 1 else 0) + ∑ j, w i j * m j := by
  have raw := mass_honest _ P (x := i) hx b
  rw [avg_map, avg, tsum_fintype, Fintype.sum_option] at raw
  have copy (j : Fin n) : Plan.action (mass P) b (plan s i (some j)) =
      mass P j b := by cases b <;> simp [plan, Plan.action]
  simp only [copy, rowChoice_apply, Option.elim_some, Option.elim_none] at raw
  have fin (j : Fin n) : ENNReal.ofReal (w i j) * mass P j b ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mass_ne_top P j b)
  have stopFin : ENNReal.ofReal (1 - ∑ j, w i j) * (if b = s i then 1 else 0) ≠ ⊤ := by
    split <;> simp
  dsimp only
  rw [raw]
  change (ENNReal.ofReal (1 - ∑ j, w i j) * (if b = s i then 1 else 0) + _).toReal = _
  rw [ENNReal.toReal_add stopFin (ENNReal.sum_ne_top.mpr fun j _ ↦ fin j),
    ENNReal.toReal_sum (fun j _ ↦ fin j)]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (hs i)),
    hw, apply_ite ENNReal.toReal]

/-- The installed machine's return masses solve the real first-step reward equation. -/
theorem root_channel (s : Fin n → Bool) (b : Bool) :
    (fun i ↦ (mass (profile Q s) i b).toReal) =
      Q.channel *ᵥ (fun i ↦ if b = s i then 1 else 0) := by
  let m i := (mass (profile Q s) i b).toReal
  let v (i : Fin n) : ℝ := if b = s i then 1 else 0
  have h (i) : m i = Q.stop i * v i + ∑ j, Q.weight i j * m j := by
    exact copy_mass_balance Q.weight Q.nonneg (fun k ↦ (Q.budget k).trans Q.subcritical.le)
      s (profile Q s) i rfl b
  have eqn : (1 - Q.weight) *ᵥ m = Matrix.diagonal Q.stop *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    rw [Pi.sub_apply, Matrix.mulVec_diagonal]
    change m i - (∑ j, Q.weight i j * m j) = Q.stop i * v i
    linarith [h i]
  change m = ((1-Q.weight)⁻¹ * Matrix.diagonal Q.stop) *ᵥ v
  rw [← Matrix.mulVec_mulVec, ← eqn, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ Q.resolvent_det, Matrix.one_mulVec]

/-- A linear mixture of installed bits is Bernoulli with signed mean B S. -/
theorem root_mass (s : Fin n → Bool) (i : Fin n) (b : Bool) :
    (mass (profile Q s) i b).toReal = bitMass (mean Q.channel s i) b := by
  rw [congrFun (root_channel Q s b) i]
  have ind (c : Bool) : (if b = c then (1 : ℝ) else 0) = (1 + sign b * sign c)/2 := by
    cases b <;> cases c <;> norm_num [sign]
  simp only [Matrix.mulVec, dotProduct, ind, bitMass, mean, ← mul_div_assoc,
    ← Finset.sum_div, mul_add, mul_one, sum_add_distrib, Q.row_sum_channel]
  simp only [mul_left_comm (Q.channel i _) (sign b), ← mul_sum]

/-- The same installed probe law holds on every suspended caller stack. -/
theorem subcall_mass (s : Fin n → Bool) (i : Fin n) (outer : List (Frame n)) (b : Bool) :
    (subcallMass (profile Q s) i outer b).toReal = bitMass (mean Q.channel s i) b := by
  rw [subcall_mass_eq_mass, root_mass]

/-- The compiled profile returns one of the two actions almost surely from every root. -/
theorem terminates (s : Fin n → Bool) : Terminates (profile Q s) := by
  intro i
  rw [← ENNReal.toReal_eq_one_iff, ENNReal.toReal_add (mass_ne_top _ _ _) (mass_ne_top _ _ _),
    root_mass, root_mass]
  simp only [bitMass, sign]
  ring

/-- Mark just one stopping label with true. Since every call copies its child's reply,
the machine returns true precisely for that endpoint, with mass given by its column. -/
theorem marked_endpoint (i h : Fin n) :
    (mass (profile Q (fun k ↦ decide (k = h))) i true).toReal = Q.channel i h := by
  rw [congrFun (root_channel Q _ true) i]
  simp [Matrix.mulVec, dotProduct, eq_comm, mul_ite]

end PolicyIdentification.Execution
