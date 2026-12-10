module

public import PolicyIdentification.Compile
public import PolicyIdentification.Replacement
public import ProgramEquilibrium.EntryDomination

/-! # First entry into a player during actual copy execution -/

@[expose] public section
namespace PolicyIdentification.Execution

open ProgramEquilibrium Finset
open scoped ENNReal BigOperators

variable {n : ℕ} {p : ℝ} (Q : PolicyIdentification.Routing (Fin n) p)

private def copyFrame (i : Fin n) : Frame n := (i, fun a ↦ if a then 1 else 2)

private theorem entry_done (P : Profile (OpenCalls n)) (i : Fin n) (t : ℕ) (b : Bool) :
    entryBy P i t (.done b) = 0 := by cases t <;> rfl

/-- After its child returns, a non-target copy caller can only finish. Appending this
frame therefore preserves the entire finite-horizon first-entry law in the child. -/
private theorem entry_graft (S : Policies (OpenCalls n)) {x i : Fin n} (hx : x ≠ i) (t : ℕ)
    (c : Config n) : entryBy (install S) i t (graft [copyFrame x] c) =
      entryBy (install S) i t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    cases c with
    | done b =>
      cases b <;> simp [graft, resumeCallers, withCallers, copyFrame, entryBy, entryStep, hx,
        step, install, PMF.pure_map, dispatch, entry_done]
    | running y k st =>
      let P := install S
      change (if y = i then 1 else avg (step P (graft [copyFrame x] (.running y k st)))
        (entryBy P i t)) = if y = i then 1 else avg (step P (.running y k st)) (entryBy P i t)
      rw [step_graft, avg_map]
      simp only [P, ih]

/-- First entry at a non-target copy root occurs inside its only child. The row
distribution can include self-calls. -/
theorem copy_entry_row (rows : Fin n → PMF (Option (Fin n))) (s : Fin n → Bool)
    {x i : Fin n} (hx : x ≠ i) :
    let P := install (fun k ↦ (rows k).map (plan s k))
    rootEntry P x i = ∑ j, rows x (some j) * rootEntry P j i := by
  let S : Policies (OpenCalls n) := fun k ↦ (rows k).map (plan s k)
  let P := install S
  have child (j) : entryProb P i (enter j [copyFrame x]) = rootEntry P j i := by
    unfold entryProb rootEntry
    exact iSup_congr fun t ↦ entry_graft S hx t (enter j [])
  have done (b) : entryProb P i (.done b) = 0 := entry_prob_step ..
  change entryProb P i _ = _
  rw [entry_prob_step]
  simp only [enter, entryStep, ite_eq_right hx, step, P, install, ite_true, S, avg_map]
  simp only [avg, tsum_fintype, Fintype.sum_option, plan, dispatch, id_eq]
  change rows x none * entryProb P i (.done (s x)) +
    ∑ j, rows x (some j) * entryProb P i (enter j [copyFrame x]) = _
  simp only [done, mul_zero, zero_add, child]
  rfl

/-- Off the target, first entry in the actual interpreter occurs inside the only child. -/
theorem root_entry_step (s : Fin n → Bool) {x i : Fin n} (hx : x ≠ i) :
    rootEntry (profile Q s) x i =
      ∑ j, ENNReal.ofReal (Q.weight x j) * rootEntry (profile Q s) j i :=
  copy_entry_row (choice Q) s hx

/-- The real call matrix of the compiled network in the interpreter's first-hit library. -/
def routing (hp : 0 < p) : ProgramEquilibrium.Routing (Fin n) p where
  weight := Q.weight
  nonneg := Q.nonneg
  row_le := Q.budget
  positive := hp
  lt_one := Q.subcritical

/-- The actual machine's first-entry event has the unique first-hit probability of Q. -/
theorem root_entry_firstHit (hp : 0 < p) (s : Fin n → Bool) (x i : Fin n) :
    (rootEntry (profile Q s) x i).toReal = (routing Q hp).firstHit x i := by
  refine congrFun ((routing Q hp).first_hit_unique i
    (fun j ↦ (rootEntry (profile Q s) j i).toReal) ?_) x
  funext j
  by_cases hj : j = i
  · subst j
    simp only [ProgramEquilibrium.Routing.hitStep, ite_true]
    rw [rootEntry, entry_prob_step]
    simp [enter, entryStep]
  · rw [ProgramEquilibrium.Routing.hitStep, ite_eq_right hj, root_entry_step Q s hj]
    have hf (k) : rootEntry (profile Q s) k i ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (entry_prob_le_one ..)
    simp [routing, ENNReal.toReal_sum, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _),
      ENNReal.toReal_mul, Q.nonneg]

/-- The row-replacement matrix H solves the same unique first-hit equations. -/
theorem hit_eq_firstHit (hp : 0 < p) (x i : Fin n) : Q.hit x i = (routing Q hp).firstHit x i := by
  refine congrFun ((routing Q hp).first_hit_unique i (fun j ↦ Q.hit j i) ?_) x
  funext j
  have h := (Q.replace i).channel_entry j i
  by_cases hj : j = i
  · subst j
    simpa [ProgramEquilibrium.Routing.hitStep, PolicyIdentification.Routing.hit,
      PolicyIdentification.Routing.replace, PolicyIdentification.Routing.stop] using h.symm
  · simpa [ProgramEquilibrium.Routing.hitStep, routing, PolicyIdentification.Routing.hit,
      PolicyIdentification.Routing.replace, hj] using h.symm

/-- The intervention matrix H equals the first-entry probability in the unmodified
stack execution for every installation. -/
theorem hit_eq_root_entry (hp : 0 < p) (s : Fin n → Bool) (x i : Fin n) :
    Q.hit x i = (rootEntry (profile Q s) x i).toReal :=
  (hit_eq_firstHit Q hp x i).trans (root_entry_firstHit Q hp s x i).symm

/-- Reaching another player requires paying for the first call out of the root. -/
theorem hit_le_budget (hp : 0 < p) {x i : Fin n} (hx : x ≠ i) : Q.hit x i ≤ p := by
  let A := routing Q hp
  rw [hit_eq_firstHit Q hp, ProgramEquilibrium.Routing.first_hit_of_ne _ hx]
  calc
    _ ≤ ∑ j, Q.weight x j * 1 := sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (A.first_hit_mem j i).2 (Q.nonneg x j)
    _ ≤ p := by simpa using Q.budget x

end PolicyIdentification.Execution
