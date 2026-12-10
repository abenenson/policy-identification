module

public import PolicyIdentification.HiddenLaw

/-! # Command values with an unknown installation law -/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.HiddenLaw

open Finset Matrix
open scoped BigOperators

variable {n : ℕ} {p : ℝ}
local notation "Net" => Routing (Fin n) p

/-- Probability of the original program proposing a command at a given installation. -/
noncomputable def baseline (Q : Net) (i : Fin n) (b : Bool) (s : Fin n → Bool) :=
  (ProgramEquilibrium.mass (Execution.profile Q s) i b).toReal

/-- Average an installation-dependent payoff under the supplied law. -/
noncomputable def average (v : Law n) (f : (Fin n → Bool) → ℝ) :=
  ∑ s, v.mass s * f s

/-- Force a constant, measuring the replaced stack's success under this installation law. -/
noncomputable def causal (Q : Net) (v : Law n) (i j : Fin n) (b : Bool) (c : ℝ) :=
  average v (fun s ↦ Execution.success Q s i j b) - if b then c else 0

/-- Condition on the baseline proposal, then replace the program in the same installation.
A sampled conditional interpretation requires the conditioning command to have positive mass. -/
noncomputable def evidential (Q : Net) (v : Law n) (i j : Fin n) (b : Bool) (c : ℝ) :=
  average v (fun s ↦ baseline Q i b s * Execution.success Q s i j b) /
    average v (baseline Q i b) - if b then c else 0

private theorem linear_success (Q : Net) (s : Fin n → Bool) (i j : Fin n) (b : Bool) :
    Execution.success Q s i j b = baseline Q j true s +
      Q.hit j i * ((if b then 1 else 0) - baseline Q i true s) := by
  simp only [Execution.success_eq, Routing.postSuccess, Routing.replace_command, baseline,
    Execution.root_mass, bitMass]
  change (1+sign true*(mean Q.channel s j+Q.hit j i*(sign b-mean Q.channel s i)))/2 = _
  cases b <;> simp [sign] <;> ring

private theorem single (Q : Net) (v : Law n) (i : Fin n) (b : Bool) :
    average v (baseline Q i b) = episode Q v.mass ![i] ![b] := by
  simp [average, episode,Execution.listReturns_eq_prod,baseline]

private theorem double (Q : Net) (v : Law n) (i j : Fin n) (b d : Bool) :
    average v (fun s ↦ baseline Q i b s * baseline Q j d s) =
      episode Q v.mass ![i,j] ![b,d] := by
  simp [average, episode,Execution.listReturns_eq_prod,Fin.prod_univ_succ,baseline]

/-- Both command values in terms of one entry probability and observable proposal moments. -/
theorem value_form (Q : Net) (v : Law n) (i j : Fin n) (b : Bool) (c : ℝ) :
    let f := baseline Q
    let z : ℝ := if b then 1 else 0
    causal Q v i j b c = average v (f j true) + Q.hit j i*(z-average v (f i true)) -
      (if b then c else 0) ∧
      evidential Q v i j b c =
      (average v (fun s ↦ f i b s*f j true s) + Q.hit j i *
        (z*average v (f i b) - average v (fun s ↦ f i b s*f i true s))) /
        average v (f i b) - (if b then c else 0) := by
  intro f z
  have avg (g : (Fin n → Bool) → ℝ) :
      average v (fun s ↦ g s*Execution.success Q s i j b) =
      average v (fun s ↦ g s*f j true s)+Q.hit j i*(z*average v g -
        average v (fun s ↦ g s*f i true s)) := by
    simp only [average,mul_sub,mul_sum,← sum_sub_distrib,← sum_add_distrib,linear_success]
    apply sum_congr rfl
    intro s _
    dsimp only [f,z]
    ring
  constructor
  · have eq := avg (fun _ ↦ 1)
    simpa [causal,average,v.total] using congrArg (fun x : ℝ ↦ x-(if b then c else 0)) eq
  · unfold evidential
    rw [avg]

/-- For a known routing, single and pair probabilities determine the command values. -/
theorem values_of_pairs (Q : Net) (w v : Law n)
    (s : ∀ i b, episode Q w.mass ![i] ![b] = episode Q v.mass ![i] ![b])
    (d : ∀ i j b a, episode Q w.mass ![i,j] ![b,a] = episode Q v.mass ![i,j] ![b,a])
    (i j : Fin n) (b : Bool) (price : ℝ) :
    causal Q w i j b price = causal Q v i j b price ∧
    evidential Q w i j b price = evidential Q v i j b price := by
  obtain ⟨cw, ew⟩ := value_form Q w i j b price
  obtain ⟨cv, ev⟩ := value_form Q v i j b price
  simp only [single, double] at cw ew cv ev
  simp only [cw, ew, cv, ev, s, d, and_self]

/-- At any installation laws, the fixed-pair command values are determined by that
entry probability and the laws of pairs including repetitions. -/
theorem values_of_local_entry (Q R : Net) (w v : Law n) (i j : Fin n) (entry : Q.hit j i = R.hit j i)
    (data : ∀ {k : ℕ} (l : Fin k → Fin n), Allowed l 2 2 → (∀ u, l u=i ∨ l u=j) → ∀ x,
      episode Q w.mass l x = episode R v.mass l x) (b : Bool) (c : ℝ) :
    causal Q w i j b c = causal R v i j b c ∧
    evidential Q w i j b c = evidential R v i j b c := by
  have ok {k : ℕ} (hk : k ≤ 2) (l : Fin k → Fin n) : Allowed l 2 2 :=
    ⟨hk,fun i ↦ (show #{j | l j=i} ≤ k by simpa using card_filter_le univ (fun j ↦ l j=i)).trans hk⟩
  obtain ⟨qc,qe⟩ := value_form Q w i j b c
  obtain ⟨rc,re⟩ := value_form R v i j b c
  simp only [single,double] at qc qe rc re
  rw [qc,qe,rc,re,entry]
  have ei := data _ (ok (by decide) ![i]) (fun u ↦ by fin_cases u; simp)
  have ej := data _ (ok (by decide) ![j]) (fun u ↦ by fin_cases u; simp)
  have eij := data _ (ok (by decide) ![i,j]) (fun u ↦ by fin_cases u <;> simp)
  have eii := data _ (ok (by decide) ![i,i]) (fun u ↦ by fin_cases u <;> simp)
  simp only [ei,ej,eij,eii,and_self]

/-- At any installation laws, the fixed-pair command values are determined by that
entry probability and the laws of pairs including repetitions. -/
theorem values_of_entry (Q R : Net) (w v : Law n) (i j : Fin n) (entry : Q.hit j i = R.hit j i)
    (data : ∀ {k : ℕ} (l : Fin k → Fin n), Allowed l 2 2 → ∀ x,
      episode Q w.mass l x = episode R v.mass l x) (b : Bool) (c : ℝ) :
    causal Q w i j b c = causal R v i j b c ∧
    evidential Q w i j b c = evidential R v i j b c :=
  values_of_local_entry Q R w v i j entry (fun l cap _ ↦ data l cap) b c

/-- All forced and proposal-conditioned values are identified under singleton excitation,
although the hidden installation law itself may be unidentified. -/
theorem command_values (Q R : Net) (w v : Law n) (excited : ∀ h, 0 < v.mass (defect h))
    (data : ∀ {k : ℕ} (l : Fin k → Fin n), Allowed l 4 3 → ∀ x,
      episode Q w.mass l x = episode R v.mass l x) (i j : Fin n) (b : Bool) (c : ℝ) :
    causal Q w i j b c = causal R v i j b c ∧
    evidential Q w i j b c = evidential R v i j b c := by
  have eq := Routing.ext (singleton_recovery Q R w v excited data)
  apply values_of_entry Q R w v i j (congrArg (fun T : Net ↦ T.hit j i) eq) _ b c
  intro k l cap
  exact data l ⟨cap.1.trans (by decide),fun x ↦ (cap.2 x).trans (by decide)⟩

end PolicyIdentification.HiddenLaw
