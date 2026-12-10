module

public import PolicyIdentification.Command

/-!
# Single-player substitutions alongside passive probes

The observer may, in an episode, replace the program of one player `k` from a target set `I`
by a constant `c`, and then run a permitted root list. Substitution is the library's
`Routing.replace`: row `k` of the routing is zeroed and the installed sign at `k` is `c`.
The other hidden signs stay independent and fair.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Active

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Conditional mean answer at root `j` once the program at `k` is the constant `c`. -/
noncomputable def doMean (Q : Routing ι p) (k : ι) (c : Bool) (s : ι → Bool) (j : ι) : ℝ :=
  mean (Q.replace k).channel (Function.update s k c) j

/-- Law of a fixed root list after the substitution. Averaging over all fair sign vectors and
overwriting coordinate `k` leaves the untouched signs fair and independent. -/
noncomputable def doMass (Q : Routing ι p) (k : ι) (c : Bool) {J : Type*} [Fintype J]
    (labels : J → ι) (bits : J → Bool) : ℝ :=
  𝔼 s, conditionalMass (Q.replace k).channel (Function.update s k c) labels bits

/-- Equality of every permitted fixed-list law: passively, and after each single substitution
at a player of `I` by either constant. -/
def SingleAgree (I : Finset ι) (Q R : Routing ι p) (t r : ℕ) : Prop :=
  PolicyIdentification.Agree Q.channel R.channel t r ∧
    ∀ k ∈ I, ∀ (c : Bool) {m : ℕ} (labels : Fin m → ι), Allowed labels t r →
      ∀ bits, doMass Q k c labels bits = doMass R k c labels bits

/-- A substitution shifts every conditional mean in proportion to the first-entry
probability into the substituted player. -/
theorem doMean_eq (Q : Routing ι p) (k : ι) (c : Bool) (s : ι → Bool) (j : ι) :
    doMean Q k c s j = mean Q.channel s j + Q.hit j k * (sign c - mean Q.channel s k) := by
  have h := Q.replace_command k j (sign ∘ s) (sign c)
  rw [← Function.comp_update] at h
  exact h

theorem doMass_eq (Q : Routing ι p) (k : ι) (c : Bool) {J : Type*} [Fintype J]
    (labels : J → ι) (bits : J → Bool) :
    doMass Q k c labels bits = 𝔼 s, ∏ j, bitMass (doMean Q k c s (labels j)) (bits j) := rfl

/-- One substituted run at root `j` reads the first-entry probability into the target. -/
theorem doMass_single (Q : Routing ι p) (k j : ι) :
    doMass Q k true ![j] ![true] = (1 + Q.hit j k) / 2 := by
  rw [doMass_eq]
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    Matrix.cons_val_zero, doMean_eq, bitMass, sign, one_mul, ← expect_div, expect_add_distrib,
    Fintype.expect_const, ← mul_expect, expect_sub_distrib, mean_centered]
  ring

/-- Single substituted runs identify every first-entry probability into a target. -/
theorem SingleAgree.hit_eq {I : Finset ι} {Q R : Routing ι p} {t r : ℕ} (h : SingleAgree I Q R t r)
    (ht : 1 ≤ t) (hr : 1 ≤ r) {k : ι} (hk : k ∈ I) (j : ι) : Q.hit j k = R.hit j k := by
  have allowed : Allowed ![j] t r :=
    ⟨ht, fun x ↦ (card_filter_le _ _).trans (by simpa using hr)⟩
  have eq := h.2 k hk true ![j] allowed ![true]
  rw [doMass_single, doMass_single] at eq
  linarith

/-- If every player can be substituted, one run per episode identifies the routing. -/
theorem weight_eq_of_all {Q R : Routing ι p} {t r : ℕ} (h : SingleAgree univ Q R t r)
    (ht : 1 ≤ t) (hr : 1 ≤ r) : Q.weight = R.weight :=
  Q.weight_eq_of_hit_eq (by ext j k; exact h.hit_eq ht hr (mem_univ k) j)

/-- More budget and fewer targets only weaken agreement. -/
theorem SingleAgree.mono {I I' : Finset ι} {Q R : Routing ι p} {t r t' r' : ℕ}
    (h : SingleAgree I Q R t r) (hI : I' ⊆ I) (ht : t' ≤ t) (hr : r' ≤ r) : SingleAgree I' Q R t' r' := by
  refine ⟨fun labels cap bits ↦ h.1 labels ⟨cap.1.trans ht, fun i ↦ (cap.2 i).trans hr⟩ bits,
    fun k hk c m labels cap bits ↦
      h.2 k (hI hk) c labels ⟨cap.1.trans ht, fun i ↦ (cap.2 i).trans hr⟩ bits⟩

end PolicyIdentification.Active
