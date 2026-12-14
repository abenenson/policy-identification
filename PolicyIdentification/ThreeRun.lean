module

public import PolicyIdentification.HeteroBudget
public import PolicyIdentification.ChannelMidpoint

/-!
# Three distinct roots on three labels

Distinct fits of the two-run data have a common zero loading and agree on that
channel row. At their midpoint two scalar equations characterize agreement
on the full repeat-free experiment.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Hetero

open Matrix Finset
open scoped BigOperators

variable {p : ℝ}

/-- Equal singleton means force a rank-one displacement along the two-run direction. -/
theorem channel_difference (Q R : Routing (Fin 3) p) (m : Fin 3 → ℝ)
    (inj : Function.Injective m) (hv : Q.channel *ᵥ m = R.channel *ᵥ m) :
    ∃ d, Q.channel - R.channel = vecMulVec d (twoRunDirection m) := by
  have row (i) : ∃ d : ℝ, ∀ h, Q.channel i h - R.channel i h = d * twoRunDirection m h := by
    apply row_direction m inj (fun h ↦ Q.channel i h - R.channel i h)
    · rw [sum_sub_distrib, Q.row_sum_channel, R.row_sum_channel, sub_self]
    · simp only [sub_mul, sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun hv i)
  choose d hd using row
  exact ⟨d, Matrix.ext fun i h ↦ hd i h⟩

-- With no common zero the off-diagonal equations force one vector to vanish.
private theorem common_zero_of_cross (d y : Fin 3 → ℝ) (dn : d ≠ 0) (yn : y ≠ 0)
    (eq : ∀ i j, i ≠ j → d i * y j + d j * y i = 0) :
    ∃ i, d i = 0 ∧ y i = 0 := by
  by_contra! bad
  have nd (i) : d i ≠ 0 := by
    intro di
    apply dn
    funext j
    by_cases ne : i = j
    · exact ne ▸ di
    have h := eq i j ne
    rw [di, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right (bad i di)
  have zero : 2 * d 1 * d 2 * y 0 = 0 := by
    linear_combination d 2 * eq 0 1 (by decide) + d 1 * eq 0 2 (by decide) -
      d 0 * eq 1 2 (by decide)
  have h0 := (mul_eq_zero.mp zero).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne_zero (nd 1)) (nd 2))
  apply yn
  funext i
  by_cases ne : 0 = i
  · exact ne ▸ h0
  have h := eq 0 i ne
  rw [h0, mul_zero, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (nd 0)

/-- Distinct fits of all singleton and distinct-pair laws share a row at
which their loading vanishes. -/
theorem exists_common_zero (Q R : Routing (Fin 3) p) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m)
    (diff : Q.weight ≠ R.weight) (data : LawAgree Q R m lo hi 2 1) :
    ∃ i, (Q.channel *ᵥ loadingAxis m) i = 0 ∧
      (R.channel *ᵥ loadingAxis m) i = 0 ∧ Q.channel i = R.channel i := by
  obtain ⟨hv, hg⟩ := moments_of_two_one Q R m lo hi data
  obtain ⟨d, shift⟩ := channel_difference Q R m inj hv
  let u := Q.channel *ᵥ loadingAxis m
  let v := R.channel *ᵥ loadingAxis m
  have hd (i h) : Q.channel i h - R.channel i h = d i * twoRunDirection m h :=
    congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A i h) shift
  have dn : d ≠ 0 := by
    intro eq
    rw [eq, zero_vecMulVec] at shift
    exact diff (Q.weight_eq_of_channel_eq (sub_eq_zero.mp shift))
  have cross (i j) (ne : i ≠ j) : d i * v j + d j * u i = 0 :=
    (covariance_sub _ _ m d hd i j).symm.trans (sub_eq_zero.mpr (hg i j ne))
  have nz := (direction_scale_pos m lo hi inj).ne'
  have yn : u + v ≠ 0 := by
    intro eq
    apply Q.channel_reflection_ne R (twoRunDirection m) (loadingAxis m) nz
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_vecMulVec,
      ← Matrix.smul_vecMulVec]
    suffices h : (2 / (twoRunDirection m ⬝ᵥ loadingAxis m)) • u = d by
      change Q.channel - vecMulVec _ _ = R.channel
      rw [show Q.channel *ᵥ loadingAxis m = u from rfl, h, ← shift, sub_sub_cancel]
    funext i
    change 2 / _ * u i = d i
    rw [div_mul_eq_mul_div, dotProduct, div_eq_iff nz]
    have h : u i + v i = 0 := congrFun eq i
    have h' : u i - v i = d i * _ := loading_sub _ _ m d hd i
    linarith
  obtain ⟨i, di, yi⟩ := common_zero_of_cross d (u + v) dn yn (by
    intro i j ne
    simp only [Pi.add_apply]
    linear_combination cross i j ne + cross j i ne.symm)
  change u i + v i = 0 at yi
  have h : u i - v i = d i * _ := loading_sub _ _ m d hd i
  rw [di, zero_mul] at h
  change ∃ i, u i = 0 ∧ v i = 0 ∧ _
  refine ⟨i, by linarith, by linarith, funext fun j ↦ sub_eq_zero.mp ?_⟩
  rw [hd, di, zero_mul]

open PolicyIdentification (sign)

private theorem triple_mass (Q : Routing (Fin 3) p) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (l : Fin 3 → Fin 3) (x : Fin 3 → Bool) :
    let B := Q.channel
    let a := fun j ↦ bitMass ((B *ᵥ m) (l j)) (x j)
    let b := fun j ↦ sign (x j) / 2
    HiddenLaw.episode Q (law m lo hi).mass l x =
      a 0 * a 1 * a 2 +
      b 0 * b 1 * a 2 * covMatrix B m (l 0) (l 1) +
      b 0 * a 1 * b 2 * covMatrix B m (l 0) (l 2) +
      a 0 * b 1 * b 2 * covMatrix B m (l 1) (l 2) +
      b 0 * b 1 * b 2 * slice B m (l 0) (l 1) (l 2) := by
  intro B a b
  let w := law m lo hi
  let f (j : Fin 3) (s : Fin 3 → Bool) := mean B s (l j) - (B *ᵥ m) (l j)
  have zero (j) : HiddenLaw.average w (f j) = 0 := by
    have h := average_mean B m lo hi (l j)
    simp only [HiddenLaw.average, f, w, mul_sub, sum_sub_distrib,
      ← sum_mul, (law m lo hi).total, one_mul] at h ⊢
    exact sub_eq_zero.mpr h
  have rhs : (∑ s, w.mass s) * (a 0 * a 1 * a 2) +
      b 0 * a 1 * a 2 * HiddenLaw.average w (f 0) +
      a 0 * b 1 * a 2 * HiddenLaw.average w (f 1) +
      a 0 * a 1 * b 2 * HiddenLaw.average w (f 2) = a 0 * a 1 * a 2 := by
    rw [w.total, zero, zero, zero]
    ring
  rw [← rhs, ← moments2 B m lo hi, ← moments2 B m lo hi, ← moments2 B m lo hi,
    ← moments3 B m lo hi]
  simp only [HiddenLaw.episode, Execution.listReturns_eq_prod, ENNReal.toReal_mul,
    Execution.root_mass, Fin.prod_univ_three, HiddenLaw.average, sum_mul, mul_sum,
    ← sum_add_distrib, w]
  apply sum_congr rfl
  intro s _
  dsimp only [a, b, f, bitMass, B]
  ring

private theorem tuple_injective {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Function.Injective ![i,j,k] := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [ij, ik, jk, ij.symm, ik.symm, jk.symm]

private theorem slice_perm (B : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (l : Fin 3 → Fin 3)
    (inj : Function.Injective l) :
    slice B m (l 0) (l 1) (l 2) = HiddenLaw.average (law m lo hi)
      (fun s ↦ ∏ i, (mean B s i - (B *ᵥ m) i)) := by
  rw [← moments3 B m lo hi]
  congr 1
  funext s
  let e := Equiv.ofBijective l (Finite.injective_iff_bijective.mp inj)
  rw [← Equiv.prod_comp e, Fin.prod_univ_three]
  rfl

private theorem triple_data_iff (Q R : Routing (Fin 3) p) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (hv : Q.channel *ᵥ m = R.channel *ᵥ m)
    (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    LawAgree Q R m lo hi 3 1 ↔
      (∀ a b, a ≠ b → covMatrix Q.channel m a b = covMatrix R.channel m a b) ∧
      slice Q.channel m i j k = slice R.channel m i j k := by
  have inj := tuple_injective ij ik jk
  constructor
  · intro data
    have pair : LawAgree Q R m lo hi 2 1 := fun l ok ↦ data l ⟨by have := ok.1; omega, ok.2⟩
    refine ⟨(moments_of_two_one Q R m lo hi pair).2, ?_⟩
    have ok : Allowed ![i,j,k] 3 1 := by
      refine ⟨le_rfl, fun x ↦ card_le_one_iff.mpr ?_⟩
      intro a b ha hb
      exact inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have eq := observed Q (law m lo hi) (Q.channel *ᵥ m) ![i,j,k]
    have other := observed R (law m lo hi) (R.channel *ᵥ m) ![i,j,k]
    simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      prod_empty, mul_one, ← mul_assoc, moments3] at eq other
    rw [eq, other, hv]
    simp only [data _ ok]
  · rintro ⟨hg, ht⟩ n l ok x
    by_cases low : n ≤ 2
    · exact two_one_of_moments m lo hi Q R hv hg l ⟨low, ok.2⟩ x
    have hn := ok.1
    obtain rfl : n = 3 := by omega
    have hl : Function.Injective l := by
      intro a b eq
      exact card_le_one_iff.mp (ok.2 (l b)) (mem_filter.mpr ⟨mem_univ _, eq⟩)
        (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    have same (B : Matrix (Fin 3) (Fin 3) ℝ) : slice B m (l 0) (l 1) (l 2) = slice B m i j k :=
      (slice_perm B m lo hi l hl).trans (slice_perm B m lo hi _ inj).symm
    rw [triple_mass, triple_mass]
    dsimp only
    rw [hv, hg _ _ (hl.ne (by decide)), hg _ _ (hl.ne (by decide)), hg _ _ (hl.ne (by decide)),
      same, same, ht]

/-- Any three distinct labels exhaust the sum on `Fin 3`. -/
theorem sum_three {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (f : Fin 3 → ℝ) : ∑ a, f a = f i + f j + f k := by
  let e := Equiv.ofBijective ![i,j,k]
    (Finite.injective_iff_bijective.mp (tuple_injective ij ik jk))
  rw [← Equiv.sum_comp e, Fin.sum_univ_three]
  rfl

/-- Agreement on the whole repeat-free experiment is equivalent to the two
linear midpoint equations for the other rows when row `i` has zero loading
and remains fixed. -/
theorem lawAgree_three_one_iff (Q R M : Routing (Fin 3) p) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (e : Fin 3 → ℝ)
    (plus : Q.channel = M.channel + vecMulVec e (twoRunDirection m))
    (minus : R.channel = M.channel - vecMulVec e (twoRunDirection m))
    (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ei : e i = 0) (zero : (M.channel *ᵥ loadingAxis m) i = 0) :
    let u := M.channel *ᵥ loadingAxis m
    let v := M.channel *ᵥ (fun h ↦ m h * loadingAxis m h * M.channel i h)
    LawAgree Q R m lo hi 3 1 ↔
      e j * u k + e k * u j = 0 ∧ e j * v k + e k * v j = 0 := by
  intro u v
  have hv : Q.channel *ᵥ m = R.channel *ᵥ m := by
    simp [plus, minus, Matrix.add_mulVec, Matrix.sub_mulVec, vecMulVec_mulVec, dotProduct,
      sum_twoRunDirection_mul]
  have pair (a b) : covMatrix Q.channel m a b - covMatrix R.channel m a b =
      2 * (e a * u b + e b * u a) := by
    rw [covMatrix, covMatrix, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, u,
      Matrix.mulVec, dotProduct, ← sum_sub_distrib, plus, minus, Finset.mul_sum,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro h _
    simp only [Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, loadingAxis]
    ring
  have triple : slice Q.channel m i j k - slice R.channel m i j k =
      -4 * (e j * v k + e k * v j) := by
    rw [slice, slice, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, v,
      Matrix.mulVec, dotProduct, ← sum_sub_distrib, plus, minus, Finset.mul_sum,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro h _
    simp only [Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, loadingAxis, ei]
    ring
  rw [triple_data_iff Q R m lo hi hv i j k ij ik jk]
  constructor
  · rintro ⟨hg, ht⟩
    exact ⟨by linarith [pair j k, hg j k jk], by linarith⟩
  · rintro ⟨h, h'⟩
    refine ⟨?_, by linarith⟩
    intro a b ne
    rw [← sub_eq_zero, pair]
    have ui : u i = 0 := zero
    have cover : ∀ i j k a : Fin 3, i ≠ j → i ≠ k → j ≠ k → a = i ∨ a = j ∨ a = k := by
      decide
    rcases cover i j k a ij ik jk with ha | ha | ha <;>
      rcases cover i j k b ij ik jk with hb | hb | hb <;>
      subst a <;> subst b <;> first | contradiction | simp [ei, ui, h, add_comm (e k * u j)]

end PolicyIdentification.Hetero
