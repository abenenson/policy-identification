module

public import PolicyIdentification.Hetero
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Two distinct roots on three labels

For three different sign means, `pstar` is the critical call budget for identification
from pairs of distinct roots. We order the labels by increasing mean.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Hetero

open Matrix Finset
open scoped BigOperators

variable {p : ℝ}

/-- Two-run threshold for injective means in `(-1, 1)`. Sort the means as `a < b < c`
and set `L = (1 - a²)(c - b)`, `T = (1 - b²)(c - a)`, `Rc = (1 - c²)(b - a)`.
The threshold is the minimum of `L/(L+T)`, `Rc/(Rc+T)` and `T/(T+max L Rc)`. -/
noncomputable def pstar (m : Fin 3 → ℝ) : ℝ :=
  let a := m (Tuple.sort m 0)
  let b := m (Tuple.sort m 1)
  let c := m (Tuple.sort m 2)
  let L := (1 - a ^ 2) * (c - b)
  let T := (1 - b ^ 2) * (c - a)
  let Rc := (1 - c ^ 2) * (b - a)
  min (min (L / (L + T)) (Rc / (Rc + T))) (T / (T + max L Rc))

/-- Row direction orthogonal to both constants and prescribed means. -/
noncomputable def twoRunDirection (m : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  let e := Tuple.sort m
  ![m (e 2) - m (e 1), m (e 0) - m (e 2), m (e 1) - m (e 0)] (e.symm i)

/-- Variance-weighted direction. Its image under a channel gives the three loadings. -/
noncomputable def loadingAxis (m : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (1 - m i ^ 2) * twoRunDirection m i

/-- Moving a row along the two-run direction preserves its sum. -/
theorem sum_twoRunDirection (m : Fin 3 → ℝ) : ∑ h, twoRunDirection m h = 0 := by
  rw [← Equiv.sum_comp (Tuple.sort m), Fin.sum_univ_three]
  simp [twoRunDirection]

/-- Moving a row along the two-run direction preserves its prescribed return mean. -/
theorem sum_twoRunDirection_mul (m : Fin 3 → ℝ) : ∑ h, twoRunDirection m h * m h = 0 := by
  rw [← Equiv.sum_comp (Tuple.sort m), Fin.sum_univ_three]
  simp [twoRunDirection]
  ring

private theorem min_ratio {L T R : ℝ} (hl : 0 < L) (hr : 0 < R) (ht : L + R < T) :
    min (min (L / (L + T)) (R / (R + T))) (T / (T + max L R)) =
      min L R / (min L R + T) := by
  have tp : 0 < T := by linarith
  have mid : 1 / 2 ≤ T / (T + max L R) := by
    have hm : max L R < T := max_lt (by linarith) (by linarith)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  rw [min_eq_left (le_trans (min_le_left _ _) (le_trans _ mid))]
  · rcases le_total L R with h | h
    · rw [min_eq_left h, min_eq_left]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · rw [min_eq_right h, min_eq_right]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- At the middle label `b` the loading axis is negative and dominates both positive
endpoints in magnitude. The smaller endpoint `i` determines the threshold. -/
theorem pstar_axis (m : Fin 3 → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    (inj : Function.Injective m) :
    ∃ b i, i ≠ b ∧ loadingAxis m b < 0 ∧
      (∀ h, h ≠ b → 0 < loadingAxis m h ∧ loadingAxis m h < -loadingAxis m b ∧
        loadingAxis m i ≤ loadingAxis m h) ∧
      pstar m = loadingAxis m i / (loadingAxis m i - loadingAxis m b) := by
  let e := Tuple.sort m
  have strict := (Tuple.monotone_sort m).strictMono_of_injective (inj.comp e.injective)
  have ab : m (e 0) < m (e 1) := strict (by decide : (0 : Fin 3) < 1)
  have bc : m (e 1) < m (e 2) := strict (by decide : (1 : Fin 3) < 2)
  let L := (1 - m (e 0) ^ 2) * (m (e 2) - m (e 1))
  let T := (1 - m (e 1) ^ 2) * (m (e 2) - m (e 0))
  let R := (1 - m (e 2) ^ 2) * (m (e 1) - m (e 0))
  have var (h) : 0 < 1 - m h ^ 2 := by
    nlinarith [mul_pos (by linarith [lo h] : 0 < 1 + m h) (sub_pos.mpr (hi h))]
  have hl : 0 < L := mul_pos (var _) (sub_pos.mpr bc)
  have hr : 0 < R := mul_pos (var _) (sub_pos.mpr ab)
  have ht : L + R < T := by
    have h := mul_pos (mul_pos (sub_pos.mpr ab) (sub_pos.mpr bc)) (sub_pos.mpr (ab.trans bc))
    dsimp only [L, R, T]
    linarith
  have a : loadingAxis m (e 0) = L := by simp [loadingAxis, twoRunDirection, e, L]
  have b : loadingAxis m (e 1) = -T := by
    simp [loadingAxis, twoRunDirection, e, T]
    ring
  have c : loadingAxis m (e 2) = R := by simp [loadingAxis, twoRunDirection, e, R]
  obtain ⟨i, ne, eq⟩ : ∃ i, i ≠ e 1 ∧ loadingAxis m i = min L R := by
    rcases le_total L R with h | h
    · exact ⟨e 0, e.injective.ne (by decide), a.trans (min_eq_left h).symm⟩
    · exact ⟨e 2, e.injective.ne (by decide), c.trans (min_eq_right h).symm⟩
  refine ⟨e 1, i, ne, by rw [b]; linarith, ?_, ?_⟩
  · intro h nh
    rw [eq, b, neg_neg]
    obtain ⟨j, rfl⟩ := e.surjective h
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [a]
      exact ⟨hl, by linarith, min_le_left ..⟩
    · exact (nh rfl).elim
    · rw [c]
      exact ⟨hr, by linarith, min_le_right ..⟩
  · rw [eq, b, sub_neg_eq_add]
    exact min_ratio hl hr ht

/-- Row differences preserving the sum and the mean lie along the two-run direction. -/
theorem row_direction (m : Fin 3 → ℝ) (inj : Function.Injective m)
    (v : Fin 3 → ℝ) (one : ∑ h, v h = 0) (center : ∑ h, v h * m h = 0) :
    ∃ d : ℝ, ∀ h, v h = d * twoRunDirection m h := by
  let e := Tuple.sort m
  have nz : m (e 2) - m (e 1) ≠ 0 := sub_ne_zero.mpr (inj.ne (e.injective.ne (by decide)))
  rw [← Equiv.sum_comp e, Fin.sum_univ_three] at one center
  refine ⟨v (e 0) / (m (e 2) - m (e 1)), fun h ↦ ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective h
  unfold twoRunDirection
  change v (e j) = _ *
    ![m (e 2) - m (e 1), m (e 0) - m (e 2), m (e 1) - m (e 0)] (e.symm (e j))
  rw [e.symm_apply_apply]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · exact (div_mul_cancel₀ _ nz).symm
  · change v (e 1) = _ * (m (e 0) - m (e 2))
    rw [div_mul_eq_mul_div, eq_div_iff nz]
    linear_combination m (e 2) * one - center
  · change v (e 2) = _ * (m (e 1) - m (e 0))
    rw [div_mul_eq_mul_div, eq_div_iff nz]
    linear_combination center - m (e 1) * one

/-- A displacement along the direction changes covariance by two linear terms,
one evaluated at each of the two channels. -/
theorem covariance_sub (B C : Matrix (Fin 3) (Fin 3) ℝ) (m d : Fin 3 → ℝ)
    (shift : ∀ i h, B i h - C i h = d i * twoRunDirection m h) (i j : Fin 3) :
    covMatrix B m i j - covMatrix C m i j =
      d i * (C *ᵥ loadingAxis m) j + d j * (B *ᵥ loadingAxis m) i := by
  rw [covMatrix, covMatrix, Matrix.mul_apply, Matrix.mul_apply, ← sum_sub_distrib]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun h _ ↦ ?_
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, loadingAxis]
  linear_combination (1 - m h ^ 2) * C j h * shift i h +
    (1 - m h ^ 2) * B i h * shift j h

/-- Each loading shifts by the corresponding row coefficient times a common scale. -/
theorem loading_sub (B C : Matrix (Fin 3) (Fin 3) ℝ) (m d : Fin 3 → ℝ)
    (shift : ∀ i h, B i h - C i h = d i * twoRunDirection m h) (i : Fin 3) :
    (B *ᵥ loadingAxis m) i - (C *ᵥ loadingAxis m) i =
      d i * ∑ h, twoRunDirection m h * loadingAxis m h := by
  simp only [Matrix.mulVec, dotProduct, ← sum_sub_distrib, ← sub_mul, shift,
    Finset.mul_sum, mul_assoc]

/-- The weighted square norm of the two-run direction is positive. -/
theorem direction_scale_pos (m : Fin 3 → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    (inj : Function.Injective m) : 0 < ∑ h, twoRunDirection m h * loadingAxis m h := by
  obtain ⟨b, _, _, neg, _⟩ := pstar_axis m lo hi inj
  have nz : twoRunDirection m b ≠ 0 := by
    intro zero
    simp [loadingAxis, zero] at neg
  have var (h) : 0 < 1 - m h ^ 2 := by
    nlinarith [mul_pos (by linarith [lo h] : 0 < 1 + m h) (sub_pos.mpr (hi h))]
  simp only [loadingAxis, mul_left_comm (twoRunDirection m _), ← pow_two]
  exact sum_pos' (fun h _ ↦ mul_nonneg (var h).le (sq_nonneg _))
    ⟨b, mem_univ _, mul_pos (var b) (sq_pos_of_ne_zero nz)⟩

private theorem loading_reduction (Q R : Routing (Fin 3) p) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m)
    (hv : Q.channel *ᵥ m = R.channel *ᵥ m)
    (hg : ∀ i j, i ≠ j → covMatrix Q.channel m i j = covMatrix R.channel m i j) :
    let u := Q.channel *ᵥ loadingAxis m
    let v := R.channel *ᵥ loadingAxis m
    (∀ i j, i ≠ j → u i * u j = v i * v j) ∧ (u = v → Q.weight = R.weight) := by
  intro u v
  have row (i) : ∃ d : ℝ, ∀ h, Q.channel i h - R.channel i h = d * twoRunDirection m h := by
    apply row_direction m inj (fun h ↦ Q.channel i h - R.channel i h)
    · rw [sum_sub_distrib, Q.row_sum_channel, R.row_sum_channel, sub_self]
    · simp only [sub_mul, sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun hv i)
  choose d hd using row
  let K := ∑ h, twoRunDirection m h * loadingAxis m h
  have diff (i) : u i - v i = d i * K := loading_sub _ _ m d hd i
  constructor
  · intro i j ne
    have eq : d i * v j + d j * u i = 0 :=
      (covariance_sub _ _ m d hd i j).symm.trans (sub_eq_zero.mpr (hg i j ne))
    linear_combination v j * diff i + u i * diff j + K * eq
  · intro same
    apply Q.weight_eq_of_channel_eq
    ext i h
    have hz : d i = 0 := by
      have e := diff i
      rw [same, sub_self] at e
      exact (mul_eq_zero.mp e.symm).resolve_right (direction_scale_pos m lo hi inj).ne'
    exact sub_eq_zero.mp (by rw [hd, hz, zero_mul])

/-- First-step decomposition of a channel applied to any loading vector. -/
theorem loading_step (Q : Routing (Fin 3) p) (w : Fin 3 → ℝ) (i : Fin 3) :
    (Q.channel *ᵥ w) i = Q.stop i * w i + ∑ j, Q.weight i j * (Q.channel *ᵥ w) j := by
  simp only [Matrix.mulVec, dotProduct, Q.channel_entry i, add_mul, ite_mul, zero_mul,
    Finset.sum_mul, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

private theorem loading_lower (Q : Routing (Fin 3) p) (w : Fin 3 → ℝ) (i : Fin 3)
    (a : ℝ) (ha : a ≤ w i) (lower : ∀ j, a ≤ (Q.channel *ᵥ w) j) :
    (1 - p) * w i + p * a ≤ (Q.channel *ᵥ w) i := by
  have h : (∑ j, Q.weight i j) * a ≤ ∑ j, Q.weight i j * (Q.channel *ᵥ w) j := by
    rw [Finset.sum_mul]
    exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (lower j) (Q.nonneg i j)
  rw [loading_step, Routing.stop]
  linarith [mul_le_mul_of_nonneg_right (Q.budget i) (sub_nonneg.mpr ha)]

private theorem channel_lower (Q : Routing (Fin 3) p) (w : Fin 3 → ℝ)
    (a : ℝ) (bound : ∀ h, a ≤ w h) (j : Fin 3) : a ≤ (Q.channel *ᵥ w) j := by
  calc
    a = (∑ h, Q.channel j h) * a := by rw [Q.row_sum_channel, one_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (bound h) (Q.channel_nonneg j h)

-- At the boundary an endpoint can vanish. Applying the first-step bound a second
-- time, with the middle loading as the lower bound, then determines that loading.
private theorem loading_sign (Q : Routing (Fin 3) p) (w : Fin 3 → ℝ) {b i : Fin 3}
    (ne : i ≠ b) (neg : w b < 0)
    (ends : ∀ h, h ≠ b → 0 < w h ∧ w h < -w b ∧ w i ≤ w h)
    (hp : 0 < p) (le : p ≤ w i / (w i - w b)) :
    let u := Q.channel *ᵥ w
    u b < 0 ∧ ∀ h, h ≠ b → u h = 0 → u b = w b := by
  intro u
  obtain ⟨pos, lt, _⟩ := ends i ne
  have cap := (le_div_iff₀ (by linarith : 0 < w i - w b)).mp le
  have half : p < 1 / 2 := by
    apply lt_of_le_of_lt le
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have low (j : Fin 3) : w b ≤ u j := by
    apply channel_lower Q w (w b) _ j
    intro h
    by_cases hb : h = b
    · rw [hb]
    · exact neg.le.trans (ends h hb).1.le
  have high (h : Fin 3) : w b ≤ (-w) h := by
    rw [Pi.neg_apply]
    by_cases hb : h = b
    · rw [hb]
      linarith
    · linarith [(ends h hb).2.1]
  have middle : u b < 0 := by
    have h := loading_lower Q (-w) b (w b) (high b) (channel_lower Q (-w) _ high)
    rw [Matrix.mulVec_neg, Pi.neg_apply, Pi.neg_apply] at h
    change (Q.channel *ᵥ w) b < 0
    linarith [mul_pos (by linarith : 0 < 1 - 2 * p) (neg_pos.mpr neg)]
  have endpoint (h : Fin 3) (hb : h ≠ b) : 0 ≤ (1 - p) * w h + p * w b := by
    linarith [mul_le_mul_of_nonneg_left (ends h hb).2.2 (sub_nonneg.mpr Q.subcritical.le)]
  have minimum (j : Fin 3) : u b ≤ u j := by
    by_cases jb : j = b
    · rw [jb]
    · exact middle.le.trans ((endpoint j jb).trans
        (loading_lower Q w j (w b) (neg.le.trans (ends j jb).1.le) low))
  refine ⟨middle, fun h hb zero ↦ le_antisymm ?_ (low b)⟩
  have lower := loading_lower Q w h (u b) (middle.le.trans (ends h hb).1.le) minimum
  change (1 - p) * w h + p * u b ≤ u h at lower
  apply le_of_mul_le_mul_left _ hp
  linarith [endpoint h hb]

private theorem loadings_eq {b i : Fin 3} (ne : i ≠ b) {u v : Fin 3 → ℝ} {a : ℝ}
    (hu : u b < 0 ∧ ∀ h, h ≠ b → u h = 0 → u b = a)
    (hv : v b < 0 ∧ ∀ h, h ≠ b → v h = 0 → v b = a)
    (pairs : ∀ j k, j ≠ k → u j * u k = v j * v k) : u = v := by
  have middle : u b = v b := by
    by_cases zero : ∃ h, h ≠ b ∧ u h = 0
    · obtain ⟨h, hb, hz⟩ := zero
      have eq := pairs h b hb
      rw [hz, zero_mul] at eq
      have vz := (mul_eq_zero.mp eq.symm).resolve_right hv.1.ne
      exact (hu.2 h hb hz).trans (hv.2 h hb vz).symm
    push Not at zero
    obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
      (show #({i, b} : Finset (Fin 3)) < #univ from
        card_le_two.trans_lt (by simp))
    simp only [mem_insert, mem_singleton, not_or] at hj
    have sq : u b ^ 2 = v b ^ 2 := by
      apply mul_right_cancel₀ (mul_ne_zero (zero i ne) (zero j hj.2))
      calc
        _ = (u b * u i) * (u b * u j) := by ring
        _ = (v b * v i) * (v b * v j) := by rw [pairs b i ne.symm, pairs b j (Ne.symm hj.2)]
        _ = v b ^ 2 * (u i * u j) := by rw [pairs i j (Ne.symm hj.1)]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h
    · exact h
    · linarith [hu.1, hv.1]
  funext j
  by_cases jb : j = b
  · rw [jb, middle]
  · exact mul_right_cancel₀ hv.1.ne (by rw [← middle, pairs j b jb, middle])

/-- Singleton and distinct-pair episodes determine the means and off-diagonal covariances. -/
theorem moments_of_two_one (Q R : Routing (Fin 3) p) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    (data : ∀ {k : ℕ} (l : Fin k → Fin 3), Allowed l 2 1 → ∀ x,
      HiddenLaw.episode Q (law m lo hi).mass l x = HiddenLaw.episode R (law m lo hi).mass l x) :
    Q.channel *ᵥ m = R.channel *ᵥ m ∧
      ∀ i j, i ≠ j → covMatrix Q.channel m i j = covMatrix R.channel m i j := by
  have hv : Q.channel *ᵥ m = R.channel *ᵥ m := by
    funext i
    have ok : Allowed ![i] 2 1 :=
      ⟨by decide, fun x ↦ by simpa using card_filter_le univ (fun z : Fin 1 ↦ ![i] z = x)⟩
    rw [singleton_mean Q m lo hi, singleton_mean R m lo hi]
    simp only [data _ ok]
  have hg (i j) (ne : i ≠ j) : covMatrix Q.channel m i j = covMatrix R.channel m i j := by
    have ok : Allowed ![i,j] 2 1 := by
      refine ⟨le_rfl, fun x ↦ ?_⟩
      have lt : #{z : Fin 2 | ![i,j] z = x} < #(univ : Finset (Fin 2)) := by
        apply lt_of_le_of_ne (card_filter_le ..)
        intro he
        have all := card_filter_eq_iff.mp he
        exact ne ((all 0 (mem_univ _)).trans (all 1 (mem_univ _)).symm)
      exact Nat.le_of_lt_succ (by simpa using lt)
    have eq := observed Q (law m lo hi) (Q.channel *ᵥ m) ![i,j]
    have other := observed R (law m lo hi) (R.channel *ᵥ m) ![i,j]
    simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      prod_empty, Finset.univ_eq_empty, mul_one, moments2] at eq other
    rw [eq, other, hv]
    simp only [data _ ok]
  exact ⟨hv, hg⟩

/-- At or below the threshold, singleton responses and pairs of distinct roots
identify the routing, including when an endpoint loading is zero. -/
theorem weight_eq_of_two_one_of_le_pstar (Q R : Routing (Fin 3) p) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m)
    (le : p ≤ pstar m)
    (data : ∀ {k : ℕ} (l : Fin k → Fin 3), Allowed l 2 1 → ∀ x,
      HiddenLaw.episode Q (law m lo hi).mass l x = HiddenLaw.episode R (law m lo hi).mass l x) :
    Q.weight = R.weight := by
  rcases le_or_gt p 0 with hp | hp
  · have vanish (T : Routing (Fin 3) p) : T.weight = 0 := by
      ext i j
      have bound := single_le_sum (fun k _ ↦ T.nonneg i k) (mem_univ j)
      exact le_antisymm (bound.trans ((T.budget i).trans hp)) (T.nonneg i j)
    rw [vanish Q, vanish R]
  obtain ⟨hv, hg⟩ := moments_of_two_one Q R m lo hi data
  obtain ⟨b, i, ne, neg, ends, he⟩ := pstar_axis m lo hi inj
  rw [he] at le
  obtain ⟨pairs, recover⟩ := loading_reduction Q R m lo hi inj hv hg
  exact recover (loadings_eq ne (loading_sign Q _ ne neg ends hp le)
    (loading_sign R _ ne neg ends hp le) pairs)

end PolicyIdentification.Hetero
