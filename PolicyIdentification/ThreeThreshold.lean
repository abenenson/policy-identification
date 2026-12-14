module

public import PolicyIdentification.ThreeRow

/-!
# The second threshold for three distinct sign means

`pstar2` uses two rational candidates per endpoint in sorted coordinates.
The middle row is needed only to prove that these candidates suffice.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Hetero

open Matrix Finset
open scoped BigOperators

variable {p : ℝ}

/-- Candidate odds for one endpoint. The normalized loading axis is
`(l,-1,h)` in endpoint, middle, other-endpoint order. A missing candidate
is assigned 2, strictly above the minimum of the retained candidates. -/
noncomputable def endpointOdds (a b c l h : ℝ) : ℝ :=
  let d := h * b * (1 + l) / (a - l * b)
  let s := l * b / (c - h * b)
  min (if a - l * b ≠ 0 ∧ 0 ≤ d then
    max (d / (1 + h)) (max l (l * (h + d) / (l + h))) else 2)
    (if c - h * b ≠ 0 ∧ 0 < s then l + (1 + h) * s else 2)

/-- Second critical call budget. Sort the means and take the smaller of
the two endpoint odds, then transform odds back to a probability. -/
noncomputable def pstar2 (m : Fin 3 → ℝ) : ℝ :=
  let e := Tuple.sort m
  let a := m (e 0)
  let b := m (e 1)
  let c := m (e 2)
  let l := loadingAxis m (e 0) / (-loadingAxis m (e 1))
  let h := loadingAxis m (e 2) / (-loadingAxis m (e 1))
  let P := min (endpointOdds a b c l h) (endpointOdds c b a h l)
  P / (1 + P)

/-- An example with distinct thresholds for two and three distinct roots. -/
theorem thresholds_example :
    let m : Fin 3 → ℝ := ![-1 / 2, -1 / 4, 1 / 2]
    pstar m = 1 / 6 ∧ pstar2 m = 3 / 10 := by
  intro m
  have sorted : Tuple.sort m = Equiv.refl _ := by
    apply Tuple.sort_eq_refl_iff_monotone.mpr
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [m]
  simp only [pstar, pstar2, loadingAxis, twoRunDirection, sorted, Equiv.refl_apply,
    Equiv.refl_symm]
  norm_num [m, endpointOdds, min_def, max_def]

variable {a b c l h P : ℝ}

-- Compare a positive solution directly with its left boundary. Multiplying
-- by the two linear denominators avoids any differentiability assumptions.
private theorem endpoint_boundary {s d A C : ℝ} (hl : 0 < l) (hh : 0 < h) (hs : 0 < s)
    (hd : 0 < d) (gap : 0 < l * h * b ^ 2 - A * C)
    (eq : d * l * (A - h * b * s) =
      h * (l * b - C * s) * (1 + l + (1 + h) * s + s * d)) :
    (A ≠ 0 ∧ 0 ≤ h * b * (1 + l) / A ∧ h * b * (1 + l) / A < d) ∨
    (C ≠ 0 ∧ 0 < l * b / C ∧ l * b / C < s) := by
  let U := l * b - C * s
  rcases lt_or_ge (b * U) 0 with neg | nonneg
  · right
    have lt : l * b * (l * b) < s * (C * (l * b)) := by
      dsimp only [U] at neg
      linarith only [mul_neg_of_pos_of_neg hl neg]
    have pos := pos_of_mul_pos_right ((mul_self_nonneg _).trans_lt lt) hs.le
    obtain ⟨nc, nb⟩ := mul_ne_zero_iff.mp pos.ne'
    rw [← mul_div_mul_right _ _ nb]
    exact ⟨nc, div_pos (mul_self_pos.mpr nb) pos, (div_lt_iff₀ pos).mpr lt⟩
  · left
    have cmp : h * b * (1 + l) * U < d * (A * U) := by
      have pos := mul_pos (mul_pos hd gap) hs
      have nn := mul_nonneg (mul_nonneg hh.le nonneg)
        (show 0 ≤ (1 + h) * s + s * d by positivity)
      dsimp only [U] at nn ⊢
      linear_combination -b * eq + pos + nn
    have nn : 0 ≤ h * b * (1 + l) * U := by
      linarith only [mul_nonneg (mul_nonneg hh.le nonneg) (show 0 ≤ 1 + l by positivity)]
    have pos := pos_of_mul_pos_right (nn.trans_lt cmp) hd.le
    obtain ⟨na, nu⟩ := mul_ne_zero_iff.mp pos.ne'
    rw [← mul_div_mul_right _ _ nu]
    exact ⟨na, div_nonneg nn pos.le, (div_lt_iff₀ pos).mpr cmp⟩

/-- At an endpoint, the positive solutions of the row equation cost strictly
more than one of its two boundary candidates. -/
theorem endpointOdds_lt_of_witness (hl : 0 < l) (hh : 0 < h)
    (gap : 0 < a * b * h - a * c + b * c * l)
    (wit : RowWitness P a b c l (-1) h) :
    endpointOdds a b c l h < P := by
  obtain ⟨r, s, u, v, ⟨hr, hs, hu, hv, nz, up, vp, cost⟩, z, det⟩ := wit
  obtain rfl : r = l + h * s := by linarith
  let d := h * u + v
  have hd : 0 < d := by
    rcases hu.eq_or_lt with e | e
    · dsimp only [d]
      rw [← e, mul_zero, zero_add]
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hh e) hv
  have eq : d * l * (a - l * b - h * b * s) =
      h * (l * b - (c - h * b) * s) * (1 + l + (1 + h) * s + s * d) := by
    dsimp only [d]
    linear_combination -det
  have lim := endpoint_boundary hl hh hs hd (by linarith only [gap]) eq
  have bound : l + (1 + h) * s + l * u + s * d ≤ P := by
    dsimp only [d]
    linarith only [cost]
  have row : l + (1 + h) * s ≤ P := by
    linarith only [bound, mul_nonneg hl.le hu, mul_pos hs hd]
  unfold endpointOdds
  dsimp only
  rw [min_lt_iff]
  rcases lim with ⟨na, nn, lt⟩ | ⟨nc, pos, lt⟩
  · left
    rw [ite_eq_left ⟨na, nn⟩, max_lt_iff, max_lt_iff, div_lt_iff₀ (by positivity : 0 < 1 + h),
      div_lt_iff₀ (by positivity : 0 < l + h)]
    have lin : l + l * u ≤ P := by
      linarith only [bound, mul_pos hs hd, mul_pos (by positivity : 0 < 1 + h) hs]
    dsimp only [d] at lt
    exact ⟨by linarith only [lt, vp, mul_le_mul_of_nonneg_left up hh.le],
      by linarith only [row, mul_pos (by positivity : 0 < 1 + h) hs],
      by linarith only [mul_lt_mul_of_pos_left lt hl, mul_le_mul_of_nonneg_left lin hh.le,
        mul_le_mul_of_nonneg_left vp hl.le]⟩
  · right
    rw [ite_eq_left ⟨nc, pos⟩]
    exact lt_of_lt_of_le (by gcongr) row

-- The endpoint beyond a nonnegative middle always supplies a candidate.
private theorem upper_endpoint (hl : 0 < l) (hh : 0 < h) (small : l + h < 1)
    (hb : 0 ≤ b) (bc : b < c) :
    endpointOdds c b a h l < 2 ∧ (h ≤ l → endpointOdds c b a h l < 1) := by
  have den : l * b < c - h * b := by
    linarith [mul_le_mul_of_nonneg_right small.le hb]
  have dp := lt_of_le_of_lt (mul_nonneg hl.le hb) den
  let d := l * b * (1 + h) / (c - h * b)
  have dn : 0 ≤ d := by dsimp only [d]; positivity
  have one : h < 1 := by linarith
  have dl : d < 1 + h := (div_lt_iff₀ dp).mpr (by
    linarith only [mul_lt_mul_of_pos_right den (show 0 < 1 + h by positivity)])
  have sum : l + d < 2 := by linarith
  have bd : endpointOdds c b a h l ≤ max (d / (1 + l)) (max h (h * (l + d) / (h + l))) := by
    unfold endpointOdds
    dsimp only
    rw [ite_eq_left ⟨dp.ne', dn⟩]
    exact min_le_left ..
  have p1 : 0 < 1 + l := by positivity
  have p2 : 0 < h + l := by positivity
  constructor
  · apply lt_of_le_of_lt bd
    rw [max_lt_iff, max_lt_iff, div_lt_iff₀ p1, div_lt_iff₀ p2]
    exact ⟨by linarith, by linarith, by linarith [mul_lt_mul_of_pos_left sum hh]⟩
  · intro le
    apply lt_of_le_of_lt bd
    rw [max_lt_iff, max_lt_iff, div_lt_iff₀ p1, div_lt_iff₀ p2]
    exact ⟨by linarith, one, by linarith [mul_lt_mul_of_pos_left sum hh]⟩

private theorem endpointOdds_neg (a b c l h : ℝ) :
    endpointOdds (-a) (-b) (-c) l h = endpointOdds a b c l h := by
  simp only [endpointOdds, mul_neg, show -a - -(l * b) = -(a - l * b) by ring,
    show -c - -(h * b) = -(c - h * b) by ring, neg_mul, neg_div_neg_eq, ne_eq, neg_eq_zero]

/-- At least one of the four candidates beats the sentinel in odds. -/
theorem min_endpointOdds_lt_two (hl : 0 < l) (hh : 0 < h) (small : l + h < 1)
    (ab : a < b) (bc : b < c) :
    min (endpointOdds a b c l h) (endpointOdds c b a h l) < 2 := by
  rcases le_total 0 b with hb | hb
  · exact (min_le_right ..).trans_lt (upper_endpoint hl hh small hb bc).1
  · apply lt_of_le_of_lt (min_le_left ..)
    rw [← endpointOdds_neg]
    exact (upper_endpoint hh hl (by linarith) (neg_nonneg.mpr hb) (neg_lt_neg ab)).1

private theorem witness_neg {L J K : ℝ} (wit : RowWitness P a b c L J K) :
    RowWitness P (-a) (-b) (-c) L J K := by
  obtain ⟨r, s, u, v, cost, z, det⟩ := wit
  refine ⟨r, s, u, v, cost, z, ?_⟩
  linear_combination -det

-- A cheap middle row can be reinterpreted at the larger endpoint. Its new
-- inverse entry is positive and strictly below the original first entry.
private theorem middle_transfer {q v u t : ℝ} (hl : 0 < l) (lh : l < h)
    (small : l + h < 1) (ab : a < b) (bc : b < c) (hb : 0 ≤ b)
    (cost : RowCost P q v u t) (cheap : P < 2)
    (rel : RowRelation b a c (-1) l h q v u t) :
    RowWitness P c b a h (-1) l := by
  obtain ⟨hq, hv, hu, ht, _, up, tp, row⟩ := cost
  obtain ⟨eq, det⟩ := rel
  have hh := hl.trans lh
  have qv : q + v < 2 := by linarith [mul_nonneg hq.le hu, mul_nonneg hv.le ht]
  have q1 : q < 1 := by
    by_contra! ge
    linarith [mul_lt_mul_of_pos_left qv hh, mul_le_mul_of_nonneg_left ge (sub_pos.mpr lh).le]
  have v1 : 1 < v := by
    by_contra! le
    linarith [mul_le_mul_of_nonneg_left le hh.le, mul_lt_mul_of_pos_left q1 hl]
  let U := a * q - b
  let Z := c * v - b
  let V := l * q * U + h * v * Z
  let T := 1 + q + v
  let D := h * u - l * t
  have un : U < 0 := by
    dsimp only [U]
    linarith [mul_lt_mul_of_pos_right ab hq, mul_le_mul_of_nonneg_left q1.le hb]
  have zp : 0 < Z := by
    dsimp only [Z]
    linarith [mul_lt_mul_of_pos_left v1 (hb.trans_lt bc)]
  have tt : 2 < T := by dsimp only [T]; linarith
  have value : V = -b + l * a * q ^ 2 + h * c * v ^ 2 := by
    dsimp only [V, U, Z]
    linear_combination -b * eq
  have id : l * h * (Z - U) * T = D * V := by
    rw [value]
    dsimp only [Z, U, D, T]
    linear_combination det
  have vp : 0 < V := by
    by_contra! nv
    have low : -2 * l ≤ D := by
      dsimp only [D]
      linarith [mul_nonneg hh.le hu, mul_le_mul_of_nonneg_left (tp.trans cheap.le) hl.le]
    have left : 2 * l * q < h * T := by
      linarith [mul_lt_mul_of_pos_left q1 hl, mul_lt_mul_of_pos_left tt hh]
    have vx : l * q * U < V := lt_add_of_pos_right _ (by positivity)
    linarith only [id, mul_le_mul_of_nonpos_right low nv,
      mul_lt_mul_of_pos_left vx hl, mul_lt_mul_of_neg_right left (mul_neg_of_pos_of_neg hl un),
      mul_pos (mul_pos (mul_pos hl hh) zp) (show 0 < T by linarith)]
  let d := -l * U * T / V
  have tp' : 0 < T := by linarith
  have dp : 0 < d := div_pos (mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hl) un) tp') vp
  have hd : d * V = -l * U * T := div_mul_cancel₀ _ vp.ne'
  have du : d < u := by
    have lt : h * d < D := by
      apply lt_of_mul_lt_mul_right _ vp.le
      linarith only [id, congrArg (fun x ↦ h * x) hd, mul_pos (mul_pos (mul_pos hl hh) zp) tp']
    dsimp only [D] at lt
    exact lt_of_mul_lt_mul_left (by linarith [mul_nonneg hl.le ht] : h * d < h * u) hh.le
  refine ⟨1 / v, q / v, 0, d, ⟨by positivity, by positivity, le_rfl, dp.le, by linarith,
    hu.trans up, du.le.trans up, ?_⟩, ?_, ?_⟩
  · have pos : 0 < P := dp.trans_le (du.le.trans up)
    rw [mul_zero, add_zero, div_mul_eq_mul_div, ← add_div, ← add_div, div_le_iff₀ hv]
    linarith [mul_le_mul_of_nonneg_left du.le hq.le, mul_nonneg hv.le ht,
      mul_lt_mul_of_pos_left v1 pos]
  · field_simp
    linarith
  · rw [value] at hd
    dsimp only [U, T] at hd
    field_simp
    linear_combination -hd

private theorem middle_lt (hl : 0 < l) (hh : 0 < h) (small : l + h < 1)
    (ab : a < b) (bc : b < c) (hb : 0 ≤ b) (gap : 0 < a * b * h - a * c + b * c * l)
    (wit : RowWitness P b a c (-1) l h) :
    endpointOdds c b a h l < P := by
  obtain ⟨bound, low⟩ := upper_endpoint (a := a) hl hh small hb bc
  by_cases cheap : P < 2
  · obtain ⟨q, v, u, t, cost, rel⟩ := wit
    rcases le_or_gt h l with le | lt
    · apply lt_trans (low le)
      obtain ⟨hq, hv, hu, ht, _, _, _, row⟩ := cost
      have eq := rel.1
      linarith [mul_lt_mul_of_pos_right (show l < 1 by linarith) hq,
        mul_lt_mul_of_pos_right (show h < 1 by linarith) hv,
        mul_nonneg hq.le hu, mul_nonneg hv.le ht]
    · exact endpointOdds_lt_of_witness hh hl (by linarith only [gap])
        (middle_transfer hl lt small ab bc hb cost cheap rel)
  · exact bound.trans_le (not_lt.mp cheap)

/-- All four retained values are nonnegative in odds. -/
theorem endpointOdds_nonneg (hl : 0 < l) (hh : 0 < h) :
    0 ≤ endpointOdds a b c l h := by
  unfold endpointOdds
  dsimp only
  apply le_min
  · split
    · exact le_max_of_le_right (le_max_of_le_left hl.le)
    · norm_num
  · split
    · rename_i g
      have pos := g.2
      positivity
    · norm_num

/-- Normalized loading coordinates in sorted order, with the strictly
positive gap controlling the variation of the endpoint equation. -/
theorem sorted_axis (m : Fin 3 → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    (inj : Function.Injective m) :
    ∃ (i j k : Fin 3) (l h T : ℝ), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ m i < m j ∧ m j < m k ∧
      0 < l ∧ 0 < h ∧ l + h < 1 ∧ 0 < T ∧
      loadingAxis m i = T * l ∧ loadingAxis m j = T * (-1) ∧ loadingAxis m k = T * h ∧
      0 < m i * m j * h - m i * m k + m j * m k * l ∧
      let P := min (endpointOdds (m i) (m j) (m k) l h) (endpointOdds (m k) (m j) (m i) h l)
      pstar2 m = P / (1 + P) := by
  let e := Tuple.sort m
  let i := e 0
  let j := e 1
  let k := e 2
  have strict := (Tuple.monotone_sort m).strictMono_of_injective (inj.comp e.injective)
  have ab : m i < m j := strict (by decide : (0 : Fin 3) < 1)
  have bc : m j < m k := strict (by decide : (1 : Fin 3) < 2)
  have var (t) : 0 < 1 - m t ^ 2 := by
    nlinarith [mul_pos (by linarith [lo t] : 0 < 1 + m t) (sub_pos.mpr (hi t))]
  let T := -loadingAxis m j
  let l := loadingAxis m i / T
  let h := loadingAxis m k / T
  have et : T = (1 - m j ^ 2) * (m k - m i) := by
    simp only [T, i, j, k, e, loadingAxis, twoRunDirection, Equiv.symm_apply_apply]
    change -((1 - _ ^ 2) * (_ - _)) = _
    ring
  have tp : 0 < T := et.symm ▸ mul_pos (var _) (sub_pos.mpr (ab.trans bc))
  have li : loadingAxis m i = (1 - m i ^ 2) * (m k - m j) := by
    simp [i, j, k, e, loadingAxis, twoRunDirection]
  have hk : loadingAxis m k = (1 - m k ^ 2) * (m j - m i) := by
    simp [i, j, k, e, loadingAxis, twoRunDirection]
  have lp : 0 < l := div_pos (li.symm ▸ mul_pos (var _) (sub_pos.mpr bc)) tp
  have hp : 0 < h := div_pos (hk.symm ▸ mul_pos (var _) (sub_pos.mpr ab)) tp
  have el : loadingAxis m i = T * l := (mul_div_cancel₀ _ tp.ne').symm
  have eh : loadingAxis m k = T * h := (mul_div_cancel₀ _ tp.ne').symm
  have gap := mul_pos (mul_pos (sub_pos.mpr ab) (sub_pos.mpr bc)) (sub_pos.mpr (ab.trans bc))
  refine ⟨i, j, k, l, h, T, fun eq ↦ ab.ne (congrArg m eq),
    fun eq ↦ (ab.trans bc).ne (congrArg m eq),
    fun eq ↦ bc.ne (congrArg m eq),
    ab, bc, lp, hp, ?_, tp, el, by simp [T], eh, ?_, rfl⟩
  · apply lt_of_mul_lt_mul_left _ tp.le
    rw [mul_add, ← el, ← eh, li, hk]
    linarith only [et, gap]
  · apply lt_of_mul_lt_mul_left _ tp.le
    have a := el.symm.trans li
    have c := eh.symm.trans hk
    linarith only [gap, congrArg (fun x ↦ m i * m j * x) c,
      congrArg (fun x ↦ m j * m k * x) a, congrArg (fun x ↦ m i * m k * x) et]

private theorem unscale_row {L J K T : ℝ} (pos : 0 < T)
    (w : RowWitness P a b c (T * L) (T * J) (T * K)) :
    RowWitness P a b c L J K := by
  obtain ⟨r, s, u, v, cost, rel⟩ := w
  exact ⟨r, s, u, v, cost, (rowRelation_scale _ _ _ _ _ _ _ _ _ _ _ pos.ne').mp rel⟩

/-- For three distinct means, three distinct roots identify the routing up to
and including the second threshold. -/
theorem identifiesAt_three_one_of_le_pstar2 (hp : 0 < p) (hp' : p < 1) (m : Fin 3 → ℝ)
    (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1) (inj : Function.Injective m)
    (le : p ≤ pstar2 m) : IdentifiesAt p m lo hi 3 1 := by
  obtain ⟨i, j, k, l, h, T, ij, ik, jk, ab, bc, hl, hh, small, tp, wi, wj, wk, gap, val⟩ :=
    sorted_axis m lo hi inj
  let L := endpointOdds (m i) (m j) (m k) l h
  let H := endpointOdds (m k) (m j) (m i) h l
  change pstar2 m = min L H / (1 + min L H) at val
  rw [val] at le
  have nonneg : 0 ≤ min L H := le_min (endpointOdds_nonneg hl hh) (endpointOdds_nonneg hh hl)
  have cap : p / (1 - p) ∈ Set.Ioc 0 (min L H) := by
    refine ⟨div_pos hp (sub_pos.mpr hp'), ?_⟩
    rw [le_div_iff₀ (by linarith : 0 < 1 + min L H)] at le
    rw [div_le_iff₀ (sub_pos.mpr hp')]
    linarith
  intro Q R data
  by_contra diff
  obtain ⟨a, witness⟩ := exists_rowWitness Q R m lo hi inj diff data
  have cover : ∀ i j k a : Fin 3, i ≠ j → i ≠ k → j ≠ k → a = i ∨ a = j ∨ a = k := by
    decide
  have left := cap.2.trans (min_le_left L H)
  have right := cap.2.trans (min_le_right L H)
  rcases cover i j k a ij ik jk with eq | eq | eq <;> subst a
  · have w := witness j k ij ik jk
    rw [wi, wj, wk] at w
    exact left.not_gt (endpointOdds_lt_of_witness hl hh gap (unscale_row tp w))
  · rcases le_total 0 (m j) with hb | hb
    · have w := witness i k ij.symm jk ik
      rw [wj, wi, wk] at w
      exact right.not_gt (middle_lt hl hh small ab bc hb gap (unscale_row tp w))
    · have w := witness k i jk ij.symm ik.symm
      rw [wj, wk, wi] at w
      apply left.not_gt
      dsimp only [L]
      rw [← endpointOdds_neg]
      exact middle_lt hh hl (by linarith) (neg_lt_neg bc) (neg_lt_neg ab) (neg_nonneg.mpr hb)
        (by linarith only [gap]) (witness_neg (unscale_row tp w))
  · have w := witness j i jk.symm ik.symm ij.symm
    rw [wk, wj, wi] at w
    exact right.not_gt (endpointOdds_lt_of_witness hh hl (by linarith only [gap])
      (unscale_row tp w))

end PolicyIdentification.Hetero
