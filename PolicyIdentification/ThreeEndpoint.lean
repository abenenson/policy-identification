module

public import PolicyIdentification.ThreeThreshold

/-!
# Strict realizations above a boundary candidate

For either kind of endpoint candidate, `exists_strict_endpoint` moves a
short distance to its right and splits the resulting inverse cost strictly
inside the available budget.
-/

@[expose] public section
open PolicyIdentification (Routing)
namespace PolicyIdentification.Hetero

open Filter
open scoped Topology

variable {a b c l h P : ℝ}

/-- Strict row and inverse-column costs allow interior perturbations. -/
def StrictRow (P r s u v : ℝ) : Prop :=
  0 < r ∧ 0 < s ∧ 0 < u ∧ 0 < v ∧ u < P ∧ v < P ∧ r + s + r * u + s * v < P

private def Room (P l h s d : ℝ) : Prop :=
  d < P * (1 + h) ∧ l + (1 + h) * s + s * d < P ∧
    (l + (1 + h) * s) * h + (l + h * s) * d < P * (l + h)

-- Split d as h*u + v. All three upper bounds on u exceed both lower bounds.
private theorem split_cost {s d : ℝ} (hl : 0 < l) (hh : 0 < h) (pp : 0 < P)
    (hs : 0 < s) (hd : 0 < d) (cost : Room P l h s d) :
    ∃ u v, StrictRow P (l + h * s) s u v ∧ h * u + v = d := by
  obtain ⟨first, second, third⟩ := cost
  let X := P - (l + (1 + h) * s + s * d)
  have xp : 0 < X := sub_pos.mpr second
  have gap : max 0 ((d - P) / h) < min P (min (d / h) (X / l)) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨pp, div_pos hd hh, div_pos xp hl⟩, (div_lt_iff₀ hh).mpr (by linarith),
      (div_lt_div_iff_of_pos_right hh).mpr (by linarith), (div_lt_div_iff₀ hh hl).mpr ?_⟩
    dsimp only [X]
    linarith only [third]
  obtain ⟨u, low, high⟩ := exists_between gap
  rw [max_lt_iff, div_lt_iff₀ hh] at low
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀ hh, lt_div_iff₀ hl] at high
  refine ⟨u, d - h * u, ⟨by positivity, hs, low.1, by linarith [high.2.1],
    high.1, by linarith [low.2], ?_⟩, by ring⟩
  have lim := high.2.2
  dsimp only [X] at lim
  linarith only [lim]

private theorem room_near {D : ℝ → ℝ} {x : ℝ}
    (cont : ContinuousAt D x) (atx : Room P l h x (D x)) :
    ∀ᶠ s in 𝓝 x, Room P l h s (D s) := by
  have a : ContinuousAt (fun s ↦ l + (1 + h) * s + s * D s) x := by fun_prop
  have b : ContinuousAt (fun s ↦ (l + (1 + h) * s) * h + (l + h * s) * D s) x := by
    fun_prop
  exact (cont.eventually_lt continuousAt_const atx.1).and
    ((a.eventually_lt continuousAt_const atx.2.1).and
      (b.eventually_lt continuousAt_const atx.2.2))

-- At either boundary the denominator is nonzero. If the numerator is zero,
-- cross multiplication gives the sign of the quotient immediately to the right.
private theorem enter_branch {x d : ℝ}
    (hl : 0 < l) (hh : 0 < h) (pp : 0 < P) (gap : 0 < a * b * h - a * c + b * c * l)
    (hx : 0 ≤ x) (hd : 0 ≤ d) (cost : Room P l h x d)
    (left : x * (l * b - (c - h * b) * x) = 0)
    (nz : a - l * b - h * b * x ≠ 0)
    (eq : d * (l * (a - l * b - h * b * x)) =
      h * (l * b - (c - h * b) * x) * (1 + l + (1 + h) * x)) :
    ∃ r s u v, StrictRow P r s u v ∧ RowRelation a b c l (-1) h r s u v := by
  let U (s : ℝ) := l * b - (c - h * b) * s
  let X (s : ℝ) := a - l * b - h * b * s
  let T (s : ℝ) := 1 + l + (1 + h) * s
  let V (s : ℝ) := l * X s - h * s * U s
  let D (s : ℝ) := h * U s * T s / V s
  change x * U x = 0 at left
  change X x ≠ 0 at nz
  change d * (l * X x) = h * U x * T x at eq
  have vx : V x = l * X x := by dsimp only [V]; rw [mul_assoc h, left, mul_zero, sub_zero]
  have vn : V x ≠ 0 := vx.symm ▸ mul_ne_zero hl.ne' nz
  have dx : D x = d := (div_eq_iff vn).mpr (by rw [vx, eq])
  have cont : ContinuousAt D x := by
    unfold D
    exact ContinuousAt.div (by unfold U T; fun_prop) (by unfold V U X; fun_prop) vn
  have vxpos : 0 < V x * X x := by
    rw [vx, mul_assoc]
    exact mul_pos hl (mul_self_pos.mpr nz)
  have vs : ∀ᶠ s in 𝓝 x, 0 < V s * X x := by
    have ct : ContinuousAt (fun s ↦ V s * X x) x := by unfold V U X; fun_prop
    exact continuousAt_const.eventually_lt ct vxpos
  have positive : ∀ᶠ s in 𝓝 x, x < s → 0 < D s := by
    rcases hd.eq_or_lt with dz | dp
    · have tx : 0 < T x := by dsimp only [T]; positivity
      rw [← dz, zero_mul] at eq
      have ux := (mul_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_right tx.ne')).resolve_left
        hh.ne'
      filter_upwards [vs] with s hs gt
      have us : 0 < U s * X x := by
        have ident : U s * X x - U x * X s = (a * b * h - a * c + b * c * l) * (s - x) := by
          dsimp only [U, X]
          ring
        rw [ux, zero_mul, sub_zero] at ident
        exact ident.symm ▸ mul_pos gap (sub_pos.mpr gt)
      have ts : 0 < T s := by
        have sp := hx.trans_lt gt
        dsimp only [T]
        positivity
      dsimp only [D]
      rw [← mul_div_mul_right _ _ nz]
      apply div_pos _ hs
      linarith only [mul_pos (mul_pos hh us) ts]
    · filter_upwards [continuousAt_const.eventually_lt cont (dp.trans_eq dx.symm)] with s hs _
      exact hs
  rw [← dx] at cost
  obtain ⟨s, ⟨room, pos, good⟩, gt⟩ :=
    ((((room_near cont cost).and (positive.and vs)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] x, s ∈ Set.Ioi x)).exists
  change x < s at gt
  obtain ⟨u, v, bounds, split⟩ := split_cost hl hh pp (hx.trans_lt gt) (pos gt) room
  refine ⟨_, s, u, v, bounds, by ring, ?_⟩
  have id : (h * u + v) * V s = h * U s * T s := by
    rw [split]
    exact div_mul_cancel₀ _ (mul_ne_zero_iff.mp good.ne').1
  dsimp only [V, X, U, T] at id
  linear_combination -id

/-- Either retained endpoint candidate below the available odds gives
strictly feasible row parameters satisfying the exact determinant equation. -/
theorem exists_strict_endpoint (hl : 0 < l) (hh : 0 < h) (pp : 0 < P)
    (gap : 0 < a * b * h - a * c + b * c * l)
    (cheap : endpointOdds a b c l h < min P 2) :
    ∃ r s u v, StrictRow P r s u v ∧ RowRelation a b c l (-1) h r s u v := by
  let d := h * b * (1 + l) / (a - l * b)
  let s := l * b / (c - h * b)
  unfold endpointOdds at cheap
  change min (if a - l * b ≠ 0 ∧ 0 ≤ d then
    max (d / (1 + h)) (max l (l * (h + d) / (l + h))) else 2)
    (if c - h * b ≠ 0 ∧ 0 < s then l + (1 + h) * s else 2) < min P 2 at cheap
  rcases min_lt_iff.mp cheap with first | second
  · split at first
    · rename_i guard
      have lt := first.trans_le (min_le_left ..)
      rw [max_lt_iff, max_lt_iff, div_lt_iff₀ (by positivity : 0 < 1 + h),
        div_lt_iff₀ (by positivity : 0 < l + h)] at lt
      refine enter_branch hl hh pp gap (x := 0) le_rfl guard.2 ?_ (by ring)
        (by simpa using guard.1) ?_
      · exact ⟨lt.1, by linarith [lt.2.1], by linarith [lt.2.2]⟩
      · have eq : d * (a - l * b) = h * b * (1 + l) := div_mul_cancel₀ _ guard.1
        linear_combination l * eq
    · exact ((min_le_right P 2).not_gt first).elim
  · split at second
    · rename_i guard
      have lt := second.trans_le (min_le_left ..)
      have z : l * b - (c - h * b) * s = 0 := sub_eq_zero.mpr (mul_div_cancel₀ _ guard.1).symm
      have nz : a - l * b - h * b * s ≠ 0 := by
        intro zero
        have pos := mul_pos gap guard.2
        have eq : (a * b * h - a * c + b * c * l) * s = 0 := by
          linear_combination (a - l * b) * z - l * b * zero
        exact pos.ne' eq
      refine enter_branch hl hh pp gap guard.2.le (d := 0) le_rfl ?_ (by rw [z, mul_zero])
        nz (by rw [z]; ring)
      exact ⟨by positivity, by linarith, by
        linarith [mul_lt_mul_of_pos_right lt hh, mul_pos pp hl]⟩
    · exact ((min_le_right P 2).not_gt second).elim

end PolicyIdentification.Hetero
