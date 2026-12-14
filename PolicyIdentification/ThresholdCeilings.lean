module

public import PolicyIdentification.ThreeThreshold
import Mathlib.Analysis.Real.Sqrt

/-!
# Universal three-label threshold bounds

Two endpoint candidates suffice for the strict upper bound on the second threshold.
-/

@[expose] public section
open PolicyIdentification (Routing sign)
namespace PolicyIdentification.Hetero

open Matrix Finset Filter
open scoped BigOperators Topology Classical

private theorem reflect_odds (a b c l h : ℝ) :
    endpointOdds (-a) (-b) (-c) l h = endpointOdds a b c l h := by
  simp only [endpointOdds, mul_neg, show -a - -(l * b) = -(a - l * b) by ring,
    show -c - -(h * b) = -(c - h * b) by ring, neg_mul, neg_div_neg_eq, ne_eq, neg_eq_zero]

-- If the right endpoint is expensive, its cost forces a positive
-- denominator at the left endpoint and bounds that candidate instead.
private theorem odds_ceiling {a b c l h T D : ℝ}
    (hl : 0 < l) (hh : 0 < h) (small : l + h < 1)
    (hb : 0 ≤ b) (bc : b < c) (tp : 0 < T)
    (et : T = (1 - b ^ 2) * (c - a))
    (el : T * l = (1 - a ^ 2) * (c - b)) (eh : T * h = (1 - c ^ 2) * (b - a))
    (hd : 1 < D) (root : 2 * D * (D - 1) = 1) :
    min (endpointOdds a b c l h) (endpointOdds c b a h l) < D := by
  have dp : 0 < D := by linarith
  have hc := hb.trans_lt bc
  have hc' : 0 < c - h * b := by nlinarith
  let d := l * b * (1 + h) / (c - h * b)
  have dn : 0 ≤ d := by unfold d; positivity
  have right : endpointOdds c b a h l ≤ max (d / (1 + l)) (max h (h * (l + d) / (h + l))) := by
    apply (min_le_left _ _).trans
    rw [ite_eq_left ⟨hc'.ne', dn⟩]
  by_cases cheap : l + d < D * (1 + l)
  · apply (min_le_right _ _).trans_lt
    apply right.trans_lt
    rw [max_lt_iff, max_lt_iff, div_lt_iff₀ (by positivity : 0 < 1 + l),
      div_lt_iff₀ (by positivity : 0 < h + l)]
    refine ⟨by linarith, by linarith, ?_⟩
    have h1 : h < 1 := by linarith
    linarith [mul_lt_mul_of_pos_left cheap hh, mul_lt_mul_of_pos_left h1 (mul_pos dp hl)]
  let F := b + c - a - a * b * c
  have factor : T * (c - h * b) = (c - b) * F := by
    unfold F
    linear_combination c * et - b * eh
  have fp : 0 < F := pos_of_mul_pos_right (factor ▸ mul_pos tp hc') (sub_pos.mpr bc).le
  have eq : (l + d) * F = (1 - a ^ 2) * (b + c) := by
    have ed : d * (c - h * b) = l * b * (1 + h) := div_mul_cancel₀ _ hc'.ne'
    apply mul_left_cancel₀ (sub_pos.mpr bc).ne'
    linear_combination T * ed - (l + d) * factor + (b + c) * el
  have large : 1 < l + d := by nlinarith
  have ap : 0 < a := by
    by_contra! neg
    have le := mul_nonpos_of_nonpos_of_nonneg neg (show 0 ≤ b * c by positivity)
    have lt := mul_lt_mul_of_pos_right large fp
    unfold F at lt eq
    nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ b + c by positivity)]
  have bound : b * (l + d - 1) < a := by
    apply lt_of_mul_lt_mul_right _ fp.le
    have rel : (b * (l + d - 1) - a) * F = -(a * T) := by
      unfold F at eq ⊢
      linear_combination b * eq + a * et
    linarith [mul_pos ap tp]
  have forced : b * (1 + l) * (D - 1) < a - l * b := by
    linarith [mul_le_mul_of_nonneg_left (le_of_not_gt cheap) hb]
  have denom : 0 < a - l * b := lt_of_le_of_lt (by have := sub_pos.mpr hd; positivity) forced
  let e := h * b * (1 + l) / (a - l * b)
  have en : 0 ≤ e := by unfold e; positivity
  have emax : e < 2 * D * h := by
    apply (div_lt_iff₀ denom).mpr
    linarith only [mul_lt_mul_of_pos_left forced (by positivity : 0 < 2 * D * h),
      congrArg (fun z ↦ h * b * (1 + l) * z) root]
  apply (min_le_left _ _).trans_lt
  apply (min_le_left _ _).trans_lt
  rw [ite_eq_left ⟨denom.ne', en⟩]
  change max (e / (1 + h)) (max l (l * (h + e) / (l + h))) < D
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ (by positivity : 0 < 1 + h),
    div_lt_iff₀ (by positivity : 0 < l + h)]
  have am : 4 * l * h < l + h := by nlinarith [sq_nonneg (l - h)]
  refine ⟨by nlinarith, by linarith, ?_⟩
  linarith [mul_pos hl hh, mul_lt_mul_of_pos_left emax hl, mul_lt_mul_of_pos_left am dp,
    mul_lt_mul_of_pos_right hd (mul_pos hl hh)]

/-- Strict universal ceilings on the two critical budgets for three distinct
interior means. -/
theorem threshold_ceilings (m : Fin 3 → ℝ) (lo : ∀ i, -1 < m i) (hi : ∀ i, m i < 1)
    (inj : Function.Injective m) : pstar m < 1 / 3 ∧ pstar2 m < 1 / Real.sqrt 3 := by
  let e := Tuple.sort m
  let a := m (e 0)
  let b := m (e 1)
  let c := m (e 2)
  have strict := (Tuple.monotone_sort m).strictMono_of_injective (inj.comp e.injective)
  have ab : a < b := strict (by decide : (0 : Fin 3) < 1)
  have bc : b < c := strict (by decide : (1 : Fin 3) < 2)
  have var (i) : 0 < 1 - m i ^ 2 := by nlinarith [lo i, hi i]
  let L := (1 - a ^ 2) * (c - b)
  let T := (1 - b ^ 2) * (c - a)
  let H := (1 - c ^ 2) * (b - a)
  have lp : 0 < L := mul_pos (var _) (sub_pos.mpr bc)
  have tp : 0 < T := mul_pos (var _) (sub_pos.mpr (ab.trans bc))
  have hp : 0 < H := mul_pos (var _) (sub_pos.mpr ab)
  have gap : L + H < T := by
    dsimp only [L, H, T]
    linarith only [mul_pos (mul_pos (sub_pos.mpr ab) (sub_pos.mpr bc)) (sub_pos.mpr (ab.trans bc))]
  constructor
  · change min (min (L / (L + T)) (H / (H + T))) (T / (T + max L H)) < 1 / 3
    apply (min_le_left _ _).trans_lt
    rcases le_total L H with g | g
    · exact (min_le_left _ _).trans_lt ((div_lt_iff₀ (by positivity : 0 < L + T)).mpr (by linarith))
    exact (min_le_right _ _).trans_lt ((div_lt_iff₀ (by positivity : 0 < H + T)).mpr (by linarith))
  let l := L / T
  let h := H / T
  let D := (1 + Real.sqrt 3) / 2
  let P := min (endpointOdds a b c l h) (endpointOdds c b a h l)
  have hl : 0 < l := div_pos lp tp
  have hh : 0 < h := div_pos hp tp
  have small : l + h < 1 := by
    unfold l h
    rw [← add_div, div_lt_iff₀ tp, one_mul]
    exact gap
  have rt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hd : 1 < D := by
    unfold D
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  have root : 2 * D * (D - 1) = 1 := by unfold D; nlinarith
  have el : T * l = L := mul_div_cancel₀ _ tp.ne'
  have eh : T * h = H := mul_div_cancel₀ _ tp.ne'
  have ceiling : P < D := by
    rcases le_total 0 b with hb | hb
    · exact odds_ceiling hl hh small hb bc tp rfl el eh hd root
    unfold P
    rw [min_comm, ← reflect_odds c, ← reflect_odds a]
    exact odds_ceiling hh hl (by linarith) (neg_nonneg.mpr hb) (neg_lt_neg ab) tp
      (by dsimp only [T]; ring) (by rw [eh]; dsimp only [H]; ring)
      (by rw [el]; dsimp only [L]; ring) hd root
  have pn : 0 ≤ P := le_min (endpointOdds_nonneg hl hh) (endpointOdds_nonneg hh hl)
  have eq : pstar2 m = P / (1 + P) := by
    have center : -loadingAxis m (e 1) = T := by
      simp only [e, loadingAxis, twoRunDirection, Equiv.symm_apply_apply]
      change -((1 - b ^ 2) * (a - c)) = T
      unfold T
      ring
    have left : loadingAxis m (e 0) = L := by simp [e, loadingAxis, twoRunDirection]; rfl
    have right : loadingAxis m (e 2) = H := by simp [e, loadingAxis, twoRunDirection]; rfl
    unfold pstar2
    dsimp only
    rw [show Tuple.sort m = e from rfl, center, left, right]
  rw [eq, div_lt_div_iff₀ (by positivity : 0 < 1 + P) (by positivity)]
  have rel : D * (Real.sqrt 3 - 1) = 1 := by unfold D; nlinarith
  linarith [mul_lt_mul_of_pos_right ceiling (by unfold D at hd; linarith : 0 < Real.sqrt 3 - 1)]

end PolicyIdentification.Hetero
