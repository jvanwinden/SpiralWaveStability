/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.AmplitudeDecay

/-! # The drift of the radial weight beyond the decay scale -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.IsRadialProfile
open Real LogRadius

variable {β K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile β K F Φ)
include h

theorem logSlope_le_four (hβ : |β| ≤ 1 / 65536) (t : ℝ) : logSlope F t ≤ 4 := by
  rcases le_total t 6 with ht | ht
  · have hw (s : ℝ) (hs : s ≤ t) := h.twist_le_one (t := s) (by linarith)
      (by linarith [mul_le_mul_of_nonneg_left (hs.trans ht) (abs_nonneg β)])
    linarith [h.logSlope_le_two hw]
  have he : exp 6 ^ 2 * exp (-2 * 6) = 1 := by
    rw [sq, ← exp_add, ← exp_add, show (6 : ℝ) + 6 + -2 * 6 = 0 by norm_num, exp_zero]
  have hu := h.logSlope_decay hβ (show |β| * 6 ≤ 1 / 16 by linarith) ht
  have hc : exp (-2 * t) ≤ exp (-2 * 6) := exp_le_exp.mpr (by linarith)
  linarith only [hu, he, mul_le_mul_of_nonneg_left hc (sq_nonneg (exp 6))]

private theorem momentum_decrease (hβ : |β| ≤ 1 / 65536) {t : ℝ}
    (ht : 64 ≤ |β * K| * exp t)
    (hy : momentum β F Φ t ≤ |β * K| * exp t / 2) :
    deriv (momentum β F Φ) t ≤ -1 := by
  rw [(h.momentum_deriv_log t).deriv]
  have hp := h.slope_nonneg t
  have hm := h.momentum_nonneg t
  have hb : β ^ 2 ≤ 1 := by nlinarith [sq_abs β, abs_nonneg β]
  have he : (1 + β ^ 2) * (β ^ 2 * logSlope F t ^ 2 -
      2 * logSlope F t * momentum β F Φ t) ≤ 2 * (1 * 4 ^ 2) := by
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _
      (mul_nonneg (by positivity) hm)) (show 0 ≤ 1 + β ^ 2 by positivity)) ?_
    have := h.logSlope_le_four hβ t
    gcongr
    linarith
  have hs := pow_le_pow_left₀ hm hy 2
  rw [div_pow, mul_pow, sq_abs] at hs
  have hl := pow_le_pow_left₀ (by norm_num) ht 2
  rw [mul_pow, sq_abs] at hl
  linarith only [hs, hl, he, hb]

/-- Falling below this threshold would force the nonnegative momentum
to continue decreasing at a rate bounded away from zero. -/
theorem momentum_lower_far (hβ : |β| ≤ 1 / 65536) {t : ℝ} (ht : 64 ≤ |β * K| * exp t) :
    |β * K| * exp t / 2 ≤ momentum β F Φ t := by
  by_contra! hlt
  let B (s : ℝ) := |β * K| * exp s / 2
  let Y := momentum β F Φ
  have hd (s : ℝ) : DifferentiableAt ℝ Y s := (h.momentum_deriv_log s).differentiableAt
  have hb (s : ℝ) : HasDerivAt B (B s) s :=
    ((hasDerivAt_exp s).const_mul |β * K|).div_const 2
  have hh (s : ℝ) (hs : t ≤ s) : 64 ≤ |β * K| * exp s :=
    ht.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs) (abs_nonneg _))
  have hg (s : ℝ) (hs : t ≤ s) : Y s < B s := by
    refine sub_pos.mp (positive_of_deriv_pos_at_zero (f := fun s ↦ B s - Y s) hs
      (sub_pos.mpr hlt) (fun x _ ↦ ((hb x).fun_sub (hd x).hasDerivAt).continuousAt.continuousWithinAt)
      ?_)
    intro x hx hz
    rw [((hb x).fun_sub (hd x).hasDerivAt).deriv]
    have he : deriv Y x ≤ -1 := h.momentum_decrease hβ (hh x hx.1.le) (sub_eq_zero.mp hz).ge
    have := h.momentum_nonneg x
    change 0 ≤ Y x at this
    linarith
  let u := t + Y t + 1
  have hu : t < u := by
    have he : 0 ≤ Y t := h.momentum_nonneg t
    unfold u
    linarith
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope Y hu
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hd s).differentiableWithinAt)
  have he' : deriv Y s ≤ -1 := h.momentum_decrease hβ (hh s hs.1.le) (hg s hs.1.le).le
  rw [he, div_le_iff₀ (sub_pos.mpr hu)] at he'
  have hn : 0 ≤ Y u := h.momentum_nonneg u
  have hu' : u = t + Y t + 1 := rfl
  linarith

theorem drift_far (hβ : |β| ≤ 1 / 65536) {t : ℝ} (ht : 64 ≤ |β * K| * exp t) :
    drift β F Φ t ≤ -(|β * K| * exp t) / 3 := by
  have hb : β ^ 2 ≤ 1 := by nlinarith [sq_abs β, abs_nonneg β]
  have hp := mul_le_mul hb (h.logSlope_le_four hβ t) (h.slope_nonneg t) zero_le_one
  have hy := h.momentum_lower_far hβ ht
  unfold momentum at hy
  unfold drift
  linarith only [ht, hp, hy, h.logSlope_le_four hβ t]

end SpiralWave.CGL.IsRadialProfile
