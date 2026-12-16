/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.PhaseBound

/-! # Global bounds for the angular momentum and phase gradient -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.IsRadialProfile
open Real LogRadius

variable {β K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile β K F Φ)
include h

theorem momentum_upper (hβ : |β| ≤ 1 / 128) {t : ℝ} (ht : 6 ≤ t) :
    momentum β F Φ t ≤ 4 * (1 + |β * K| * exp t) := by
  have hf := (h.amp_six hβ).trans (h.amp_mono ht)
  have hc : 2 * (1 + β ^ 2) ≤ amp F t ^ 2 * 4 := by
    nlinarith [sq_abs β, abs_nonneg β]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (h.amp_pos t))
  rw [← mul_assoc]
  exact (h.flux_upper t).trans (mul_le_mul_of_nonneg_right hc (by positivity))

theorem twist_upper (hβ : |β| ≤ 1 / 128) {t : ℝ} (ht : 6 ≤ t) :
    |β| * |twist Φ t| ≤ 4 * (1 + |β * K| * exp t) := by
  rw [← abs_mul, abs_of_nonneg (h.twist_nonneg t)]
  exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg β) (h.slope_nonneg t))).trans
    (h.momentum_upper hβ ht)

omit h in
theorem exp_scale {b : ℝ} (hb : 0 < b) :
    1 ≤ 1024 * b ^ 2 * exp (1 / 16 / b) := by
  let t := 1 / 16 / b
  have he : (t / 2) ^ 2 ≤ exp t := by
    have hu : t / 2 ≤ exp (t / 2) := by linarith [add_one_le_exp (t / 2)]
    have hs := pow_le_pow_left₀ (by unfold t; positivity) hu 2
    rwa [sq (exp _), ← exp_add, add_halves] at hs
  have hc : 1024 * b ^ 2 * (t / 2) ^ 2 = 1 := by
    unfold t
    field_simp
    ring
  exact hc.ge.trans (mul_le_mul_of_nonneg_left he (by positivity))

theorem wavenumber_quadratic (hβ : |β| ≤ 1 / 65536) (hb : 0 < |β|) :
    |K| ≤ 6144 * β ^ 2 := by
  have he := h.wavenumber_exp_bound (by linarith) (abs_pos.mp hb)
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at he
  apply le_of_mul_le_mul_right _ (exp_pos (1 / 16 / |β|))
  have hl := exp_scale hb
  rw [sq_abs] at hl
  linarith only [he, hl, exp_one_lt_d9]

theorem wavenumber_small (hβ : |β| ≤ 1 / 65536) (hb : 0 < |β|) : 4 * |K| ≤ |β| := by
  nlinarith only [h.wavenumber_quadratic hβ hb, sq_abs β, hβ, hb]

theorem twist_over_radius (hβ : |β| ≤ 1 / 65536) (t : ℝ) :
    |twist Φ t| ≤ 4097 * |β| * exp t := by
  rcases (abs_nonneg β).eq_or_lt with hz | hb
  · simpa only [← hz, zero_mul, mul_zero] using h.twist_le t
  rcases le_total t 0 with ht | ht
  · have he := exp_le_one_iff.mpr ht
    refine (h.twist_le t).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hb.le he).trans (by linarith)) (exp_pos t).le
  rcases le_total (|β| * t) (1 / 16) with hs | hs
  · refine (h.twist_early hb (by linarith) ht hs).trans ?_
    rw [mul_comm (4097 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp t]) hb.le
  have h₆ : 6 ≤ t := le_of_mul_le_mul_left (by linarith) hb
  have hscale : 1 ≤ 1024 * |β| ^ 2 * exp t := by
    refine (exp_scale hb).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    rw [div_le_iff₀ hb, mul_comm]
    exact hs
  apply le_of_mul_le_mul_left _ hb
  have he := h.twist_upper (by linarith) h₆
  rw [abs_mul] at he
  linarith only [he, hscale, mul_le_mul_of_nonneg_right (h.wavenumber_small hβ hb)
    (mul_nonneg hb.le (exp_pos t).le)]

theorem twist_quarter (hβ : |β| ≤ 1 / 65536) (t : ℝ) :
    |twist Φ t| ≤ exp t / 4 := by
  linarith only [h.twist_over_radius hβ t, mul_le_mul_of_nonneg_right hβ (exp_pos t).le,
    exp_pos t]

end SpiralWave.CGL.IsRadialProfile
