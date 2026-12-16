/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Coercivity
public import SpiralWave.CGL.Core.Modes.Decay

/-! # A lower bound for the phase weight up to the decay scale -/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Real LogRadius SpiralWave.CGL.Core

private theorem product_lower {Y P b q : ℝ} (hp : 0 ≤ P) (hy : 0 ≤ Y) (hb : |b| ≤ 1)
    (hq : 0 ≤ q) :
    0 ≤ ((3 + b ^ 2) * P - Y + |b| + q) * (|b| + Y + q) +
      (Y ^ 2 + b ^ 2 - q ^ 2 + (1 + b ^ 2) * (b ^ 2 * P ^ 2 - 2 * P * Y)) + q := by
  have hc : 0 ≤ 1 - b ^ 2 := by nlinarith [abs_nonneg b, sq_abs b]
  have he : 0 ≤ (1 - b ^ 2) * P * Y + (3 + b ^ 2) * P * (|b| + q) +
      (1 + b ^ 2) * b ^ 2 * P ^ 2 + 2 * |b| * q + 2 * b ^ 2 + q := by positivity
  linarith only [he, sq_abs b]

namespace IsRadialProfile

variable {β K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile β K F Φ)
include h

theorem weight_le (t : ℝ) : weight β F Φ t ≤ 1 :=
  (mul_le_of_le_one_left (scale_pos β Φ t).le (h.amp_le _)).trans (scale_le_one h t)

private theorem scale_left (hb : |β| ≤ 1) {t : ℝ} (ht : t ≤ 0) : 1 / 3 ≤ scale β Φ t := by
  have hφ := h.phase_bound (exp_pos t)
  have he : |Φ (exp t)| ≤ 1 := hφ.trans
    ((mul_le_of_le_one_left (sq_nonneg _) hb).trans
      (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr ht)))
  have hp : |β * Φ (exp t)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans he
  refine le_trans ?_ (exp_le_exp.mpr (abs_le.mp hp).1)
  rw [exp_neg, inv_eq_one_div]
  gcongr
  linarith [exp_one_lt_d9]

theorem weight_compare_left (hb : |β| ≤ 1) {t s : ℝ} (ht : t ≤ s) (hs : s ≤ 0) :
    weight β F Φ t ≤ 3 * weight β F Φ s := by
  have hl := mul_le_mul_of_nonneg_left (h.scale_left hb hs) (h.amp_pos s).le
  change amp F t * scale β Φ t ≤ 3 * (amp F s * scale β Φ s)
  linarith only [hl, h.amp_mono ht,
    mul_le_of_le_one_right (h.amp_pos t).le (scale_le_one h t)]

theorem weight_zero_lower (hb : |β| ≤ 1 / 128) :
    1 / 10 ^ 9 ≤ weight β F Φ 0 := by
  apply le_trans _ (mul_le_mul (h.amp_lower hb (show (-1 : ℝ) ≤ 0 by norm_num))
    (h.scale_left (by linarith) le_rfl) (by norm_num) (h.amp_pos _).le)
  norm_num

private theorem weight_mono (hb : |β| ≤ 1) :
    Monotone (fun t ↦ weight β F Φ t * amp F t ^ 2 * exp (|β| * t + |β * K| * exp t) *
      (|β| + momentum β F Φ t + |β * K| * exp t)) := by
  have hd (t : ℝ) :=
    let dq := (hasDerivAt_exp t).const_mul |β * K|
    (((h.weight_deriv t).fun_mul ((h.amp_deriv t).fun_pow 2)).fun_mul
      ((((hasDerivAt_id' t).const_mul |β|).fun_add dq).exp)).fun_mul
      (((h.momentum_deriv_log t).const_add |β|).fun_add dq)
  apply monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv]
  have he := product_lower (h.slope_nonneg t) (h.momentum_nonneg t) hb
    (show 0 ≤ |β * K| * exp t by positivity)
  rw [mul_pow |β * K|, sq_abs] at he
  have hw : 0 ≤ weight β F Φ t * amp F t ^ 2 * exp (|β| * t + |β * K| * exp t) :=
    mul_nonneg (mul_nonneg (h.weight_pos _).le (sq_nonneg _)) (exp_pos _).le
  have hf := mul_nonneg hw he
  rw [show drift β F Φ t = (1 + β ^ 2) * logSlope F t - momentum β F Φ t by
    unfold drift momentum; ring]
  norm_num only [mul_one, pow_one]
  linear_combination hf

theorem decay_scale (hβ : |β| ≤ 1 / 65536) (hb : 0 < |β|) :
    ∃ T : ℝ, 1 ≤ T ∧ |β * K| * exp T = 64 ∧ |β| * T ≤ 3 := by
  have hk := abs_pos.mpr (h.outgoing (abs_pos.mp hb)).ne
  have hn : |β * K| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
      (by linarith [h.wavenumber_small hβ hb])
  refine ⟨log 64 - log |β * K|, ?_, ?_, ?_⟩
  · have hl := log_nonpos hk.le hn
    have hu : 1 ≤ log 64 := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_d9])
    linarith
  · rw [exp_sub, exp_log hk, exp_log (by norm_num), mul_div_cancel₀ _ hk.ne']
  linarith only [h.phase_interval_bound (by linarith) (abs_pos.mp hb), hβ,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 64)) hb.le]

theorem weight_lower (hβ : |β| ≤ 1 / 65536) {t : ℝ} (ht : 0 ≤ t)
    (ht' : |β| * t ≤ 3) (hq : |β * K| * exp t ≤ 64) :
    |β| / 10 ^ 70 ≤ weight β F Φ t := by
  have hb : |β| ≤ 1 / 128 := by linarith
  have he := h.weight_mono (by linarith) ht
  have hl : 1 / 10 ^ 9 * (1 / 10 ^ 8) ^ 2 * 1 * |β| ≤
      weight β F Φ 0 * amp F 0 ^ 2 * exp (|β| * 0 + |β * K| * exp 0) *
        (|β| + momentum β F Φ 0 + |β * K| * exp 0) := by
    have := h.amp_pos 0
    have := h.weight_pos 0
    gcongr
    · exact h.weight_zero_lower hb
    · exact h.amp_lower hb (by norm_num)
    · apply one_le_exp
      positivity
    linarith only [h.momentum_nonneg 0, mul_nonneg (abs_nonneg (β * K)) (exp_pos 0).le]
  have hm : |β| + momentum β F Φ t + |β * K| * exp t ≤ 400 := by
    rcases le_total 6 t with h₆ | h₆
    · linarith only [hb, hq, h.momentum_upper hb h₆]
    have hw := h.twist_le_one (by linarith) (show |β| * t ≤ 1 / 16 by
      linarith [mul_le_mul_of_nonneg_left h₆ (abs_nonneg β)])
    have hu := mul_le_mul hb hw (abs_nonneg _) (by norm_num)
    rw [← abs_mul, abs_of_nonneg (h.twist_nonneg t)] at hu
    have hb' : β ^ 2 ≤ 1 := by nlinarith [sq_abs β, abs_nonneg β]
    unfold momentum
    linarith only [hb, hq, hu, mul_le_mul hb' (h.logSlope_le_four hβ t)
      (h.slope_nonneg t) zero_le_one]
  have hex : exp (|β| * t + |β * K| * exp t) ≤ 3 ^ 67 := by
    refine le_trans (exp_le_exp.mpr (show _ ≤ (67 : ℕ) * (1 : ℝ) by norm_num only; linarith only [ht', hq])) ?_
    rw [exp_natCast_mul]
    gcongr
    linarith [exp_one_lt_d9]
  have ht'' := (hl.trans he).trans (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ (h.amp_pos t).le (h.amp_le t)
      (n := 2)) (h.weight_pos _).le) hex (exp_pos _).le (by have := h.weight_pos t; positivity))
    hm (by have := h.momentum_nonneg t; positivity) (by have := h.weight_pos t; positivity))
  linarith only [ht'', h.weight_pos t]

end IsRadialProfile
end SpiralWave.CGL
