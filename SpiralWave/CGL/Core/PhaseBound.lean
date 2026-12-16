/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.SmallTwist
public import SpiralWave.CGL.Core.Wavenumber

/-! # The angular change up to the decay scale

The imaginary part of the exterior exponent in the translation mode is
the signed twist. An upper bound for its product with the length of the
logarithmic interval is needed to prevent cancellation in the pairing.
-/

@[expose] public noncomputable section

namespace SpiralWave.CGL

open Real LogRadius

private theorem angle_inequality {b y p z : ℝ} (hb : 0 < b) (hp : 0 ≤ p) :
    0 ≤ 1 / (1 + (y / b) ^ 2) *
      ((y ^ 2 + b ^ 2 - b ^ 2 * z ^ 2 +
        (1 + b ^ 2) * (b ^ 2 * p ^ 2 - 2 * p * y)) / b) -
      b + b * z ^ 2 + (1 + b ^ 2) * p := by
  field_simp
  have h₁ := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1 + b ^ 2) hp) (sq_nonneg (y - b))
  have h₂ : 0 ≤ (1 + b ^ 2) * b ^ 3 * p ^ 2 := by positivity
  have h₃ : 0 ≤ b * z ^ 2 * y ^ 2 := by positivity
  linarith only [h₁, h₂, h₃]

private theorem small_log {b : ℝ} (hb : 0 < b) : -b * log b ≤ 1 / 8 + 6 * b := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 8 * b by positivity))
  rw [log_inv, log_mul (by norm_num) hb.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hb.le
  rw [mul_sub, mul_inv, mul_one, ← mul_assoc, mul_right_comm, mul_inv_cancel₀ hb.ne'] at h'
  linarith only [h', mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)) hb.le]

namespace IsRadialProfile

variable {β K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile β K F Φ)
include h

theorem amp_six (hβ : |β| ≤ 1 / 128) : 64 / 65 ≤ amp F 6 := by
  have he := h.early_deficit (by linarith) (show |β| * 6 ≤ 1 / 16 by linarith)
  have he₁ : exp 6 = exp 1 * exp 1 ^ 5 := by
    rw [← exp_natCast_mul, ← exp_add]
    norm_num
  rw [he₁, mul_pow, mul_assoc] at he
  have hle := le_of_mul_le_mul_left (show exp 1 ^ 2 * ((exp 1 ^ 5) ^ 2 *
      (1 - amp F 6 ^ 2)) ≤ exp 1 ^ 2 * 4 by rwa [mul_comm _ (4 : ℝ)]) (by positivity)
  have hbig : (2 ^ 5 : ℝ) ^ 2 ≤ (exp 1 ^ 5) ^ 2 := by
    gcongr
    linarith [exp_one_gt_d9]
  have hpos : 0 ≤ 1 - amp F 6 ^ 2 := by nlinarith [h.amp_pos 6, h.amp_le 6]
  nlinarith only [hle, mul_le_mul_of_nonneg_right hbig hpos, h.amp_pos 6]

private theorem angle_mono (hβ : 0 < |β|) :
    Monotone (fun t ↦ arctan (momentum β F Φ t / |β|) - |β| * t +
      |β| / 2 * (|K| * exp t) ^ 2 + (1 + β ^ 2) * log (amp F t)) := by
  have hd (t : ℝ) := (((((h.momentum_deriv_log t).div_const |β|).arctan).fun_sub
    ((hasDerivAt_id' t).const_mul |β|)).fun_add
    ((((hasDerivAt_exp t).const_mul |K|).fun_pow 2).const_mul (|β| / 2))).fun_add
    (((h.amp_deriv t).log (h.amp_pos t).ne').const_mul (1 + β ^ 2))
  refine monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt) ?_
  intro t
  rw [(hd t).deriv]
  have he := angle_inequality (y := momentum β F Φ t) (z := |K| * exp t) hβ (h.slope_nonneg t)
  rw [sq_abs, mul_pow |K|, sq_abs] at he
  norm_num [mul_div_cancel_left₀ _ (h.amp_pos t).ne']
  convert he using 1
  linear_combination |β| * exp t ^ 2 * sq_abs K

theorem phase_interval_bound (hβ : |β| ≤ 1 / 128) (hne : β ≠ 0) :
    |β| * (-log |β * K|) ≤ 2 := by
  have hb := abs_pos.mpr hne
  have hk := abs_pos.mpr (h.wavenumber_ne_zero hne)
  have hlog : -log (amp F 6) ≤ 1 / 64 := by
    rw [← log_inv]
    apply (log_le_sub_one_of_pos (inv_pos.mpr (h.amp_pos 6))).trans
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (h.amp_pos 6)]
    linarith [h.amp_six hβ]
  let T := -log |K|
  have ht : |β| * T ≤ 6 * |β| + π / 2 + |β| / 2 + 2 / 64 := by
    rcases le_total 6 T with hT | hT
    · have he := h.angle_mono hb hT
      have hex : |K| * exp T = 1 := by
        rw [show T = -log |K| from rfl, exp_neg, exp_log hk, mul_inv_cancel₀ hk.ne']
      simp only [hex, one_pow, mul_one] at he
      have h₁ := arctan_nonneg.mpr (div_nonneg (h.momentum_nonneg 6) hb.le)
      have h₂ := arctan_lt_pi_div_two (momentum β F Φ T / |β|)
      have h₃ := log_nonpos (h.amp_pos T).le (h.amp_le T)
      have h₄ : 1 + β ^ 2 ≤ 2 := by nlinarith [sq_abs β, abs_nonneg β]
      linarith only [he, h₁, h₂, mul_nonpos_of_nonneg_of_nonpos
        (by positivity : 0 ≤ 1 + β ^ 2) h₃,
        mul_le_mul h₄ hlog (neg_nonneg.mpr (log_nonpos (h.amp_pos 6).le (h.amp_le 6)))
          (by norm_num),
        mul_nonneg (by positivity : 0 ≤ |β| / 2) (sq_nonneg (|K| * exp 6))]
    linarith only [mul_le_mul_of_nonneg_left hT hb.le, hb, pi_pos]
  unfold T at ht
  rw [abs_mul, log_mul hb.ne' hk.ne']
  linarith only [ht, hβ, small_log hb, pi_lt_d2]

end IsRadialProfile
end SpiralWave.CGL
