/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Drift

/-! # Lower bounds for the scalar radial operators -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.IsRadialProfile
open Real LogRadius

variable {β K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile β K F Φ)
include h

theorem amp_lower (hβ : |β| ≤ 1 / 128) {t : ℝ} (ht : -1 ≤ t) :
    1 / 10 ^ 8 ≤ amp F t := by
  have hd (s : ℝ) : HasDerivAt (fun u ↦ log (amp F u)) (logSlope F s) s := by
    simpa only [mul_div_cancel_left₀ _ (h.amp_pos s).ne'] using
      (h.amp_deriv s).log (h.amp_pos s).ne'
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun u ↦ log (amp F u)) (logSlope F)
    (show (-1 : ℝ) < 6 by norm_num) (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hd s)
  have hu : logSlope F s ≤ 2 := h.logSlope_le_two fun x hx ↦ h.twist_le_one
    (by linarith) (by linarith [mul_le_mul_of_nonneg_left (hx.trans hs.2.le) (abs_nonneg β)])
  have he' : amp F 6 / amp F (-1) ≤ exp 14 := by
    rw [← log_le_iff_le_exp (div_pos (h.amp_pos _) (h.amp_pos _)),
      log_div (h.amp_pos _).ne' (h.amp_pos _).ne']
    linarith
  have hb : exp 14 ≤ 3 ^ 14 := by
    rw [show (14 : ℝ) = 14 * 1 by norm_num, show (14 : ℝ) * 1 = (14 : ℕ) * (1 : ℝ) by norm_num,
      exp_natCast_mul]
    gcongr
    linarith [exp_one_lt_d9]
  apply le_trans _ (h.amp_mono ht)
  linarith only [h.amp_six hβ, (div_le_iff₀ (h.amp_pos _)).mp (he'.trans hb)]

theorem drift_bound (hβ : |β| ≤ 1 / 65536) (t : ℝ) :
    |drift β F Φ t| ≤ 8 * (1 + |β * K| * exp t) := by
  have hu : β * twist Φ t ≤ 4 * (1 + |β * K| * exp t) := by
    rw [← abs_of_nonneg (h.twist_nonneg t), abs_mul]
    rcases le_total 6 t with ht | ht
    · exact h.twist_upper (by linarith) ht
    have hw := h.twist_le_one (by linarith) (show |β| * t ≤ 1 / 16 by
      linarith [mul_le_mul_of_nonneg_left ht (abs_nonneg β)])
    linarith only [mul_le_mul hβ hw (abs_nonneg _) (by norm_num),
      mul_nonneg (abs_nonneg (β * K)) (exp_pos t).le]
  rw [drift, abs_le]
  constructor <;> linarith only [hu, h.twist_nonneg t, h.slope_nonneg t,
    h.logSlope_le_four hβ t, mul_nonneg (abs_nonneg (β * K)) (exp_pos t).le]

theorem drift_coercive (hβ : |β| ≤ 1 / 65536) (t : ℝ) :
    let q := |β * K| * exp t
    q ^ 2 / 2 - 100000 ≤ -q - 2 * q * drift β F Φ t := by
  dsimp only
  have hq : 0 ≤ |β * K| * exp t := by positivity
  rcases le_total 64 (|β * K| * exp t) with ht | ht
  · linarith only [mul_le_mul_of_nonneg_left (h.drift_far hβ ht) hq,
      mul_le_mul_of_nonneg_left ht hq, hq]
  have hg : drift β F Φ t ≤ 4 := (sub_le_self _ (h.twist_nonneg t)).trans
    (h.logSlope_le_four hβ t)
  linarith only [ht, mul_le_mul_of_nonneg_left hg hq, pow_le_pow_left₀ hq ht 2]

/-- Add a small fixed fraction of the expanded phase potential to the
amplitude mass. Near the origin the former supplies the missing gap. -/
theorem amplitude_coercive (hβ : |β| ≤ 1 / 65536) (t : ℝ) :
    (1 + exp t) ^ 2 / 10 ^ 19 ≤ 2 * exp t ^ 2 * amp F t ^ 2 +
      (deriv (drift β F Φ) t + drift β F Φ t ^ 2) / 10 ^ 18 := by
  have hv : 1 - 2 * exp t ^ 2 ≤ deriv (drift β F Φ) t + drift β F Φ t ^ 2 := by
    rw [(h.drift_deriv t).deriv, potential]
    have hb : β ^ 2 ≤ 1 := by nlinarith [sq_abs β, abs_nonneg β]
    have hw : 0 ≤ (1 + β ^ 2) * (twist Φ t ^ 2 + exp t ^ 2 * amp F t ^ 2) := by positivity
    linarith only [hw, mul_le_mul_of_nonneg_right hb (sq_nonneg (exp t)),
      mul_nonneg (sq_nonneg (β * K)) (sq_nonneg (exp t))]
  rcases le_total t (-1) with ht | ht
  · have he : exp t ≤ 1 / 2 := by
      refine (exp_le_exp.mpr ht).trans ?_
      rw [exp_neg, inv_eq_one_div]
      gcongr
      linarith [exp_one_gt_d9]
    linarith only [hv, he, pow_le_pow_left₀ (exp_pos t).le he 2,
      mul_nonneg (sq_nonneg (exp t)) (sq_nonneg (amp F t))]
  have hl := pow_le_pow_left₀ (by norm_num) (h.amp_lower (by linarith) ht) 2
  linarith only [hv, mul_le_mul_of_nonneg_left hl (sq_nonneg (exp t)), sq_nonneg (1 - exp t), sq_nonneg (exp t)]

end SpiralWave.CGL.IsRadialProfile
