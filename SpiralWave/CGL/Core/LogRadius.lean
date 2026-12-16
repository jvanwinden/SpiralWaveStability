/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Bounds

/-! # The profile in logarithmic radius

Here `t = log r`. The two slopes are the logarithmic derivative of the
amplitude and the negative derivative of the phase with respect to `t`.
The formulas also apply to negative twist, with the original signed β.
-/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Real
open scoped ContDiff

namespace LogRadius

def amp (F : ℝ → ℝ) (t : ℝ) := F (exp t)

def logSlope (F : ℝ → ℝ) (t : ℝ) := exp t * deriv F (exp t) / amp F t

def twist (Φ : ℝ → ℝ) (t : ℝ) := -(exp t * deriv Φ (exp t))

def potential (F Φ : ℝ → ℝ) (t : ℝ) :=
  1 + twist Φ t ^ 2 - exp t ^ 2 * (1 - amp F t ^ 2)

def weight (β : ℝ) (F Φ : ℝ → ℝ) (t : ℝ) :=
  amp F t * exp (β * Φ (exp t))

def drift (β : ℝ) (F Φ : ℝ → ℝ) (t : ℝ) :=
  logSlope F t - β * twist Φ t

def momentum (β : ℝ) (F Φ : ℝ → ℝ) (t : ℝ) :=
  β * twist Φ t + β ^ 2 * logSlope F t

end LogRadius

open LogRadius

namespace IsRadialProfile

variable {β K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile β K F Φ)
include h

theorem amp_pos (t : ℝ) : 0 < amp F t := h.pos _ (exp_pos t)

theorem amp_le (t : ℝ) : amp F t ≤ 1 :=
  (h.segment _).le_one (Set.right_mem_Ioc.mpr (exp_pos t))

theorem amp_mono : Monotone (amp F) :=
  fun _ _ hle ↦ h.monotone (exp_pos _).le (exp_pos _).le (exp_le_exp.mpr hle)

theorem slope_nonneg (t : ℝ) : 0 ≤ logSlope F t :=
  div_nonneg (mul_nonneg (exp_pos _).le (h.slope (exp_pos t))) (h.amp_pos t).le

theorem twist_nonneg (t : ℝ) : 0 ≤ β * twist Φ t := by
  rw [twist, mul_neg, mul_left_comm, neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (h.phase_sign (exp_pos t))

theorem twist_le (t : ℝ) : |twist Φ t| ≤ |β| * exp t ^ 2 :=
  (h.segment _).twist_bound (Set.right_mem_Ioc.mpr (exp_pos t))

theorem momentum_nonneg (t : ℝ) : 0 ≤ momentum β F Φ t :=
  add_nonneg (h.twist_nonneg t) (mul_nonneg (sq_nonneg β) (h.slope_nonneg t))

theorem weight_pos (t : ℝ) : 0 < weight β F Φ t := mul_pos (h.amp_pos t) (exp_pos _)

theorem amp_deriv (t : ℝ) :
    HasDerivAt (amp F) (amp F t * logSlope F t) t := by
  have hd := (h.amplitude.differentiable (by simp) _).hasDerivAt.comp (h := exp) t
    (hasDerivAt_exp t)
  rw [logSlope, mul_div_cancel₀ _ (h.amp_pos t).ne', mul_comm]
  exact hd

theorem slope_deriv (t : ℝ) :
    HasDerivAt (logSlope F) (potential F Φ t - logSlope F t ^ 2) t := by
  have he := (h.segment (exp t)).radial _ (Set.right_mem_Ioc.mpr (exp_pos t))
  have hd := he.comp (h := exp) t (hasDerivAt_exp t)
  apply (hd.div (h.amp_deriv t) (h.amp_pos t).ne').congr_deriv
  rw [div_mul_cancel₀ _ (exp_pos t).ne']
  have hn := (h.amp_pos t).ne'
  simp only [Function.comp_apply, logSlope, potential, twist, amp] at hn ⊢
  field_simp

theorem twist_deriv (t : ℝ) :
    HasDerivAt (twist Φ) (β * exp t ^ 2 * (1 - K ^ 2 - amp F t ^ 2) -
      2 * logSlope F t * twist Φ t) t := by
  have hd : ContDiff ℝ ∞ (deriv Φ) := h.phase.deriv'
  have he := (hasDerivAt_exp t).fun_mul
    ((hd.differentiable (by simp) _).hasDerivAt.comp (h := exp) t (hasDerivAt_exp t))
  apply he.fun_neg.congr_deriv
  have hn := (h.amp_pos t).ne'
  simp only [Function.comp_apply, logSlope, twist, amp] at hn ⊢
  field_simp
  linear_combination -h.angular _ (exp_pos t)

theorem weight_deriv (t : ℝ) :
    HasDerivAt (weight β F Φ) (weight β F Φ t * drift β F Φ t) t := by
  have hd := ((h.phase.differentiable (by simp) _).hasDerivAt.comp (h := exp) t
    (hasDerivAt_exp t)).const_mul β
  apply ((h.amp_deriv t).fun_mul hd.exp).congr_deriv
  simp only [weight, drift, twist, Function.comp_apply]
  ring

theorem drift_deriv (t : ℝ) :
    HasDerivAt (drift β F Φ) ((1 + β ^ 2) * potential F Φ t - β ^ 2 +
      (β * K) ^ 2 * exp t ^ 2 - drift β F Φ t ^ 2) t := by
  apply ((h.slope_deriv t).fun_sub ((h.twist_deriv t).const_mul β)).congr_deriv
  unfold potential drift
  ring

theorem momentum_deriv_log (t : ℝ) :
    HasDerivAt (momentum β F Φ) (momentum β F Φ t ^ 2 + β ^ 2 -
      (β * K) ^ 2 * exp t ^ 2 + (1 + β ^ 2) * (β ^ 2 * logSlope F t ^ 2 -
        2 * logSlope F t * momentum β F Φ t)) t := by
  apply (((h.twist_deriv t).const_mul β).fun_add
    ((h.slope_deriv t).const_mul (β ^ 2))).congr_deriv
  unfold momentum potential
  ring

theorem flux_deriv_log (t : ℝ) :
    HasDerivAt (fun s ↦ amp F s ^ 2 * momentum β F Φ s)
      (β ^ 2 * amp F t ^ 2 *
        (1 + twist Φ t ^ 2 + logSlope F t ^ 2 - K ^ 2 * exp t ^ 2)) t := by
  apply (((h.amp_deriv t).fun_pow 2).fun_mul (h.momentum_deriv_log t)).congr_deriv
  norm_num [momentum]
  ring

end IsRadialProfile
end SpiralWave.CGL
