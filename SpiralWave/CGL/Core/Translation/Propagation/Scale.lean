/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Exterior.Coefficients

/-! # The two decay radii and the integrated error on the overlap -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate
open Filter Set
open scoped Topology

variable {β K t : ℝ} {ν : ℂ} {F Φ : ℝ → ℝ} {X : ℝ → State} {side : Side}

/-- Logarithm of the decay radius, including the spectral shift. -/
def cutoff (β K : ℝ) (ν : ℂ) : ℝ := -log (√((β * K) ^ 2 + ‖ν‖))

def shiftMass (β K : ℝ) (ν : ℂ) (t : ℝ) : ℝ := ((β * K) ^ 2 + ‖ν‖) * exp t ^ 2

def cost (β K : ℝ) (ν : ℂ) (t : ℝ) : ℝ := errorScale β t + shiftMass β K ν t

def integrated (β t : ℝ) : ℝ := 10 ^ 12 * (β ^ 2 * t - 2 * exp (-t / 2))

def costIntegral (β K : ℝ) (ν : ℂ) (t : ℝ) := integrated β t + shiftMass β K ν t / 2

theorem shiftMass_nonneg (β K : ℝ) (ν : ℂ) (t : ℝ) : 0 ≤ shiftMass β K ν t := by
  unfold shiftMass
  positivity

theorem shiftMass_eq (β K : ℝ) (ν : ℂ) (t : ℝ) :
    shiftMass β K ν t = decayScale β K t ^ 2 + ‖ν‖ * exp t ^ 2 := by
  rw [shiftMass, decayScale, mul_pow |β * K|, sq_abs, add_mul]

theorem cost_pos (β K : ℝ) (ν : ℂ) (t : ℝ) : 0 < cost β K ν t :=
  add_pos_of_pos_of_nonneg (errorScale_pos _ _) (shiftMass_nonneg _ _ _ _)

theorem shiftMass_deriv (β K : ℝ) (ν : ℂ) (t : ℝ) :
    HasDerivAt (shiftMass β K ν) (2 * shiftMass β K ν t) t := by
  apply (((hasDerivAt_exp t).fun_pow 2).const_mul ((β * K) ^ 2 + ‖ν‖)).congr_deriv
  simp [shiftMass, sq]
  ring

private theorem errorScale_deriv (β t : ℝ) :
    HasDerivAt (errorScale β) (-(10 ^ 12 / 2) * exp (-t / 2)) t := by
  apply (((((hasDerivAt_id' t).fun_neg.div_const 2).exp).add_const (β ^ 2)).const_mul
    ((10 : ℝ) ^ 12)).congr_deriv
  ring

theorem cost_deriv (β K : ℝ) (ν : ℂ) (t : ℝ) :
    ∃ d ≤ 2 * cost β K ν t, HasDerivAt (cost β K ν) d t := by
  refine ⟨_, ?_, (errorScale_deriv β t).fun_add (shiftMass_deriv β K ν t)⟩
  unfold cost errorScale
  linarith only [sq_nonneg β, exp_pos (-t / 2)]

theorem integrated_deriv (β t : ℝ) : HasDerivAt (integrated β) (errorScale β t) t := by
  apply ((((hasDerivAt_id' t).const_mul (β ^ 2)).fun_sub
    ((((hasDerivAt_id' t).fun_neg.div_const 2).exp).const_mul 2)).const_mul
      ((10 : ℝ) ^ 12)).congr_deriv
  unfold errorScale
  ring

theorem costIntegral_deriv (β K : ℝ) (ν : ℂ) (t : ℝ) :
    HasDerivAt (costIntegral β K ν) (cost β K ν t) t := by
  apply ((integrated_deriv β t).fun_add ((shiftMass_deriv β K ν t).div_const 2)).congr_deriv
  unfold cost
  ring

theorem shiftMass_cutoff (hk : β * K ≠ 0) (ν : ℂ) (t : ℝ) :
    shiftMass β K ν t = exp (2 * (t - cutoff β K ν)) := by
  have hp := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hk) (norm_nonneg ν)
  rw [cutoff, sub_neg_eq_add, two_mul, exp_add, exp_add, exp_log (sqrt_pos_of_pos hp), shiftMass]
  linear_combination -(exp t ^ 2) * sq_sqrt hp.le

theorem cutoff_zero (β K : ℝ) : cutoff β K 0 = -log |β * K| := by
  rw [cutoff, norm_zero, add_zero, sqrt_sq_eq_abs]

theorem cutoff_le (hk : β * K ≠ 0) (ν : ℂ) : cutoff β K ν ≤ cutoff β K 0 := by
  rw [cutoff_zero, cutoff, neg_le_neg_iff]
  apply log_le_log (abs_pos.mpr hk)
  exact (sqrt_sq_eq_abs _).ge.trans (sqrt_le_sqrt (le_add_of_nonneg_right (norm_nonneg _)))

theorem far_decay (hk : β * K ≠ 0) (ht : cutoff β K 0 + 1 ≤ t) : 2 ≤ decayScale β K t := by
  rw [cutoff_zero] at ht
  have ha := exp_le_exp.mpr (show 1 ≤ log |β * K| + t by linarith)
  rw [exp_add, exp_log (abs_pos.mpr hk)] at ha
  exact le_trans (by linarith [exp_one_gt_d9] : 2 ≤ exp 1) ha

theorem exp_neg_hundred : exp (-100) ≤ 1 / 10 ^ 30 := by
  have he : (2 : ℝ) ^ 100 ≤ exp 100 := by
    have hu := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : 2 ≤ exp 1) 100
    rw [← exp_natCast_mul] at hu
    norm_num at hu ⊢
    exact hu
  rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith only [he]

private theorem scale_decay (ht : 400 ≤ t) : exp (-t / 2) ≤ 1 / 10 ^ 60 := by
  have hh := pow_le_pow_left₀ (exp_pos _).le exp_neg_hundred 2
  rw [sq (exp _), ← exp_add] at hh
  exact (exp_le_exp.mpr (by linarith : -t / 2 ≤ -100 + -100)).trans (hh.trans (by norm_num))

theorem integrated_lower (ht : 400 ≤ t) (β : ℝ) :
    -(1 / 10 ^ 25) ≤ integrated β t := by
  unfold integrated
  linarith only [scale_decay ht, mul_nonneg (sq_nonneg β) (by linarith : 0 ≤ t)]

theorem integrated_upper (h : IsRadialProfile β K F Φ) (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 40)
    (ht : t ≤ cutoff β K 0 + 1) : integrated β t ≤ 1 / 10 ^ 25 := by
  rw [cutoff_zero] at ht
  have hh : |β| * t ≤ 3 := by
    linarith only [mul_le_mul_of_nonneg_left ht hb.le, h.phase_interval_bound (by linarith)
      (abs_pos.mp hb), hs]
  have hu := mul_le_mul_of_nonneg_left hh hb.le
  rw [← mul_assoc, ← sq, sq_abs] at hu
  unfold integrated
  linarith only [hu, hs, exp_pos (-t / 2)]

theorem shiftMass_small (hk : β * K ≠ 0) (hu : t ≤ cutoff β K ν - 50) :
    shiftMass β K ν t ≤ 1 / 10 ^ 30 := by
  rw [shiftMass_cutoff hk]
  exact (exp_le_exp.mpr (by linarith : 2 * (t - cutoff β K ν) ≤ -100)).trans exp_neg_hundred

theorem cost_small (hk : β * K ≠ 0) (hs : |β| ≤ 1 / 10 ^ 40)
    (ht : 400 ≤ t) (hu : t ≤ cutoff β K ν - 50) : cost β K ν t ≤ 1 / 10 ^ 25 := by
  have hv := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hv
  unfold cost errorScale
  linarith only [hv, shiftMass_small hk hu, scale_decay ht]

end SpiralWave.CGL.Core.Translation
