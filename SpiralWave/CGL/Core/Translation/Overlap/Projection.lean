/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Overlap.Approximation

/-! # The real projection of the oscillating pairing on the overlap -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open Complex
open scoped ComplexConjugate

def projection (β N : ℝ) : ℂ := exp (-(I * β * ((N : ℂ) - 400)))

def lowerPrimitive (β N t : ℝ) : ℝ := 9 / 10 * t - β ^ 2 * (2 * t - 400 - N) ^ 3 / 12

theorem lowerPrimitive_deriv (β N t : ℝ) :
    HasDerivAt (lowerPrimitive β N)
      (9 / 10 - (β * (2 * t - 400 - N)) ^ 2 / 2) t := by
  apply (((hasDerivAt_id' t).const_mul (9 / 10)).fun_sub
    (((((((hasDerivAt_id' t).const_mul 2).sub_const 400).sub_const N).fun_pow 3).const_mul
      (β ^ 2)).div_const 12)).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  ring

theorem lowerPrimitive_increment {β N : ℝ} (hN : 400 ≤ N) (hb : |β| * N ≤ 2) :
    (N - 400) / 5 ≤ lowerPrimitive β N N - lowerPrimitive β N 400 := by
  have he : |β| * (N - 400) ≤ 2 := by linarith only [hb, abs_nonneg β]
  have hu := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hN)) he 2
  rw [mul_pow, sq_abs] at hu
  unfold lowerPrimitive
  linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hN), hN]

theorem projection_norm (β N : ℝ) : ‖projection β N‖ = 1 := by
  simp [projection, norm_exp, mul_re, mul_im]

theorem projection_error (β N : ℝ) (x : ℂ) : |(projection β N * x).re| ≤ ‖x‖ := by
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul, projection_norm, one_mul]

private theorem phase_product (β N t : ℝ) :
    1 - (β * (2 * t - 400 - N)) ^ 2 / 2 ≤ (projection β N *
      ((oscillation β t * Vortex.orientation .transpose) *
        (oscillation β t * Vortex.orientation .primal))).re := by
  have he : (oscillation β t * Vortex.orientation .transpose) *
      (oscillation β t * Vortex.orientation .primal) = oscillation β t * oscillation β t := by
    simp only [Vortex.orientation]
    ring_nf
    rw [I_sq]
    ring
  rw [he, projection, oscillation, ← exp_add, ← exp_add]
  rw [show -(I * β * ((N : ℂ) - 400)) + (I * β * ((t : ℂ) - 400) + I * β * ((t : ℂ) - 400)) =
    I * ↑(β * (2 * t - 400 - N)) by push_cast; ring]
  simpa only [exp_re, mul_re, I_re, I_im, ofReal_im, ofReal_re, mul_im, zero_mul,
    one_mul, sub_zero, zero_add, Real.exp_zero] using
    Real.one_sub_sq_div_two_le_cos (x := β * (2 * t - 400 - N))

theorem projected_lower (β N t : ℝ) {z x : ℂ}
    (hz : ‖z - oscillation β t * Vortex.orientation .transpose‖ ≤ 1 / 100)
    (hx : ‖x - oscillation β t * Vortex.orientation .primal‖ ≤ 1 / 100) :
    9 / 10 - (β * (2 * t - 400 - N)) ^ 2 / 2 ≤ (projection β N * (z * x)).re := by
  let a := oscillation β t * Vortex.orientation .transpose
  let b := oscillation β t * Vortex.orientation .primal
  have ha : ‖a‖ = 1 := by simp [a, oscillation_norm, Vortex.orientation_norm]
  have hb : ‖b‖ = 1 := by simp [b, oscillation_norm, Vortex.orientation_norm]
  have hu : ‖x‖ ≤ 2 := by linarith only [hx, hb, norm_sub_norm_le x b]
  have he : ‖z * x - a * b‖ ≤ 1 / 10 := by
    rw [show z * x - a * b = (z - a) * x + a * (x - b) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, ha]
    linarith only [mul_le_mul hz hu (norm_nonneg _) (by norm_num), hx]
  have hc := (projection_error β N (z * x - a * b)).trans he
  rw [mul_sub, sub_re] at hc
  linarith only [(abs_le.mp hc).1, phase_product β N t]

end SpiralWave.CGL.Core.Translation
