/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Energy

/-! # The translation slopes of the limiting vortex -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open Complex
open scoped ComplexConjugate
open LogRadius

namespace Vortex
variable {K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile 0 K F Φ)

def radialSlope (F : ℝ → ℝ) (t : ℝ) := deriv (logSlope F) t / logSlope F t - 1

def height (F : ℝ → ℝ) (t : ℝ) := amp F t / Real.exp t

include h

theorem twist_zero (t : ℝ) : twist Φ t = 0 := by
  have hw := h.twist_le t
  simpa using hw

theorem slope_pos (t : ℝ) : 0 < logSlope F t := by
  refine (h.slope_nonneg t).lt_of_ne fun hz ↦ ?_
  have hm : IsLocalMin (logSlope F) t :=
    Filter.Eventually.of_forall fun s ↦ hz.ge.trans (h.slope_nonneg s)
  have he := hm.deriv_eq_zero
  have h₁ := (h.slope_deriv t).deriv
  rw [potential, twist_zero h, ← hz, he] at h₁
  have h₂ := nonneg_at_tangency (show t - 1 < t by linarith) (fun u _ ↦ h.slope_nonneg u)
    hz.symm (fun s _ ↦ (h.slope_deriv s).continuousAt.continuousWithinAt)
    (fun _ _ hp ↦ hp) he (h.slope_second t)
  rw [← hz] at h₂
  linarith only [h₁, h₂]

theorem radialSlope_deriv (t : ℝ) :
    HasDerivAt (radialSlope F) (1 + 2 * Real.exp t ^ 2 * amp F t ^ 2 - 2 / logSlope F t -
      2 * logSlope F t * radialSlope F t - radialSlope F t ^ 2) t := by
  have hp := slope_pos h t
  refine (((h.slope_second t).fun_div (h.slope_deriv t).differentiableAt.hasDerivAt
    hp.ne').sub_const 1).congr_deriv ?_
  unfold radialSlope
  rw [twist_zero h]
  field_simp
  have he := (h.slope_deriv t).deriv
  rw [potential, twist_zero h] at he
  linear_combination -2 * logSlope F t * he

theorem height_pos (t : ℝ) : 0 < height F t := div_pos (h.amp_pos _) (Real.exp_pos _)

theorem height_deriv (t : ℝ) :
    HasDerivAt (height F) ((logSlope F t - 1) * height F t) t := by
  apply ((h.amp_deriv t).fun_div (Real.hasDerivAt_exp t) (Real.exp_pos t).ne').congr_deriv
  unfold height
  field_simp

end Vortex
end SpiralWave.CGL.Core.Translation
