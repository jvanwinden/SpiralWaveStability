/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Radial
public import SpiralWave.CGL.Core.Segment

/-! # Bounds for the amplitude and phase on finite radial intervals -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.IsRadialProfile
open Set
open scoped ContDiff

variable {β K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile β K F Φ)
include h

theorem segment (R : ℝ) : RadialSegment β (1 - K ^ 2) F
    (fun s ↦ s * deriv F s) (fun s ↦ -(s * deriv Φ s)) R := by
  have hd : ContDiff ℝ ∞ (deriv F) := h.amplitude.deriv'
  have hc := h.phase.continuous_deriv (by simp)
  refine ⟨sub_le_self _ (sq_nonneg _), h.amplitude.continuous.continuousOn,
    (continuous_id'.mul hd.continuous).continuousOn, (continuous_id'.mul hc).neg.continuousOn,
    h.zero, fun _ hr ↦ h.pos _ hr.1, fun _ hr ↦ mul_nonneg hr.1.le (h.slope hr.1),
    fun _ hr ↦ h.bound _ hr.1, ?_, ?_, ?_⟩
  · intro r hr
    rw [mul_div_cancel_left₀ _ hr.1.ne']
    exact (h.amplitude.differentiable (by simp) r).hasDerivAt
  · intro r hr
    apply ((hasDerivAt_id' r).fun_mul (hd.differentiable (by simp) r).hasDerivAt).congr_deriv
    rw [eq_div_iff hr.1.ne']
    linear_combination h.radial r hr.1
  · intro r hr
    convert (h.flux_deriv hr.1).fun_neg using 1
    · ext
      ring
    · ring

theorem twist_bound {r : ℝ} (hr : 0 < r) : |deriv Φ r| ≤ |β| * r := by
  have he := (h.segment r).twist_bound (right_mem_Ioc.mpr hr)
  rw [abs_neg, abs_mul, abs_of_pos hr, sq, ← mul_assoc, mul_comm |β|, mul_assoc] at he
  exact le_of_mul_le_mul_left he hr

theorem phase_bound {r : ℝ} (hr : 0 < r) : |Φ r| ≤ |β| * r ^ 2 := by
  obtain ⟨s, ⟨hs, hsr⟩, he⟩ := exists_deriv_eq_slope Φ hr h.phase.continuous.continuousOn
    (h.phase.differentiable (by simp)).differentiableOn
  rw [h.gauge, sub_zero, sub_zero, eq_div_iff hr.ne'] at he
  rw [← he, abs_mul, abs_of_pos hr, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((h.twist_bound hs).trans (mul_le_mul_of_nonneg_left hsr.le (abs_nonneg _))) hr.le

theorem amplitude_deficit {R : ℝ} (hR : 0 < R) :
    R ^ 2 * (1 - F R ^ 2 - (β * R) ^ 2) ≤ 12 :=
  (h.segment R).amplitude_deficit (right_mem_Ioc.mpr hR)

end SpiralWave.CGL.IsRadialProfile
