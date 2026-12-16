/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Basic

/-! # The degree-one radial CGL equations -/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Filter Function Set
open scoped ContDiff Topology

/-- A degree-one field with amplitude `F` and radial phase `Φ`.
The origin is assigned value zero. -/
def profile (F Φ : ℝ → ℝ) (x : ℝ^2) : ℝ^2 :=
  (F ‖x‖ / ‖x‖) • rotate (Φ ‖x‖) x

/-- The polar equations, multiplied by powers of the radius to remove
denominators. The phase is fixed by its value at the origin. -/
structure IsRadialProfile (β K : ℝ) (F Φ : ℝ → ℝ) : Prop where
  amplitude : ContDiff ℝ ∞ F
  phase : ContDiff ℝ ∞ Φ
  center : ContDiffAt ℝ ∞ (profile F Φ) 0
  zero : F 0 = 0
  gauge : Φ 0 = 0
  pos : ∀ r > 0, 0 < F r
  monotone : MonotoneOn F (Ici 0)
  radial : ∀ r > 0, r ^ 2 * deriv (deriv F) r + r * deriv F r - F r +
    r ^ 2 * (1 - F r ^ 2 - deriv Φ r ^ 2) * F r = 0
  angular : ∀ r > 0, r * F r * deriv (deriv Φ) r +
    (F r + 2 * r * deriv F r) * deriv Φ r + β * r * (1 - K ^ 2 - F r ^ 2) * F r = 0
  amplitude_limit : Tendsto F atTop (𝓝 (Real.sqrt (1 - K ^ 2)))
  phase_limit : Tendsto (deriv Φ) atTop (𝓝 K)

namespace IsRadialProfile
variable {β K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile β K F Φ)
include h

theorem bound (r : ℝ) (hr : 0 < r) : F r ^ 2 ≤ 1 - K ^ 2 := by
  have he : F r ≤ Real.sqrt (1 - K ^ 2) := ge_of_tendsto h.amplitude_limit
    ((eventually_ge_atTop r).mono fun _ hs ↦ h.monotone hr.le (hr.le.trans hs) hs)
  have hk := Real.sqrt_pos.mp ((h.pos r hr).trans_le he)
  exact (pow_le_pow_left₀ (h.pos _ hr).le he 2).trans_eq (Real.sq_sqrt hk.le)

theorem slope {r : ℝ} (hr : 0 < r) : 0 ≤ deriv F r := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hr)]
  exact h.monotone.derivWithin_nonneg

theorem smooth : ContDiff ℝ ∞ (profile F Φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · exact hx ▸ h.center
  have hn : ContDiffAt ℝ ∞ (fun x : ℝ^2 ↦ ‖x‖) x := contDiffAt_id.norm ℝ hx
  refine ((h.amplitude.contDiffAt.comp x hn).div hn (norm_ne_zero_iff.mpr hx)).smul ?_
  have hφ : ContDiffAt ℝ ∞ (fun x : ℝ^2 ↦ Φ ‖x‖) x := h.phase.contDiffAt.comp x hn
  have hR : ContDiff ℝ ∞ rotationCLM := by
    rw [funext rotationCLM_cos_sin]
    fun_prop
  exact (hR.contDiffAt.comp x hφ).clm_apply contDiffAt_id

theorem flux_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ s * F s ^ 2 * deriv Φ s)
      (β * r * F r ^ 2 * (F r ^ 2 - (1 - K ^ 2))) r := by
  have hf := (h.amplitude.differentiable (by simp) r).hasDerivAt
  have hd : ContDiff ℝ ∞ (deriv Φ) := h.phase.deriv'
  have hq := (hd.differentiable (by simp) r).hasDerivAt
  apply (((hasDerivAt_id' r).fun_mul (hf.fun_pow 2)).fun_mul hq).congr_deriv
  norm_num
  linear_combination F r * h.angular r hr

/-- The flux has a fixed sign, including when the twist vanishes. -/
theorem phase_sign {r : ℝ} (hr : 0 < r) : β * deriv Φ r ≤ 0 := by
  let G (s : ℝ) := β * (s * F s ^ 2 * deriv Φ s)
  have hc : Continuous G :=
    continuous_const.mul ((continuous_id'.mul (h.amplitude.continuous.pow 2)).mul
      (h.phase.continuous_deriv (by simp)))
  have hm : AntitoneOn G (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuousOn ?_ ?_ <;> rw [interior_Ici]
    · exact fun _ hs ↦ ((h.flux_deriv hs).const_mul β).differentiableAt.differentiableWithinAt
    intro s hs
    change 0 < s at hs
    rw [show deriv G s = _ from ((h.flux_deriv hs).const_mul β).deriv]
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ β ^ 2 * s * F s ^ 2 by positivity)
      (sub_nonpos.mpr (h.bound s hs))
    linarith
  have he := hm (show 0 ∈ Ici (0 : ℝ) from le_rfl) hr.le hr.le
  apply nonpos_of_mul_nonpos_right _ (show 0 < r * F r ^ 2 from
    mul_pos hr (sq_pos_of_pos (h.pos r hr)))
  simpa [G, mul_assoc, mul_comm, mul_left_comm] using he

theorem wavenumber_sign : β * K ≤ 0 :=
  le_of_tendsto (h.phase_limit.const_mul β)
    ((eventually_gt_atTop 0).mono fun _ hr ↦ h.phase_sign hr)

end IsRadialProfile
end SpiralWave.CGL
