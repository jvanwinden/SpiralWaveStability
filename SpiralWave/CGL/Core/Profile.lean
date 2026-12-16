/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Radial
public import SpiralWave.General.Geometry.PolarLaplacian

/-! # From the radial equations to the rotating PDE on the whole plane -/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Filter Function
open scoped ContDiff Laplacian Topology

variable {β K : ℝ} {F Φ : ℝ → ℝ}

theorem profile_rotate (F Φ : ℝ → ℝ) (θ : ℝ) (x : ℝ^2) :
    profile F Φ (rotate θ x) = rotate θ (profile F Φ x) := by
  simp only [profile, norm_rotate, map_smul, ← rotate_add, add_comm θ]

namespace IsRadialProfile
variable (h : IsRadialProfile β K F Φ)
include h

theorem polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    profile F Φ (polarPoint r θ) = F r • CGL.radial (Φ r + θ) := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    simp [profile, polarPoint, h.zero]
  rw [profile, norm_polarPoint, abs_of_pos hp, rotate_polarPoint, add_comm θ,
    smul_polarPoint, div_mul_cancel₀ _ hp.ne']
  ext i
  fin_cases i <;> simp [polarPoint, CGL.radial]

theorem angular_deriv {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    deriv (fun t ↦ profile F Φ (polarPoint r t)) θ = F r • tangent (Φ r + θ) := by
  rw [funext (h.polar hr)]
  simpa only [one_smul, comp_def] using
    (((radial_deriv _).scomp θ ((hasDerivAt_id' θ).const_add (Φ r))).fun_const_smul (F r)).deriv

theorem aderiv_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    aderiv (profile F Φ) (polarPoint r θ) = F r • tangent (Φ r + θ) :=
  (polar_angle_deriv (h.smooth.differentiable (by simp)) r θ).symm.trans (h.angular_deriv hr θ)

private theorem angular_second {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    deriv (deriv (fun t ↦ profile F Φ (polarPoint r t))) θ =
      -(F r • CGL.radial (Φ r + θ)) := by
  rw [funext (h.angular_deriv hr)]
  simpa only [one_smul, comp_def, smul_neg] using
    (((tangent_deriv _).scomp θ ((hasDerivAt_id' θ).const_add (Φ r))).fun_const_smul (F r)).deriv

theorem radius_deriv {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    deriv (fun s ↦ profile F Φ (polarPoint s θ)) r =
      F r • deriv Φ r • tangent (Φ r + θ) + deriv F r • CGL.radial (Φ r + θ) := by
  have he : (fun s ↦ profile F Φ (polarPoint s θ)) =ᶠ[𝓝 r]
      fun s ↦ F s • CGL.radial (Φ s + θ) := by
    filter_upwards [lt_mem_nhds hr] with s hs using h.polar hs.le θ
  rw [he.deriv.eq_of_nhds]
  have hφ := (h.phase.differentiable (by simp) r).hasDerivAt.add_const θ
  exact ((h.amplitude.differentiable (by simp) r).hasDerivAt.fun_smul
    ((radial_deriv _).scomp r hφ)).deriv

private theorem radius_second {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    deriv (deriv (fun s ↦ profile F Φ (polarPoint s θ))) r =
      (deriv (deriv F) r - F r * deriv Φ r ^ 2) • CGL.radial (Φ r + θ) +
        (2 * deriv F r * deriv Φ r + F r * deriv (deriv Φ) r) • tangent (Φ r + θ) := by
  have he : deriv (fun s ↦ profile F Φ (polarPoint s θ)) =ᶠ[𝓝 r]
      fun s ↦ F s • deriv Φ s • tangent (Φ s + θ) + deriv F s • CGL.radial (Φ s + θ) := by
    filter_upwards [lt_mem_nhds hr] with s hs using h.radius_deriv hs θ
  rw [he.deriv.eq_of_nhds]
  have hφ := (h.phase.differentiable (by simp) r).hasDerivAt.add_const θ
  have hF := (h.amplitude.differentiable (by simp) r).hasDerivAt
  have hdF : ContDiff ℝ ∞ (deriv F) := h.amplitude.deriv'
  have hdΦ : ContDiff ℝ ∞ (deriv Φ) := h.phase.deriv'
  have ht := (hdΦ.differentiable (by simp) r).hasDerivAt.fun_smul
    ((tangent_deriv _).scomp r hφ)
  have hu := (hdF.differentiable (by simp) r).hasDerivAt.fun_smul
    ((radial_deriv _).scomp r hφ)
  exact ((hF.fun_smul ht).fun_add hu).deriv.trans (by simp only [comp_apply]; module)

private theorem laplacian_center : Δ (profile F Φ) 0 = 0 := by
  have hu : ContDiff ℝ 2 (profile F Φ) := h.smooth.of_le (by simp)
  have he : (fun x ↦ profile F Φ (rotate Real.pi x)) =
      rotationCLM Real.pi ∘ profile F Φ := funext (profile_rotate _ _ _)
  have hl := laplacian_comp_rotate hu Real.pi 0
  rw [he, map_zero, hu.contDiffAt.laplacian_CLM_comp_left, comp_apply, rotationCLM_apply] at hl
  have hn (x : ℝ^2) : rotate Real.pi x = -x := by
    ext i
    fin_cases i <;> simp
  rw [hn] at hl
  ext i
  exact neg_eq_self.mp (congrArg (fun v : ℝ^2 ↦ v i) hl)

theorem pde (x : ℝ^2) :
    cgl_D (Δ (profile F Φ) x) + frequency β K • aderiv (profile F Φ) x +
      cgl_f β (profile F Φ x) = 0 := by
  obtain ⟨r, hr, θ, rfl⟩ := exists_polarPoint x
  rcases hr.eq_or_lt with he | hp
  · subst r
    have hz : polarPoint 0 θ = 0 := by ext i; fin_cases i <;> simp [polarPoint]
    rw [hz, h.laplacian_center]
    have hz' : (!₂[0, 0] : ℝ^2) = 0 := by ext i; fin_cases i <;> simp
    simp [profile, aderiv, cgl_f, hz']
  apply (smul_right_injective (ℝ^2) (pow_ne_zero 2 hp.ne'))
  dsimp only
  rw [smul_zero, cgl_D, LinearMap.id_apply, smul_add, smul_add,
    polar_laplacian (h.smooth.of_le (by simp)), h.angular_second hp.le,
    h.radius_deriv hp, h.radius_second hp, h.aderiv_polar hp.le, h.polar hp.le,
    reaction]
  simp only [norm_smul, radial_norm, mul_one, Real.norm_eq_abs, sq_abs, map_smul,
    frequency, tangent]
  calc
    _ = (r ^ 2 * deriv (deriv F) r + r * deriv F r - F r +
          r ^ 2 * (1 - F r ^ 2 - deriv Φ r ^ 2) * F r) • CGL.radial (Φ r + θ) +
        r • (r * F r * deriv (deriv Φ) r + (F r + 2 * r * deriv F r) * deriv Φ r +
          β * r * (1 - K ^ 2 - F r ^ 2) * F r) • angularDirection (CGL.radial (Φ r + θ)) := by
      module
    _ = 0 := by simp only [h.radial r hp, h.angular r hp, zero_smul, smul_zero, add_zero]

/-- Both angular errors have the scalar amplitude error as their norm. -/
theorem spiral :
    IsSmoothSpiral (cgl_f β) cgl_D (frequency β K) 1 (profile F Φ) K (wave K) := by
  refine ⟨h.smooth, h.pde, wave_periodic K, Φ, h.phase.of_le (by simp), h.phase_limit, ?_⟩
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), Metric.tendsto_nhds.mp h.amplitude_limit ε hε]
    with r hr hF
  intro θ
  simp only [Pi.zero_apply, dist_zero_left, Int.cast_one, one_mul, one_smul]
  change ‖(profile F Φ (polarPoint r θ) - wave K (Φ r + θ),
    aderiv (profile F Φ) (polarPoint r θ) - deriv (wave K) (Φ r + θ))‖ < ε
  simpa only [Prod.norm_def, h.polar hr, h.aderiv_polar hr, wave_deriv, wave, ← sub_smul,
    norm_smul, radial_norm, tangent_norm, mul_one, max_self, dist_eq_norm] using hF

end IsRadialProfile
end SpiralWave.CGL
