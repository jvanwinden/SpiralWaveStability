/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Wavenumber
public import SpiralWave.General.Calculus.RadialComparison

/-! # Comparison of the CGL amplitude with the untwisted vortex -/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Filter Set
open scoped ContDiff Topology

private theorem compare_amplitudes {f g a b : ℝ → ℝ} {x R : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ef : ∀ r > 0, r ^ 2 * deriv (deriv f) r + r * deriv f r - f r +
      r ^ 2 * (a r - f r ^ 2) * f r = 0)
    (eg : ∀ r > 0, r ^ 2 * deriv (deriv g) r + r * deriv g r - g r +
      r ^ 2 * (b r - g r ^ 2) * g r = 0)
    (hp : ∀ r > 0, 0 < g r) (ha : ∀ r ∈ Ioo 0 R, a r ≤ b r)
    (h₀ : f 0 ≤ g 0) (hR : f R ≤ g R) (hx : x ∈ Icc 0 R) : f x ≤ g x := by
  refine radial_comparison hf hg (fun _ hr ↦ hp _ hr.1) h₀ hR ?_ hx
  intro r hr hlt
  have hgr := hp r hr.1
  have hfr := hgr.trans hlt
  have hdiff := sub_pos.mpr (pow_lt_pow_left₀ hlt hgr.le (by decide : 2 ≠ 0))
  apply pos_of_mul_pos_right _ hr.1.le
  rw [radialWronskian_deriv hf hg]
  calc
    _ = r ^ 2 * f r * g r * ((b r - a r) + (f r ^ 2 - g r ^ 2)) := by
      linear_combination g r * ef r hr.1 - f r * eg r hr.1
    _ > 0 := mul_pos (mul_pos (mul_pos (sq_pos_of_pos hr.1) hfr) hgr)
      (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (ha r hr)) hdiff)

namespace IsRadialProfile

variable {β K : ℝ} {F Φ V Ψ : ℝ → ℝ}

private theorem amplitude_equation (h : IsRadialProfile β K F Φ) (r : ℝ) (hr : 0 < r) :
    r ^ 2 * deriv (deriv F) r + r * deriv F r - F r +
      r ^ 2 * (1 - deriv Φ r ^ 2 - F r ^ 2) * F r = 0 := by
  rw [sub_right_comm]
  exact h.radial r hr

/-- Above the vortex, the Wronskian would be strictly increasing.
At infinity, the twisted amplitude has a strictly smaller limit. -/
theorem le_vortex (h : IsRadialProfile β K F Φ) (hV : IsRadialProfile 0 0 V Ψ)
    (hβ : β ≠ 0) {x : ℝ} (hx : 0 ≤ x) : F x ≤ V x := by
  have hlim : Real.sqrt (1 - K ^ 2) < Real.sqrt (1 - (0 : ℝ) ^ 2) := by
    have hk := sq_pos_of_ne_zero (h.wavenumber_ne_zero hβ)
    rw [zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one, Real.sqrt_lt' zero_lt_one]
    linarith
  obtain ⟨R, hxR, hR⟩ := ((eventually_ge_atTop x).and
    (h.amplitude_limit.eventually_lt hV.amplitude_limit hlim)).exists
  refine compare_amplitudes (h.amplitude.of_le (by simp)) (hV.amplitude.of_le (by simp))
    (a := fun r ↦ 1 - deriv Φ r ^ 2) (b := fun r ↦ 1 - deriv Ψ r ^ 2)
    h.amplitude_equation hV.amplitude_equation hV.pos ?_
    (by rw [h.zero, hV.zero]) hR.le ⟨hx, hxR⟩
  intro r hr
  rw [hV.phase_at_zero_twist hr.1]
  nlinarith

private theorem scaled_vortex_equation (hV : IsRadialProfile 0 0 V Ψ)
    {d : ℝ} (hd : 0 < d) (r : ℝ) (hr : 0 < r) :
    let G := fun s ↦ d * V (d * s)
    r ^ 2 * deriv (deriv G) r + r * deriv G r - G r + r ^ 2 * (d ^ 2 - G r ^ 2) * G r = 0 := by
  have h₁ : deriv (fun s ↦ d * V (d * s)) = fun s ↦ d * (d * deriv V (d * s)) := by
    funext s
    rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  have h₂ := hV.amplitude_equation (d * r) (mul_pos hd hr)
  rw [hV.phase_at_zero_twist (mul_pos hd hr)] at h₂
  dsimp only
  rw [h₁, deriv_const_mul_field, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  linear_combination d * h₂

/-- A rescaled vortex is a lower comparison on any disk where the twist
is small enough to absorb both the phase gradient and the boundary error. -/
theorem scaled_vortex_le (h : IsRadialProfile β K F Φ) (hV : IsRadialProfile 0 0 V Ψ)
    {d R x : ℝ} (hd : 0 < d) (hR : 0 < R)
    (hsmall : 12 < R ^ 2 * (1 - d ^ 2 - (β * R) ^ 2)) (hx : x ∈ Icc 0 R) :
    d * V (d * x) ≤ F x := by
  have hscale : d ^ 2 < 1 - (β * R) ^ 2 := by
    have := pos_of_mul_pos_right (lt_trans (by norm_num) hsmall) (sq_nonneg R)
    linarith
  have hboundary : d < F R := by
    apply (sq_lt_sq₀ hd.le (h.pos _ hR).le).mp
    apply lt_of_mul_lt_mul_left _ (sq_nonneg R)
    linarith only [h.amplitude_deficit hR, hsmall]
  have hV₁ : V (d * R) ≤ 1 := by nlinarith [hV.bound _ (mul_pos hd hR)]
  have hV₂ : ContDiff ℝ 2 V := hV.amplitude.of_le (by simp)
  refine compare_amplitudes (f := fun s ↦ d * V (d * s)) (a := fun _ ↦ d ^ 2)
    (b := fun s ↦ 1 - deriv Φ s ^ 2) (by fun_prop)
    (h.amplitude.of_le (by simp)) (hV.scaled_vortex_equation hd) h.amplitude_equation
    h.pos ?_ (by simp [h.zero, hV.zero])
    ((mul_le_of_le_one_right hd.le hV₁).trans hboundary.le) hx
  intro r hr
  apply hscale.le.trans
  apply sub_le_sub_left
  rw [sq_le_sq, abs_mul, abs_of_pos hR]
  exact (h.twist_bound hr.1).trans (mul_le_mul_of_nonneg_left hr.2.le (abs_nonneg _))

end IsRadialProfile
end SpiralWave.CGL
