/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.LogRadius
public import SpiralWave.General.Calculus.Riccati

/-! # The angular momentum and sign of the selected wavenumber -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.IsRadialProfile
open Filter Real Set LogRadius
open scoped ContDiff Topology

variable {β K : ℝ} {F Φ : ℝ → ℝ}

private theorem flux_riccati (h : IsRadialProfile β K F Φ) (t : ℝ) :
    (amp F t ^ 2 * momentum β F Φ t) ^ 2 ≤ (1 + β ^ 2) *
      (deriv (fun s ↦ amp F s ^ 2 * momentum β F Φ s) t + (|β * K| * exp t) ^ 2) := by
  have hf : amp F t ^ 2 ≤ 1 := by nlinarith [h.amp_pos t, h.amp_le t]
  have hm : momentum β F Φ t ^ 2 ≤
      (1 + β ^ 2) * (β ^ 2 * (twist Φ t ^ 2 + logSlope F t ^ 2)) := by
    unfold momentum
    linear_combination β ^ 2 * sq_nonneg (logSlope F t - β * twist Φ t)
  rw [(h.flux_deriv_log t).deriv, mul_pow |β * K|, sq_abs]
  calc
    _ ≤ amp F t ^ 2 * momentum β F Φ t ^ 2 := by
      rw [mul_pow, sq (amp F t ^ 2)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hf) (sq_nonneg _)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg (β * K * exp t)),
        sq_nonneg (β * amp F t)]

theorem flux_upper (h : IsRadialProfile β K F Φ) (t : ℝ) :
    amp F t ^ 2 * momentum β F Φ t ≤ 2 * (1 + β ^ 2) * (1 + |β * K| * exp t) :=
  riccati_exponential_bound (G := fun s ↦ amp F s ^ 2 * momentum β F Φ s)
    (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _)
    (fun s ↦ (h.flux_deriv_log s).differentiableAt) h.flux_riccati t

theorem wavenumber_ne_zero (h : IsRadialProfile β K F Φ) (hβ : β ≠ 0) : K ≠ 0 := by
  rintro rfl
  let G (t : ℝ) := amp F t ^ 2 * momentum β F Φ t
  have hm : StrictMono G := by
    apply strictMono_of_deriv_pos
    intro t
    have := h.amp_pos t
    rw [show deriv G t = _ from (h.flux_deriv_log t).deriv]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero]
    positivity
  apply not_global_riccati (G := G) (a := 0) (C := 1 + β ^ 2) (by positivity) _
    (fun t _ ↦ (h.flux_deriv_log t).differentiableAt)
  · intro t _
    simpa [G] using h.flux_riccati t
  intro t _
  exact lt_of_le_of_lt (mul_nonneg (sq_nonneg _) (h.momentum_nonneg (t - 1)))
    (hm (sub_lt_self t zero_lt_one))

theorem outgoing (h : IsRadialProfile β K F Φ) (hβ : β ≠ 0) : β * K < 0 :=
  lt_of_le_of_ne h.wavenumber_sign (mul_ne_zero hβ (h.wavenumber_ne_zero hβ))

private theorem constant_on_ray {f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ r > 0, HasDerivAt f 0 r) {r : ℝ} (hr : 0 < r) : f r = f 0 := by
  obtain ⟨s, _, hs⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hr hc.continuousOn
    (fun _ hs ↦ hd _ hs.1)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hs.symm).resolve_right (sub_ne_zero.mpr hr.ne'))

theorem phase_at_zero_twist (h : IsRadialProfile 0 K F Φ) {r : ℝ} (hr : 0 < r) :
    deriv Φ r = 0 := by
  have hc : Continuous (fun s ↦ s * F s ^ 2 * deriv Φ s) :=
    (continuous_id'.mul (h.amplitude.continuous.pow 2)).mul
      (h.phase.continuous_deriv (by simp))
  have he := constant_on_ray hc (fun _ hs ↦ by simpa using h.flux_deriv hs) hr
  simp only [zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hr.ne' (pow_ne_zero _ (h.pos _ hr).ne'))

theorem zero_twist (h : IsRadialProfile 0 K F Φ) : K = 0 ∧ ∀ r ≥ 0, Φ r = 0 := by
  constructor
  · exact tendsto_nhds_unique h.phase_limit
      (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono
        fun _ hr ↦ (h.phase_at_zero_twist hr).symm))
  intro r hr
  rcases hr.eq_or_lt with he | hp
  · exact he ▸ h.gauge
  rw [constant_on_ray h.phase.continuous _ hp, h.gauge]
  intro s hs
  rw [← h.phase_at_zero_twist hs]
  exact (h.phase.differentiable (by simp) s).hasDerivAt

end SpiralWave.CGL.IsRadialProfile
