/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Modes.Classification
public import SpiralWave.CGL.Core.Modes.Weighted
public import SpiralWave.CGL.Core.Wavenumber

/-! # Decay of the weighted variables in the core growth class -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core
open Filter Real
open scoped Topology

variable {β K : ℝ} {F Φ : ℝ → ℝ} {x y : ℝ → ℂ}

theorem scale_pos (β : ℝ) (Φ : ℝ → ℝ) (t : ℝ) : 0 < scale β Φ t := exp_pos _

theorem scale_le_one (h : IsRadialProfile β K F Φ) (t : ℝ) : scale β Φ t ≤ 1 := by
  obtain ⟨s, hs, hd⟩ := exists_deriv_eq_slope Φ (exp_pos t) h.phase.continuous.continuousOn
    (h.phase.differentiable (by simp)).differentiableOn
  rw [h.gauge, sub_zero, sub_zero, eq_div_iff (exp_pos t).ne'] at hd
  rw [scale, exp_le_one_iff, ← hd, ← mul_assoc]
  exact mul_nonpos_of_nonpos_of_nonneg (h.phase_sign hs.1) (exp_pos _).le

private theorem scale_decay (h : IsRadialProfile β K F Φ) (hb : β ≠ 0) :
    Tendsto (fun t ↦ exp t * (scale β Φ t * exp (|β * K| / 4 * exp t))) atTop (𝓝 0) := by
  have hk := h.outgoing hb
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((h.phase_limit.const_mul β).eventually (gt_mem_nhds (show β * K < β * K / 2 by linarith)))
  let B := β * Φ R - β * K / 2 * R
  have hd : Tendsto (fun r : ℝ ↦ r * exp (-(|β * K| / 4) * r) * exp B) atTop (𝓝 0) := by
    have hu := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (|β * K| / 4)
      (by have := abs_pos.mpr hk.ne; positivity)
    simpa using hu.mul_const (exp B)
  refine squeeze_zero' (.of_forall fun t ↦ by have := scale_pos β Φ t; positivity)
    ?_ (hd.comp tendsto_exp_atTop)
  filter_upwards [tendsto_exp_atTop.eventually (eventually_gt_atTop R)] with t ht
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope Φ ht h.phase.continuous.continuousOn
    (h.phase.differentiable (by simp)).differentiableOn
  have hl := hR s hs.1.le
  rw [he, ← mul_div_assoc, div_lt_iff₀ (sub_pos.mpr ht)] at hl
  simp only [Function.comp_apply, scale, mul_assoc, ← exp_add, abs_of_neg hk]
  apply exp_le_exp.mpr
  unfold B
  linarith

theorem weighted_norm (β : ℝ) (Φ : ℝ → ℝ) (x : ℝ → ℂ) (t : ℝ) :
    ‖weighted β Φ x t‖ = scale β Φ t * ‖x t‖ := by
  rw [weighted, norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos (scale_pos _ _ _)]

private theorem weighted_bound (hg : Growth (|β * K| / 4) x y) (Φ : ℝ → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖weighted β Φ x t‖ + ‖sheared β Φ x y t‖ ≤
      B * (scale β Φ t * exp (|β * K| / 4 * exp t)) := by
  obtain ⟨C, hc⟩ := hg
  refine ⟨(1 + |β|) * |C|, by positivity, fun t ↦ ?_⟩
  have hs := scale_pos β Φ t
  have hu := norm_sub_le (weighted β Φ y t) ((β : ℂ) * weighted β Φ x t)
  rw [norm_mul, Complex.norm_real, norm_eq_abs, weighted_norm, weighted_norm] at hu
  rw [sheared, weighted_norm]
  have he := (hc t).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos _).le)
  linarith only [hu, mul_le_mul_of_nonneg_left he
    (show 0 ≤ (1 + |β|) * scale β Φ t by positivity),
    show 0 ≤ |β| * scale β Φ t * ‖y t‖ by positivity]

theorem weighted_left (h : IsRadialProfile β K F Φ) (hg : Growth (|β * K| / 4) x y) :
    ∃ B : ℝ, ∀ t ≤ 0, ‖weighted β Φ x t‖ + ‖sheared β Φ x y t‖ ≤ B := by
  obtain ⟨B, hb, he⟩ := weighted_bound hg Φ
  refine ⟨B * exp (|β * K| / 4), fun t ht ↦ (he t).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (exp_pos _).le (scale_le_one h t)).trans
      (exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr ht)))) hb

theorem weighted_decay (h : IsRadialProfile β K F Φ) (hb : β ≠ 0)
    (hg : Growth (|β * K| / 4) x y) :
    Tendsto (fun t ↦ exp t * (‖weighted β Φ x t‖ + ‖sheared β Φ x y t‖)) atTop (𝓝 0) := by
  obtain ⟨B, _, he⟩ := weighted_bound hg Φ
  have hd := (scale_decay h hb).const_mul B
  rw [mul_zero] at hd
  refine squeeze_zero (fun _ ↦ by positivity) (fun t ↦ ?_) hd
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (he t) (exp_pos _).le

theorem weighted_eq_zero {x : ℝ → ℂ} (hx : weighted β Φ x = 0) : x = 0 := by
  funext t
  exact (mul_eq_zero.mp (congrFun hx t)).resolve_left
    (Complex.ofReal_ne_zero.mpr (scale_pos _ _ t).ne')

@[simp] theorem weighted_zero (β : ℝ) (Φ : ℝ → ℝ) : weighted β Φ 0 = 0 := by
  funext t
  simp [weighted]

@[simp] theorem sheared_zero (β : ℝ) (Φ : ℝ → ℝ) : sheared β Φ 0 0 = 0 := by
  funext t
  simp [sheared]

end SpiralWave.CGL.Core
