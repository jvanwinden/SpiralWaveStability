/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Rotation.Integrated

/-! # Bounds for the rotation mode at either end of the line -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Rotation
open Real LogRadius Filter
open scoped InnerProductSpace Topology

variable {β K : ℝ} {F Φ : ℝ → ℝ} {A C : ℝ → ℂ} {L : Filter ℝ}

private theorem weight_decay (h : IsRadialProfile β K F Φ) (hb : 0 < |β|) :
    Tendsto (fun t ↦ exp t * weight β F Φ t) atTop (𝓝 0) := by
  let x (t : ℝ) : ℂ := ↑(amp F t)
  have hg : Growth (|β * K| / 4) 0 x := by
    refine ⟨1, fun t ↦ ?_⟩
    simp only [x, Pi.zero_apply, norm_zero, zero_add, Complex.norm_real, norm_eq_abs,
      abs_of_pos (h.amp_pos t), one_mul]
    exact (h.amp_le _).trans (one_le_exp (by positivity))
  apply (weighted_decay h (abs_pos.mp hb) hg).congr'
  filter_upwards with t
  rw [weighted_zero, Pi.zero_apply, norm_zero, zero_add, sheared, weighted_zero,
    Pi.zero_apply, mul_zero, sub_zero, weighted_norm, show x t = _ from rfl, Complex.norm_real,
    norm_eq_abs, abs_of_pos (h.amp_pos _), weight, scale, mul_comm (exp (β * Φ _))]

private theorem envelope_limit (hl : L = atTop ∨ L = atBot) : Tendsto envelope L (𝓝 0) := by
  rcases hl with rfl | rfl
  · have he : Tendsto (fun t : ℝ ↦ -t / 2) atTop atBot :=
      tendsto_neg_atTop_atBot.atBot_div_const (by norm_num)
    exact squeeze_zero (fun t ↦ (envelope_pos t).le) (fun _ ↦ min_le_right _ _)
      (tendsto_exp_atBot.comp he)
  exact squeeze_zero (fun t ↦ (envelope_pos t).le) (fun _ ↦ min_le_left _ _) tendsto_exp_atBot

theorem endpoint_limits (h : IsRadialProfile β K F Φ) (hb : 0 < |β|)
    (hl : L = atTop ∨ L = atBot) (hleft : ∃ B, ∀ t ≤ 0, ‖A t‖ + ‖C t‖ ≤ B)
    (hright : Tendsto (fun t ↦ exp t * (‖A t‖ + ‖C t‖)) atTop (𝓝 0)) :
    ∃ B > 0, (∀ᶠ t in L, (1 + exp t) * (‖A t‖ + ‖C t‖) ≤ B) ∧
      Tendsto (fun t ↦ exp t * ‖C t‖) L (𝓝 0) ∧
      Tendsto (fun t ↦ exp t * weight β F Φ t) L (𝓝 0) := by
  rcases hl with rfl | rfl
  · refine ⟨2, by norm_num, ?_, ?_, weight_decay h hb⟩
    · filter_upwards [hright.eventually (gt_mem_nhds zero_lt_one),
        eventually_ge_atTop 0] with t ht ht'
      linarith only [ht, mul_le_mul_of_nonneg_right (one_le_exp ht')
        (add_nonneg (norm_nonneg (A t)) (norm_nonneg (C t)))]
    exact squeeze_zero (fun _ ↦ by positivity) (fun _ ↦
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (exp_pos _).le) hright
  obtain ⟨B, hB⟩ := hleft
  refine ⟨2 * |B| + 1, by positivity, ?_, ?_, ?_⟩
  · filter_upwards [eventually_le_atBot 0] with t ht
    linarith only [mul_le_mul (exp_le_one_iff.mpr ht) (hB t ht) (by positivity) zero_le_one,
      hB t ht, le_abs_self B]
  · have he := tendsto_exp_atBot.mul_const B
    rw [zero_mul] at he
    refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_ he
    filter_upwards [eventually_le_atBot 0] with t ht
    exact mul_le_mul_of_nonneg_left (by linarith [hB t ht, norm_nonneg (A t)]) (exp_pos _).le
  exact squeeze_zero (fun t ↦ mul_nonneg (exp_pos _).le (h.weight_pos t).le)
    (fun t ↦ mul_le_of_le_one_right (exp_pos _).le (h.weight_le t)) tendsto_exp_atBot

theorem remainder_zero (hl : L = atTop ∨ L = atBot) {B : ℝ}
    (hu : ∀ᶠ t in L, (1 + exp t) * (‖A t‖ + ‖C t‖) ≤ B)
    (hc : Tendsto (fun t ↦ exp t * ‖C t‖) L (𝓝 0)) :
    Tendsto (remainder β K C) L (𝓝 0) := by
  have he : Tendsto (fun t ↦ envelope t * ‖C t‖) L (𝓝 0) := by
    have ht := (envelope_limit hl).mul_const B
    rw [zero_mul] at ht
    refine squeeze_zero' (.of_forall fun t ↦ mul_nonneg (envelope_pos t).le (norm_nonneg _)) ?_ ht
    filter_upwards [hu] with t ht
    apply mul_le_mul_of_nonneg_left _ (envelope_pos _).le
    linarith only [ht, norm_nonneg (A t), mul_nonneg (exp_pos t).le
      (add_nonneg (norm_nonneg (A t)) (norm_nonneg (C t)))]
  have hs := ((he.pow 2).add ((hc.const_mul |β * K|).pow 2)).const_mul (10 ^ 105 * |β| ^ 6)
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hs
  apply hs.congr'
  filter_upwards with t
  unfold remainder
  ring

theorem forcing_zero (h : IsRadialProfile β K F Φ)
    (hc : Tendsto (fun t ↦ exp t * ‖C t‖) L (𝓝 0))
    (hg : Tendsto (fun t ↦ exp t * weight β F Φ t) L (𝓝 0)) (z : ℂ) :
    Tendsto (fun t ↦ 10 ^ 34 * |β| ^ 2 * (exp t ^ 2 * weight β F Φ t * ⟪z, C t⟫_ℝ))
      L (𝓝 0) := by
  have he := ((hg.mul hc).mul_const ‖z‖).const_mul (10 ^ 34 * |β| ^ 2)
  rw [mul_zero, zero_mul, mul_zero] at he
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) he
  have hn := h.weight_pos t
  dsimp only [Function.comp_apply]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 10 ^ 34 * |β| ^ 2), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ exp t ^ 2 * weight β F Φ t)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z (C t))
    (show 0 ≤ exp t ^ 2 * weight β F Φ t by positivity)]

end SpiralWave.CGL.Core.Rotation
