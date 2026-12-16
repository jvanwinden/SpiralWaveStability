/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Rotation.Window

/-! # Phase estimates with the value at the decay scale subtracted -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Rotation
open Real LogRadius Set

variable {β K l T u : ℝ} {F Φ E M H : ℝ → ℝ} {C c : ℝ → ℂ}

private theorem ratio_increment (h : IsRadialProfile β K F Φ)
    (hc : ∀ t, HasDerivAt C (drift β F Φ t * C t + c t) t)
    (he : ∀ t, HasDerivAt E (‖c t‖ ^ 2) t) {s t a b : ℝ} (hst : s ≤ t)
    (ha : 0 ≤ a) (hg : ∀ r ∈ Icc s t, a ≤ b * weight β F Φ r) :
    a ^ 2 * ‖C s / (weight β F Φ s : ℂ) - C t / ↑(weight β F Φ t)‖ ^ 2 ≤
      (t - s) * (b ^ 2 * (E t - E s)) := by
  let f (r : ℝ) : ℂ := a * (C r / (weight β F Φ r : ℂ))
  have hl : ‖f t - f s‖ ^ 2 ≤ (t - s) * (b ^ 2 * E t - b ^ 2 * E s) := by
    refine norm_sub_sq_le_increment hst fun r hr ↦
      ⟨_, _, (ratio_deriv h (hc r)).const_mul _, (he r).const_mul _, ?_⟩
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs,
      abs_of_nonneg ha, abs_of_pos (h.weight_pos _), ← mul_pow]
    apply pow_le_pow_left₀ (by have := h.weight_pos r; positivity)
    rw [← mul_div_assoc, div_le_iff₀ (h.weight_pos r), mul_right_comm b]
    exact mul_le_mul_of_nonneg_right (hg r hr) (norm_nonneg _)
  unfold f at hl
  rwa [← mul_sub, norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg ha, mul_pow,
    norm_sub_rev, ← mul_sub] at hl

namespace Window
variable (w : Window β K F Φ l T u)
include w

theorem middle (hc : ∀ t, HasDerivAt C (drift β F Φ t * C t + c t) t)
    (he : ∀ t, HasDerivAt E (‖c t‖ ^ 2) t) (hz : C T = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |β| ^ 3 * ‖C t‖ ^ 2 ≤ 10 ^ 141 * (E u - E l) * weight β F Φ t ^ 2 := by
  have hl := ratio_increment w.profile hc he ht.2 (b := 10 ^ 70) w.pos.le
    (fun s hs ↦ by
      have := w.lower (t := s) ⟨ht.1.trans hs.1, hs.2⟩
      linarith)
  rw [hz, zero_div, sub_zero, norm_div, Complex.norm_real, norm_eq_abs, abs_of_pos
    (w.profile.weight_pos t), div_pow, ← mul_div_assoc,
    div_le_iff₀ (sq_pos_of_pos (w.profile.weight_pos _))] at hl
  have hm := energy_mono he
  have hu : |β| * (T - t) ≤ 3 := by
    linarith only [w.length, mul_nonneg w.pos.le ht.1]
  have hd : E T - E t ≤ E u - E l := sub_le_sub (hm w.right) (hm (w.left.trans ht.1))
  have hs := mul_le_mul hu hd (sub_nonneg.mpr (hm ht.2)) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hl w.pos.le,
    mul_le_mul_of_nonneg_right hs (sq_nonneg (weight β F Φ t)),
    mul_nonneg (sub_nonneg.mpr (hm w.ordered)) (sq_nonneg (weight β F Φ t))]

theorem near_origin (hc : ∀ t, HasDerivAt C (drift β F Φ t * C t + c t) t)
    (he : ∀ t, HasDerivAt E (‖c t‖ ^ 2) t) (hz : C T = 0)
    {t : ℝ} (ht : t ∈ Icc l 0) :
    |β| ^ 3 * ‖C t‖ ^ 2 ≤ 10 ^ 142 * (E u - E l) * weight β F Φ t ^ 2 +
      18 * |β| ^ 3 * (E u - E l) * exp (-t) := by
  have hb : |β| ≤ 1 := w.small.trans (by norm_num)
  have hl := ratio_increment w.profile hc he ht.2 (b := 3) (w.profile.weight_pos t).le
    (fun _ hs ↦ w.profile.weight_compare_left hb hs.1 hs.2)
  let x (s : ℝ) := C s / (weight β F Φ s : ℂ)
  have hm := energy_mono he
  have hg (s : ℝ) : weight β F Φ s ^ 2 * ‖x s‖ ^ 2 = ‖C s‖ ^ 2 := by
    unfold x
    rw [norm_div, Complex.norm_real, norm_eq_abs, div_pow, sq_abs,
      mul_div_cancel₀ _ (sq_pos_of_pos (w.profile.weight_pos s)).ne']
  have hu : |β| ^ 3 * ‖x 0‖ ^ 2 ≤ 10 ^ 141 * (E u - E l) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (w.profile.weight_pos 0))
    rw [mul_assoc, mul_comm (‖x 0‖ ^ 2), hg]
    exact w.middle hc he hz (left_mem_Icc.mpr w.nonneg)
  have hsub : weight β F Φ t ^ 2 * ‖x t - x 0‖ ^ 2 ≤ 9 * (E u - E l) * exp (-t) := by
    have hu' : 0 - t ≤ exp (-t) := by linarith [add_one_le_exp (-t)]
    have hd := sub_le_sub (hm (w.nonneg.trans w.right)) (hm ht.1)
    refine hl.trans ?_
    linarith only [mul_le_mul hu' hd (sub_nonneg.mpr (hm ht.2)) (exp_pos _).le]
  have hs : ‖x t‖ ^ 2 ≤ 2 * ‖x t - x 0‖ ^ 2 + 2 * ‖x 0‖ ^ 2 := by
    have he' : ‖x t‖ ≤ ‖x t - x 0‖ + ‖x 0‖ :=
      le_trans (by rw [sub_add_cancel]) (norm_add_le (x t - x 0) (x 0))
    linarith only [pow_le_pow_left₀ (norm_nonneg _) he' 2, sq_nonneg (‖x t - x 0‖ - ‖x 0‖)]
  have he' := mul_le_mul_of_nonneg_left hsub (pow_nonneg w.pos.le 3)
  rw [← hg]
  linarith only [he', mul_le_mul_of_nonneg_right hu (sq_nonneg (weight β F Φ t)),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ |β| ^ 3 * weight β F Φ t ^ 2 by positivity),
    mul_nonneg (sub_nonneg.mpr (hm w.ordered)) (sq_nonneg (weight β F Φ t))]

theorem anchored_mass (hc : ∀ t, HasDerivAt C (drift β F Φ t * C t + c t) t)
    (he : ∀ t, HasDerivAt E (‖c t‖ ^ 2) t) (hz : C T = 0)
    (hm : ∀ t, HasDerivAt M ((|β * K| * exp t) ^ 2 * weight β F Φ t ^ 2) t)
    (hh : ∀ t, HasDerivAt H ((|β * K| * exp t) ^ 2 * ‖C t‖ ^ 2) t) :
    |β| ^ 3 * (H u - H l) ≤ 10 ^ 142 * (E u - E l) * (M u - M l) + 34 * |β| ^ 3 * (E u - E l) := by
  let D := E u - E l
  let B := 10 ^ 142 * D
  have hD : 0 ≤ D := sub_nonneg.mpr (energy_mono he w.ordered)
  have hl : |β| ^ 3 * H 0 - |β| ^ 3 * H l ≤
      (B * M 0 + 18 * |β| ^ 3 * D * exp 0) - (B * M l + 18 * |β| ^ 3 * D * exp l) := by
    refine increment_le w.left fun t ht ↦ ⟨_, _, (hh t).const_mul _,
      ((hm t).const_mul _).fun_add ((hasDerivAt_exp t).const_mul _), ?_⟩
    have hu := mul_le_mul_of_nonneg_left (w.near_origin hc he hz ht)
      (sq_nonneg (|β * K| * exp t))
    have hj : (|β * K| * exp t) ^ 2 * exp (-t) ≤ exp t := by
      rw [mul_pow, mul_assoc, sq (exp t), mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      exact mul_le_of_le_one_left (exp_pos _).le (pow_le_one₀ (abs_nonneg _) w.rate)
    unfold B D
    linarith only [hu, mul_le_mul_of_nonneg_left hj (mul_nonneg (pow_nonneg w.pos.le 3)
      (sub_nonneg.mpr (energy_mono he w.ordered)))]
  have hr : |β| ^ 3 * H T - |β| ^ 3 * H 0 ≤ B * M T - B * M 0 := by
    refine increment_le w.nonneg fun t ht ↦
      ⟨_, _, (hh t).const_mul _, (hm t).const_mul _, ?_⟩
    have hu := mul_le_mul_of_nonneg_left (w.middle hc he hz ht)
      (sq_nonneg (|β * K| * exp t))
    have hn := mul_nonneg hD
      (mul_nonneg (sq_nonneg (|β * K| * exp t)) (sq_nonneg (weight β F Φ t)))
    unfold B D
    unfold D at hn
    linarith only [hu, hn]
  have ht := w.tail hc he hh
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at ht
  have hu : |β| ^ 3 * (H u - H T) ≤ 16 * |β| ^ 3 * D := by
    rw [mul_right_comm (16 : ℝ), mul_comm _ (|β| ^ 3)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg w.pos.le _)
    unfold D
    linarith only [ht, energy_mono he (w.left.trans w.nonneg)]
  have hs : M T ≤ M u := by
    apply monotone_of_deriv_nonneg (fun t ↦ (hm t).differentiableAt) _ w.right
    intro t
    rw [(hm t).deriv]
    positivity
  rw [exp_zero] at hl
  change _ ≤ 10 ^ 142 * D * (M u - M l) + 34 * |β| ^ 3 * D
  unfold B at hl hr
  linarith only [hl, hr, hu, mul_le_mul_of_nonneg_left hs hD, mul_nonneg (pow_nonneg w.pos.le 3) (mul_nonneg hD (exp_pos l).le)]

end Window
end SpiralWave.CGL.Core.Rotation
