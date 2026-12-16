/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Twist

/-! # Decay of the logarithmic amplitude slope

Differentiate the slope equation once. The resulting second-order
equation has a large negative zeroth order coefficient in the exterior.
An exponential supersolution gives uniform control there.
-/

@[expose] public noncomputable section

namespace SpiralWave.CGL.IsRadialProfile
open Filter Real Set LogRadius

variable {β K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile β K F Φ)
include h

theorem slope_second (t : ℝ) :
    HasDerivAt (deriv (logSlope F))
      ((2 * exp t ^ 2 * amp F t ^ 2 - 4 * twist Φ t ^ 2) * logSlope F t +
        2 * β * twist Φ t * exp t ^ 2 * (1 - K ^ 2 - amp F t ^ 2) -
        2 * exp t ^ 2 * (1 - amp F t ^ 2) - 2 * logSlope F t * deriv (logSlope F) t) t := by
  have hd := (((h.twist_deriv t).fun_pow 2).const_add 1).fun_sub
    (((hasDerivAt_exp t).fun_pow 2).fun_mul (((h.amp_deriv t).fun_pow 2).const_sub 1))
  have hs := (h.slope_deriv t).differentiableAt.hasDerivAt
  have he : deriv (logSlope F) = fun s ↦ potential F Φ s - logSlope F s ^ 2 :=
    funext fun s ↦ (h.slope_deriv s).deriv
  conv => arg 1; rw [he]
  apply (hd.fun_sub (hs.fun_pow 2)).congr_deriv
  norm_num
  ring

private theorem slope_second_lower (hβ : |β| ≤ 1 / 65536) {t : ℝ} (ht : 6 ≤ t)
    (hd : deriv (logSlope F) t ≤ 0) :
    exp t ^ 2 * (logSlope F t - 2 * (1 - amp F t ^ 2)) ≤ deriv (deriv (logSlope F)) t := by
  have hf := (h.amp_six (by linarith)).trans (h.amp_mono ht)
  have hc : exp t ^ 2 ≤ 2 * exp t ^ 2 * amp F t ^ 2 - 4 * twist Φ t ^ 2 := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) (h.twist_quarter hβ t) 2
    rw [sq_abs] at hu
    have hv : 3 / 4 ≤ amp F t ^ 2 := by nlinarith
    linarith only [hu, mul_le_mul_of_nonneg_left hv (sq_nonneg (exp t)), sq_nonneg (exp t)]
  have he : 0 ≤ β * twist Φ t * exp t ^ 2 * (1 - K ^ 2 - amp F t ^ 2) :=
    mul_nonneg (mul_nonneg (h.twist_nonneg t) (sq_nonneg _))
      (sub_nonneg.mpr (h.bound _ (exp_pos t)))
  rw [(h.slope_second t).deriv]
  linarith only [he, mul_nonpos_of_nonneg_of_nonpos (h.slope_nonneg t) hd,
    mul_le_mul_of_nonneg_right hc (h.slope_nonneg t)]

omit h in
private theorem exp_cancel (t : ℝ) : exp t ^ 2 * exp (-2 * t) = 1 := by
  rw [sq, ← exp_add, ← exp_add, show t + t + -2 * t = 0 by ring, exp_zero]

theorem deficit_bound (hβ : |β| ≤ 1 / 16) {T : ℝ} (hT : |β| * T ≤ 1 / 16) (t : ℝ) :
    1 - amp F t ^ 2 ≤ 36 * (exp (-2 * t) + exp (-2 * T)) := by
  have hu (s : ℝ) (hs : s ≤ T) : 1 - amp F s ^ 2 ≤ 36 * exp (-2 * s) := by
    have he := h.early_deficit hβ ((mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans hT)
    have hc : 4 * exp 1 ^ 2 ≤ 36 := by nlinarith [exp_one_lt_d9, exp_pos 1]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (exp_pos s))
    rw [mul_left_comm _ (36 : ℝ), exp_cancel]
    linarith only [hc, he]
  rcases le_total t T with ht | ht
  · linarith only [hu t ht, exp_pos (-2 * T)]
  have hf := pow_le_pow_left₀ (h.amp_pos T).le (h.amp_mono ht) 2
  linarith only [hu T le_rfl, hf, exp_pos (-2 * t)]

private theorem small_slope_after (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s > t, logSlope F s ≤ δ := by
  let f (s : ℝ) := log (amp F s)
  have hd (s : ℝ) : HasDerivAt f (logSlope F s) s := by
    simpa only [mul_div_cancel_left₀ _ (h.amp_pos s).ne'] using!
      (h.amp_deriv s).log (h.amp_pos s).ne'
  obtain ⟨x, hx, hx'⟩ := ((eventually_gt_atTop t).and
    ((tendsto_id.atTop_mul_const hδ).eventually (eventually_gt_atTop (δ * t - f t)))).exists
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope f (logSlope F) hx
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
  refine ⟨s, hs.1, ?_⟩
  rw [he, div_le_iff₀ (sub_pos.mpr hx)]
  have hu : f x ≤ 0 := log_nonpos (h.amp_pos x).le (h.amp_le x)
  change δ * t - f t < x * δ at hx'
  linarith

theorem logSlope_decay (hβ : |β| ≤ 1 / 65536) {T : ℝ} (hT : |β| * T ≤ 1 / 16)
    {t : ℝ} (ht : 6 ≤ t) :
    logSlope F t ≤ 2 * exp 6 ^ 2 * (exp (-2 * t) + exp (-2 * T)) := by
  let C := 2 * exp 6 ^ 2
  let B (s : ℝ) := C * (exp (-2 * s) + exp (-2 * T))
  have hC : 144 ≤ C := by
    have he : 12 ≤ exp 6 := by
      have hh := add_one_le_exp 3
      rw [show (6 : ℝ) = 3 + 3 by norm_num, exp_add]
      nlinarith
    unfold C
    nlinarith
  have hB (s : ℝ) : HasDerivAt B (-2 * C * exp (-2 * s)) s := by
    apply (((((hasDerivAt_id' s).const_mul (-2)).exp).add_const
      (exp (-2 * T))).const_mul C).congr_deriv
    ring
  have hB' (s : ℝ) : HasDerivAt (deriv B) (4 * C * exp (-2 * s)) s := by
    rw [funext fun s ↦ (hB s).deriv]
    apply ((((hasDerivAt_id' s).const_mul (-2)).exp).const_mul (-2 * C)).congr_deriv
    ring
  have hstart : logSlope F 6 ≤ B 6 := by
    have hu := h.logSlope_le_two (t := 6) (fun s hs ↦ h.twist_le_one (by linarith)
      (by linarith [mul_le_mul_of_nonneg_left hs (abs_nonneg β)]))
    unfold B C
    linarith only [hu, exp_cancel 6, mul_pos (sq_pos_of_pos (exp_pos 6)) (exp_pos (-2 * T))]
  have hc : 0 < C := by linarith
  obtain ⟨u, hu, he⟩ := h.small_slope_after t
    (show 0 < C * exp (-2 * T) by positivity)
  have hend : logSlope F u ≤ B u := by
    unfold B
    linarith only [he, mul_pos hc (exp_pos (-2 * u))]
  refine second_order_comparison (f := logSlope F) (g := B)
    (fun s ↦ (h.slope_deriv s).differentiableAt) (fun s ↦ (hB s).differentiableAt)
    (fun s ↦ (h.slope_second s).differentiableAt) (fun s ↦ (hB' s).differentiableAt)
    hstart hend ?_ ⟨ht, hu.le⟩
  intro s hs hgt hd
  rw [(hB' s).deriv]
  have h₁ : deriv (logSlope F) s ≤ 0 := by
    rw [hd, (hB s).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le
  apply lt_of_lt_of_le _ (h.slope_second_lower hβ hs.1.le h₁)
  have hlarge : 8 ≤ exp s ^ 2 := by nlinarith [add_one_le_exp s, hs.1]
  have hlow : C * exp (-2 * s) / 2 < logSlope F s - 2 * (1 - amp F s ^ 2) := by
    unfold B at hgt
    linarith only [hgt, h.deficit_bound (by linarith) hT s,
      mul_le_mul_of_nonneg_right hC (exp_pos (-2 * s)).le,
      mul_le_mul_of_nonneg_right hC (exp_pos (-2 * T)).le, exp_pos (-2 * T)]
  linarith only [mul_lt_mul_of_pos_left hlow (sq_pos_of_pos (exp_pos s)),
    mul_le_mul_of_nonneg_right hlarge (mul_pos hc (exp_pos (-2 * s))).le]

end SpiralWave.CGL.IsRadialProfile
