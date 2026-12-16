/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Symmetry

/-! # The translation system in the prescribed growth class -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real Filter
open scoped Topology

/-- Only the two position components need endpoint bounds. -/
structure Admissible (X : ℝ → State) : Prop where
  left : ∃ B, ∀ t ≤ 0, ‖(X t).1‖ ≤ B
  right : Tendsto (fun t ↦ exp t * ‖(X t).1‖) atTop (𝓝 0)

variable {β K : ℝ} {F Φ : ℝ → ℝ} {X Y : ℝ → State} {x y : ℝ → ℂ}

theorem Admissible.smul (h : Admissible X) (c : ℂ) : Admissible (c • X) := by
  obtain ⟨B, hb⟩ := h.left
  constructor
  · refine ⟨‖c‖ * B, fun t ht ↦ ?_⟩
    change ‖c • (X t).1‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _)
  have he := h.right.const_mul ‖c‖
  rw [mul_zero] at he
  refine he.congr' (.of_forall fun t ↦ ?_)
  change ‖c‖ * (exp t * ‖(X t).1‖) = exp t * ‖c • (X t).1‖
  rw [norm_smul, mul_left_comm]

theorem Admissible.sub (h : Admissible X) (g : Admissible Y) : Admissible (X - Y) := by
  obtain ⟨B, hb⟩ := h.left
  obtain ⟨D, hd⟩ := g.left
  constructor
  · exact ⟨B + D, fun t ht ↦ (norm_sub_le _ _).trans (add_le_add (hb t ht) (hd t ht))⟩
  have he := h.right.add g.right
  rw [add_zero] at he
  refine squeeze_zero (fun t ↦ by positivity) (fun t ↦ ?_) he
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (exp_pos _).le

theorem admissible_of_growth (h : IsRadialProfile β K F Φ) (hb : 0 < |β|)
    (hg : Growth (|β * K| / 4) x y)
    (hx : ∀ t, (X t).1 = (weighted β Φ x t, sheared β Φ x y t)) : Admissible X := by
  have hu (t : ℝ) : ‖(X t).1‖ ≤ ‖weighted β Φ x t‖ + ‖sheared β Φ x y t‖ := by
    rw [hx, Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨B, hB⟩ := weighted_left h hg
  exact ⟨⟨B, fun t ht ↦ (hu t).trans (hB t ht)⟩, squeeze_zero (fun _ ↦ by positivity)
    (fun t ↦ mul_le_mul_of_nonneg_left (hu t) (exp_pos _).le)
    (weighted_decay h (abs_pos.mp hb) hg)⟩

private theorem slope_bound (h : IsRadialProfile β K F Φ) (hs : |β| ≤ 1 / 65536) :
    ∃ B : ℝ, ∀ r > 0, |deriv F r| ≤ B ∧ F r / r ≤ B := by
  obtain ⟨B, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (h.amplitude.continuous_deriv (by simp)).continuousOn
  have he (r : ℝ) (hr : 0 < r) : deriv F r ≤ max B 4 := by
    rcases le_total r 1 with hp | hp
    · exact le_max_of_le_left (hb (Set.mem_image_of_mem _ ⟨hr.le, hp⟩))
    have ht := h.logSlope_le_four hs (log r)
    rw [logSlope, amp, exp_log hr, div_le_iff₀ (h.pos _ hr)] at ht
    have hu := h.amp_le (log r)
    rw [amp, exp_log hr] at hu
    exact le_max_of_le_right (by linarith [le_mul_of_one_le_left (h.slope hr) hp])
  refine ⟨max B 4, fun r hr ↦ ⟨by rw [abs_of_nonneg (h.slope hr)]; exact he r hr, ?_⟩⟩
  obtain ⟨s, hs', hd⟩ := exists_deriv_eq_slope F hr h.amplitude.continuous.continuousOn
    (h.amplitude.differentiable (by simp)).differentiableOn
  rw [h.zero, sub_zero, sub_zero] at hd
  exact hd ▸ he s hs'.1

theorem translation_admissible (h : IsRadialProfile β K F Φ)
    (hb : 0 < |β|) (hs : |β| ≤ 1 / 65536) : Admissible (translation β F Φ) := by
  apply admissible_of_growth h hb _ (translation_position h)
  obtain ⟨B, hB⟩ := slope_bound h hs
  refine ⟨2 * B + 1, fun t ↦ ?_⟩
  have hp := h.pos _ (exp_pos t)
  obtain ⟨hx, hy⟩ := hB _ (exp_pos t)
  have hw := h.twist_quarter hs t
  rw [twist, abs_neg, abs_mul, abs_of_pos (exp_pos _)] at hw
  have hu : |deriv Φ (exp t)| ≤ 1 / 4 :=
    le_of_mul_le_mul_left (by linarith only [hw]) (exp_pos t)
  have hg := h.amp_le t
  rw [amp] at hg
  have hf : 0 ≤ B := (abs_nonneg _).trans hx
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))
  simp only [symmetryX, symmetryY, one_ne_zero, ite_false, ite_true, true_or, amp, Int.cast_one,
    mul_one, norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos hp]
  have ha := norm_add_le (↑(deriv Φ (exp t)) : ℂ) (Complex.I / ↑(exp t))
  rw [norm_div, Complex.norm_I, Complex.norm_real, norm_eq_abs, Complex.norm_real, norm_eq_abs,
    abs_of_pos (exp_pos t)] at ha
  have hh := mul_le_mul_of_nonneg_left ha hp.le
  rw [mul_add, ← mul_div_assoc, mul_one] at hh
  linarith only [hh, hx, hy, mul_le_mul hg hu (abs_nonneg _) zero_le_one]

end SpiralWave.CGL.Core.Translation
