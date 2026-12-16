/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Rotation.Anchored

/-! # Removing the constant phase by weighted orthogonal projection -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Rotation
open Real LogRadius
open scoped InnerProductSpace

def subtractPhase (β : ℝ) (F Φ : ℝ → ℝ) (C : ℝ → ℂ) (d : ℂ) (t : ℝ) :=
  C t - weight β F Φ t • d

variable {β K l T u : ℝ} {F Φ E M H : ℝ → ℝ} {C c P : ℝ → ℂ} {d : ℂ}

theorem subtract_deriv (h : IsRadialProfile β K F Φ)
    (hc : ∀ t, HasDerivAt C (drift β F Φ t * C t + c t) t) (d : ℂ) (t : ℝ) :
    HasDerivAt (subtractPhase β F Φ C d)
      (drift β F Φ t * subtractPhase β F Φ C d t + c t) t := by
  apply ((hc t).fun_sub ((h.weight_deriv t).smul_const d)).congr_deriv
  simp only [subtractPhase, Complex.real_smul, Complex.ofReal_mul]
  ring

theorem subtract_at (h : IsRadialProfile β K F Φ) (C : ℝ → ℂ) (T : ℝ) :
    subtractPhase β F Φ C (C T / ↑(weight β F Φ T)) T = 0 := by
  rw [subtractPhase, Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr
    (h.weight_pos T).ne'), sub_self]

theorem subtract_twice (β : ℝ) (F Φ : ℝ → ℝ) (C : ℝ → ℂ) (d z : ℂ) :
    subtractPhase β F Φ (subtractPhase β F Φ C d) z = subtractPhase β F Φ C (d + z) := by
  funext t
  rw [subtractPhase, subtractPhase, subtractPhase, smul_add, sub_add_eq_sub_sub]

theorem subtract_bound (h : IsRadialProfile β K F Φ) (C : ℝ → ℂ) (d : ℂ) (t : ℝ) :
    ‖subtractPhase β F Φ C d t‖ ^ 2 ≤ 2 * ‖C t‖ ^ 2 + 2 * ‖d‖ ^ 2 := by
  have he : ‖subtractPhase β F Φ C d t‖ ≤ ‖C t‖ + ‖d‖ := by
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, norm_eq_abs, abs_of_pos (h.weight_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.weight_le t)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) he 2, sq_nonneg (‖C t‖ - ‖d‖)]

/-- The weighted mean condition is recorded as equality of the endpoint
values of a primitive, ready for testing the phase equation. -/
structure IsMean (β K : ℝ) (F Φ : ℝ → ℝ) (l u : ℝ) (C : ℝ → ℂ) (d : ℂ) (P : ℝ → ℂ) : Prop where
  deriv : ∀ t, HasDerivAt P (((|β * K| * exp t) ^ 2 * weight β F Φ t) •
    subtractPhase β F Φ C d t) t
  equal : P u = P l

namespace Window
variable (w : Window β K F Φ l T u)
include w

theorem exists_mean (hc : Continuous C)
    (hm : ∀ t, HasDerivAt M ((|β * K| * exp t) ^ 2 * weight β F Φ t ^ 2) t) :
    ∃ d P, IsMean β K F Φ l u C d P := by
  have hg : Continuous (weight β F Φ) := continuous_iff_continuousAt.mpr
    fun t ↦ (w.profile.weight_deriv t).continuousAt
  have hf : Continuous (fun t ↦ ((|β * K| * exp t) ^ 2 * weight β F Φ t) • C t) := by fun_prop
  obtain ⟨Q, hQ⟩ := exists_primitive hf
  let d := (M u - M l)⁻¹ • (Q u - Q l)
  have hn := (lt_of_lt_of_le (by have := w.pos; positivity) (w.mass_lower hm)).ne'
  refine ⟨d, fun t ↦ Q t - M t • d, ?_, ?_⟩
  · intro t
    apply ((hQ t).fun_sub ((hm t).smul_const d)).congr_deriv
    rw [subtractPhase, smul_sub, smul_smul _ (weight β F Φ t) d, mul_assoc, ← sq]
  have he : (M u - M l) • d = Q u - Q l := smul_inv_smul₀ hn _
  rw [sub_smul] at he
  linear_combination -he

end Window

/-- The cost of the mean adjustment and the remaining squared norm add up
to the original squared norm. -/
theorem IsMean.projection
    (hm : ∀ t, HasDerivAt M ((|β * K| * exp t) ^ 2 * weight β F Φ t ^ 2) t)
    (hh : ∀ t, HasDerivAt H ((|β * K| * exp t) ^ 2 * ‖C t‖ ^ 2) t)
    (hp : IsMean β K F Φ l u C d P) :
    ∃ U : ℝ → ℝ, (∀ t, HasDerivAt U ((|β * K| * exp t) ^ 2 *
      ‖subtractPhase β F Φ C d t‖ ^ 2) t) ∧
      U u - U l + (M u - M l) * ‖d‖ ^ 2 = H u - H l := by
  refine ⟨fun t ↦ H t - M t * ‖d‖ ^ 2 - 2 * ⟪P t, d⟫_ℝ, fun t ↦ ?_, ?_⟩
  · apply (((hh t).fun_sub ((hm t).mul_const _)).fun_sub
      (((hp.deriv t).inner ℝ (hasDerivAt_const t d)).const_mul 2)).congr_deriv
    simp only [inner_zero_right, zero_add, real_inner_smul_left, subtractPhase, inner_sub_left,
      real_inner_self_eq_norm_sq, norm_sub_sq_real, norm_smul, norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    ring
  dsimp only
  rw [hp.equal]
  ring


namespace Window
variable (w : Window β K F Φ l T u)
include w

theorem mean_bounds (hc : ∀ t, HasDerivAt C (drift β F Φ t * C t + c t) t)
    (he : ∀ t, HasDerivAt E (‖c t‖ ^ 2) t) (hz : C T = 0)
    (hm : ∀ t, HasDerivAt M ((|β * K| * exp t) ^ 2 * weight β F Φ t ^ 2) t)
    (hp : IsMean β K F Φ l u C d P) :
    |β| ^ 3 * ‖d‖ ^ 2 ≤ 10 ^ 143 * (E u - E l) ∧
    ∃ U : ℝ → ℝ, (∀ t, HasDerivAt U ((|β * K| * exp t) ^ 2 *
      ‖subtractPhase β F Φ C d t‖ ^ 2) t) ∧
      |β| ^ 3 * (U u - U l) ≤ 10 ^ 146 * (E u - E l) := by
  have hC : Continuous C := continuous_iff_continuousAt.mpr fun t ↦ (hc t).continuousAt
  obtain ⟨H, hH⟩ := exists_primitive
    (show Continuous (fun t ↦ (|β * K| * exp t) ^ 2 * ‖C t‖ ^ 2) by fun_prop)
  have ha := w.anchored_mass hc he hz hm hH
  obtain ⟨U, hU, h⟩ := hp.projection hm hH
  rw [← h, mul_add] at ha
  have hl := w.mass_lower hm
  have hM : 0 < M u - M l := lt_of_lt_of_le (by have := w.pos; positivity) hl
  have hn := sub_nonneg.mpr (energy_mono he w.ordered)
  have hmono : Monotone U := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hU t).differentiableAt) fun t ↦ ?_
    rw [(hU t).deriv]
    positivity
  constructor
  · apply le_of_mul_le_mul_right _ hM
    have hs : |β| ^ 3 ≤ 10 ^ 140 * (M u - M l) := by
      have hu := mul_le_of_le_one_left (sq_nonneg |β|) (w.small.trans (by norm_num))
      linarith only [hu, hl]
    have hx := mul_le_mul_of_nonneg_right hs hn
    linarith only [ha, hx, mul_nonneg (pow_nonneg w.pos.le 3) (sub_nonneg.mpr (hmono w.ordered)),
      mul_nonneg hn hM.le]
  refine ⟨U, hU, ?_⟩
  have hb := pow_le_one₀ w.pos.le (w.small.trans (by norm_num : (1 : ℝ) / 65536 ≤ 1)) (n := 3)
  linarith only [ha, hn, mul_le_mul_of_nonneg_right hb hn, mul_le_mul_of_nonneg_left (w.mass_upper hm) hn,
    mul_nonneg (pow_nonneg w.pos.le 3) (mul_nonneg hM.le (sq_nonneg ‖d‖))]

end Window
end SpiralWave.CGL.Core.Rotation
