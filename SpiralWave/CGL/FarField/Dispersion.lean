/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Foundations.Basic

/-!
# Diffusive bound for the CGL dispersion relation

Write `p = ξ + n K` for the longitudinal frequency in the rotating basis,
`a = 1 - K²` for the squared amplitude and `h = 2 K p`. The spectral parameter
`z` includes the diffusion shift and the imaginary shift from temporal drift.
-/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Complex

private theorem dispersion_bound {a β h : ℝ} {z : ℂ} (ha : 0 < a) (hz : 0 ≤ z.re)
    (he : z * (z + 2 * a) = (h : ℂ) ^ 2 + 2 * β * a * h * I) :
    2 * a * z.re ≤ (1 + β ^ 2) * h ^ 2 := by
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [pow_two, mul_re, mul_im] at hr hi
  have heq : z.im * (z.re + a) = β * h * a := by linarith
  have him : |z.im| ≤ |β * h| := by
    apply le_of_mul_le_mul_right _ ha
    calc
      |z.im| * a ≤ |z.im| * (z.re + a) := by gcongr; linarith
      _ = |β * h| * a := by
        simpa [abs_mul, abs_of_pos ha, abs_of_pos (add_pos_of_nonneg_of_pos hz ha)]
          using congrArg abs heq
  nlinarith [sq_le_sq.mpr him, sq_nonneg z.re]

/-- At or to the right of the diffusive parabola, a nonzero homogeneous
mode is purely tangential and can occur only at zero frequency. -/
theorem dispersion {a β K p ζ : ℝ} {z A B : ℂ}
    (hsmall : 4 * (1 + β ^ 2) * K ^ 2 < a) (hz : (p ^ 2 + ζ ^ 2) / 2 ≤ z.re)
    (hA : (z + 2 * a) * A + (2 * K * p * I) * B = 0)
    (hB : (2 * β * a - 2 * K * p * I) * A + z * B = 0) :
    A = 0 ∧ (B ≠ 0 → p = 0 ∧ ζ = 0 ∧ z = 0) := by
  have ha : 0 < a := lt_of_le_of_lt (by positivity) hsmall
  have hr : 0 ≤ z.re := le_trans (by positivity) hz
  have hza : z + 2 * (a : ℂ) ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  by_cases hb : B = 0
  · rw [hb, mul_zero, add_zero] at hA
    exact ⟨(mul_eq_zero.mp hA).resolve_left hza, fun hn ↦ (hn hb).elim⟩
  have he : z * (z + 2 * a) = ((2 * K * p : ℝ) : ℂ) ^ 2 + 2 * β * a * ↑(2 * K * p : ℝ) * I := by
    apply mul_right_cancel₀ hb
    push_cast
    linear_combination (z + 2 * a) * hB - (2 * β * a - 2 * K * p * I) * hA -
      4 * (K : ℂ) ^ 2 * p ^ 2 * B * I_sq
  have hd := dispersion_bound ha hr he
  have hp : p = 0 := by
    by_contra hn
    nlinarith [mul_lt_mul_of_pos_right hsmall (sq_pos_of_ne_zero hn),
      mul_le_mul_of_nonneg_left hz ha.le, mul_nonneg ha.le (sq_nonneg ζ)]
  rw [hp] at hd hz hA
  have hζ : ζ = 0 := by
    by_contra hn
    nlinarith [mul_pos (mul_pos zero_lt_two ha)
      (lt_of_lt_of_le (by positivity) hz)]
  simp only [ofReal_zero, mul_zero, zero_mul, add_zero] at hA
  have hA0 := (mul_eq_zero.mp hA).resolve_left hza
  rw [hA0, mul_zero, zero_add] at hB
  exact ⟨hA0, fun _ ↦ ⟨hp, hζ, (mul_eq_zero.mp hB).resolve_right hb⟩⟩

end SpiralWave.CGL
