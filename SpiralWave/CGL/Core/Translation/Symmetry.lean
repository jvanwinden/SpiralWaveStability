/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Momenta
public import SpiralWave.CGL.Core.Modes.Decay

/-! # The translation direction at zero spectral shift -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Complex

def factor (β : ℝ) (F Φ : ℝ → ℝ) (t : ℝ) :=
  weight β F Φ t / Real.exp t

namespace Direction

variable (β : ℝ) (F Φ : ℝ → ℝ) (t : ℝ)

def A : ℂ := factor β F Φ t * logSlope F t
def C : ℂ := factor β F Φ t * (I - twist Φ t - β * logSlope F t)
def a : ℂ := factor β F Φ t * (↑(deriv (logSlope F) t) - logSlope F t)
def c : ℂ := factor β F Φ t * (-↑(deriv (twist Φ) t) - β * deriv (logSlope F) t -
  (I - twist Φ t - β * logSlope F t))

end Direction

open Direction

def translation (β : ℝ) (F Φ : ℝ → ℝ) : ℝ → State :=
  state β F Φ (A β F Φ) (C β F Φ) (a β F Φ) (c β F Φ)

variable {β K : ℝ} {F Φ : ℝ → ℝ}

theorem translation_position (h : IsRadialProfile β K F Φ) (t : ℝ) :
    (translation β F Φ t).1 =
      (weighted β Φ (symmetryX F 1) t, sheared β Φ (symmetryX F 1) (symmetryY F Φ 1) t) := by
  have hn := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  simp only [translation, state, A, C, factor, weight, logSlope, twist, amp, sheared, weighted,
    scale, symmetryX, symmetryY, Int.cast_one, true_or, ite_true, one_ne_zero,
    ite_false, ofReal_mul, ofReal_div, ofReal_neg, Prod.mk.injEq]
  have hp := Complex.ofReal_ne_zero.mpr (h.pos _ (Real.exp_pos t)).ne'
  constructor <;> field_simp
  ring

namespace Direction

theorem factor_deriv (h : IsRadialProfile β K F Φ) (t : ℝ) :
    HasDerivAt (factor β F Φ) (factor β F Φ t * (drift β F Φ t - 1)) t := by
  apply ((h.weight_deriv t).div (Real.hasDerivAt_exp t) (Real.exp_pos _).ne').congr_deriv
  unfold factor
  field_simp

private theorem twist_second (h : IsRadialProfile β K F Φ) (t : ℝ) :
    HasDerivAt (deriv (twist Φ))
      (2 * β * Real.exp t ^ 2 * (1 - K ^ 2 - amp F t ^ 2) -
      2 * β * Real.exp t ^ 2 * amp F t ^ 2 * logSlope F t -
      2 * deriv (logSlope F) t * twist Φ t - 2 * logSlope F t * deriv (twist Φ) t) t := by
  have hd := ((((Real.hasDerivAt_exp t).fun_pow 2).const_mul β).fun_mul
    (((h.amp_deriv t).fun_pow 2).const_sub (1 - K ^ 2))).fun_sub
      (((h.slope_deriv t).differentiableAt.hasDerivAt.const_mul 2).fun_mul
        (h.twist_deriv t).differentiableAt.hasDerivAt)
  conv =>
    arg 1
    rw [show deriv (twist Φ) = _ from funext (fun s ↦ (h.twist_deriv s).deriv)]
  apply hd.congr_deriv
  norm_num only [pow_one]
  ring

private theorem A_deriv (h : IsRadialProfile β K F Φ) (t : ℝ) :
    HasDerivAt (A β F Φ) (drift β F Φ t * A β F Φ t + a β F Φ t) t := by
  apply ((factor_deriv h t).ofReal_comp.fun_mul
    (h.slope_deriv t).differentiableAt.hasDerivAt.ofReal_comp).congr_deriv
  simp only [A, a, ofReal_mul, ofReal_sub, ofReal_one]
  ring

private theorem C_deriv (h : IsRadialProfile β K F Φ) (t : ℝ) :
    HasDerivAt (C β F Φ) (drift β F Φ t * C β F Φ t + c β F Φ t) t := by
  have hd := ((h.twist_deriv t).differentiableAt.hasDerivAt.ofReal_comp.const_sub I).fun_sub
    ((h.slope_deriv t).differentiableAt.hasDerivAt.ofReal_comp.const_mul (β : ℂ))
  apply ((factor_deriv h t).ofReal_comp.fun_mul hd).congr_deriv
  simp only [C, c, ofReal_mul, ofReal_sub, ofReal_one]
  ring

theorem weighted (h : IsRadialProfile β K F Φ) :
    WeightedSystem β F Φ 1 0 (A β F Φ) (C β F Φ) (a β F Φ) (c β F Φ) 0 0 := by
  have hd (t : ℝ) := (h.slope_deriv t).differentiableAt.hasDerivAt.ofReal_comp
  have he (t : ℝ) := (h.slope_second t).ofReal_comp
  refine ⟨A_deriv h, C_deriv h, ?_, ?_⟩
  · intro t
    apply ((factor_deriv h t).ofReal_comp.fun_mul ((he t).fun_sub (hd t))).congr_deriv
    simp only [A, a, C, c, (h.twist_deriv t).deriv, (h.slope_deriv t).deriv, potential, drift,
      shift, Pi.zero_apply, Int.cast_one, real_smul, ofReal_mul, ofReal_add, ofReal_sub,
      ofReal_pow, ofReal_one, ofReal_ofNat]
    ring_nf
    rw [I_sq]
    ring
  intro t
  have hu := ((twist_second h t).ofReal_comp.fun_neg.fun_sub
    ((he t).const_mul (β : ℂ))).fun_sub
    (((h.twist_deriv t).differentiableAt.hasDerivAt.ofReal_comp.const_sub I).fun_sub
      ((hd t).const_mul (β : ℂ)))
  apply ((factor_deriv h t).ofReal_comp.fun_mul hu).congr_deriv
  simp only [A, a, C, c, (h.twist_deriv t).deriv, (h.slope_deriv t).deriv, potential, drift,
    shift, Pi.zero_apply, Int.cast_one, real_smul, ofReal_mul, ofReal_add, ofReal_sub,
    ofReal_pow, ofReal_one, ofReal_ofNat]
  ring_nf
  rw [I_sq]
  ring

end Direction

theorem translation_solution (h : IsRadialProfile β K F Φ) :
    Solution .primal β K F Φ 0 (translation β F Φ) 0 :=
  solution_of_weighted h (Direction.weighted h)

theorem translation_phase_ne (h : IsRadialProfile β K F Φ) (t : ℝ) :
    (translation β F Φ t).1.2 ≠ 0 := by
  have hf : 0 < factor β F Φ t := div_pos (h.weight_pos _) (Real.exp_pos _)
  change C β F Φ t ≠ 0
  apply mul_ne_zero (ofReal_ne_zero.mpr hf.ne')
  intro hz
  simpa [mul_im] using congrArg im hz

end SpiralWave.CGL.Core.Translation
