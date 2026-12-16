/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.System

/-! # The two scalar phase variables on the overlap -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open Complex
open scoped ComplexConjugate

def oscillation (β t : ℝ) : ℂ := exp (I * β * ((t : ℂ) - 400))

def multiplier (β t : ℝ) : ℂ := exp (exponent β * ((t : ℂ) - 400) + 400)

def incoming (β : ℝ) (X : ℝ → State) (t : ℝ) :=
  multiplier β t * ((X t).1.2 - (X t).2.2 / exponent β) / 2

def outgoing (β : ℝ) (X : ℝ → State) (t : ℝ) :=
  multiplier β t * ((X t).1.2 + (X t).2.2 / exponent β) / 2

def backward (β t s : ℝ) : ℂ := exp (-2 * exponent β * ((s : ℂ) - t))

theorem oscillation_norm (β t : ℝ) : ‖oscillation β t‖ = 1 := by
  simp [oscillation, norm_exp, mul_re, mul_im]

theorem multiplier_norm (β t : ℝ) : ‖multiplier β t‖ = Real.exp t := by
  simp [multiplier, exponent, norm_exp, mul_re, mul_im]

theorem backward_norm (β t s : ℝ) : ‖backward β t s‖ = Real.exp (-2 * (s - t)) := by
  simp [backward, exponent, norm_exp, mul_re, mul_im]

theorem exponent_norm (β : ℝ) : 1 ≤ ‖exponent β‖ := by
  simpa [exponent, mul_re] using abs_re_le_norm (exponent β)

theorem exponent_ne (β : ℝ) : exponent β ≠ 0 :=
  norm_ne_zero_iff.mp (zero_lt_one.trans_le (exponent_norm β)).ne'

theorem multiplier_deriv (β t : ℝ) :
    HasDerivAt (multiplier β) (multiplier β t * exponent β) t := by
  simpa [multiplier] using!
    ((((hasDerivAt_id' t).ofReal_comp.sub_const (400 : ℂ)).const_mul (exponent β)).add_const 400).cexp

theorem backward_deriv (β t s : ℝ) :
    HasDerivAt (backward β t) (backward β t s * (-2 * exponent β)) s := by
  apply ((((hasDerivAt_id' s).ofReal_comp.sub_const (t : ℂ)).const_mul
    (-2 * exponent β)).cexp).congr_deriv
  simp [backward]

variable {β t : ℝ} {X : ℝ → State} {f g : ℂ}

theorem incoming_deriv (hc : HasDerivAt (fun s ↦ (X s).1.2) ((X t).2.2 + f) t)
    (hs : HasDerivAt (fun s ↦ (X s).2.2) (exponent β ^ 2 * (X t).1.2 + g) t) :
    HasDerivAt (incoming β X) (multiplier β t * (f - g / exponent β) / 2) t := by
  apply (((multiplier_deriv β t).fun_mul (hc.fun_sub (hs.div_const (exponent β)))).div_const
    (2 : ℂ)).congr_deriv
  have hn := exponent_ne β
  field_simp
  ring

theorem outgoing_deriv (hc : HasDerivAt (fun s ↦ (X s).1.2) ((X t).2.2 + f) t)
    (hs : HasDerivAt (fun s ↦ (X s).2.2) (exponent β ^ 2 * (X t).1.2 + g) t) (a : ℝ) :
    HasDerivAt (fun s ↦ backward β a s * outgoing β X s)
      (backward β a t * (multiplier β t * (f + g / exponent β) / 2)) t := by
  apply ((backward_deriv β a t).fun_mul (((multiplier_deriv β t).fun_mul
    (hc.fun_add (hs.div_const (exponent β)))).div_const 2)).congr_deriv
  have hn := exponent_ne β
  field_simp
  ring

theorem phase_sum (β : ℝ) (X : ℝ → State) (t : ℝ) :
    incoming β X t + outgoing β X t = multiplier β t * (X t).1.2 := by
  unfold incoming outgoing
  ring

theorem recover_phase (β : ℝ) (X : ℝ → State) (t : ℝ) :
    (Real.exp t : ℂ) * (X t).1.2 = oscillation β t * (incoming β X t + outgoing β X t) := by
  rw [phase_sum, ← mul_assoc, multiplier, oscillation, ← exp_add, ofReal_exp, exponent]
  ring_nf

end SpiralWave.CGL.Core.Translation
