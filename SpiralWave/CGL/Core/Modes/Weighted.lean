/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Modes.Reduction

/-! # The weighted first-order equations for angular modes

The two derivative variables are obtained by subtracting the logarithmic
slope of the weight. This factors the scalar phase operator and allows
integration by parts using only first derivatives of the solution.
-/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core
open Complex LogRadius

def scale (β : ℝ) (Φ : ℝ → ℝ) (t : ℝ) := Real.exp (β * Φ (Real.exp t))

def weighted (β : ℝ) (Φ : ℝ → ℝ) (x : ℝ → ℂ) (t : ℝ) : ℂ :=
  scale β Φ t * x t

def sheared (β : ℝ) (Φ : ℝ → ℝ) (x y : ℝ → ℂ) (t : ℝ) : ℂ :=
  weighted β Φ y t - β * weighted β Φ x t

def gradient (β : ℝ) (F Φ : ℝ → ℝ) (x : ℝ → ℂ) (t : ℝ) :=
  weighted β Φ (deriv x) t - ↑(logSlope F t) * weighted β Φ x t

def phaseGradient (β : ℝ) (F Φ : ℝ → ℝ) (x y : ℝ → ℂ) (t : ℝ) :=
  gradient β F Φ y t - β * gradient β F Φ x t

def shift (β : ℝ) (n : ℤ) (ν : ℂ) (t : ℝ) : ℂ :=
  (n : ℂ) ^ 2 - 2 * I * n * β + ν * ↑(Real.exp t) ^ 2

/-- The same shear acts on the solution and the source in each angular mode. -/
structure WeightedSystem (β : ℝ) (F Φ : ℝ → ℝ) (n : ℤ) (ν : ℂ)
    (A C a c f g : ℝ → ℂ) : Prop where
  amplitude : ∀ t, HasDerivAt A (drift β F Φ t * A t + a t) t
  phase : ∀ t, HasDerivAt C (drift β F Φ t * C t + c t) t
  first : ∀ t, HasDerivAt a (-(drift β F Φ t : ℂ) * a t +
    (shift β n ν t + 2 * (Real.exp t : ℂ) ^ 2 * ↑(amp F t) ^ 2) * A t +
    (4 * β) • (I * n * A t - twist Φ t * a t) +
    (2 : ℝ) • (I * n * C t - twist Φ t * c t) + (Real.exp t : ℂ) ^ 2 * f t) t
  second : ∀ t, HasDerivAt c (-(drift β F Φ t : ℂ) * c t +
    shift β n ν t * C t - (2 * (1 + β ^ 2)) • (I * n * A t - twist Φ t * a t) +
    (Real.exp t : ℂ) ^ 2 * g t) t

variable {β K : ℝ} {F Φ : ℝ → ℝ} {n : ℤ} {ν : ℂ} {x y f g : ℝ → ℂ}

theorem scale_deriv (h : IsRadialProfile β K F Φ) (t : ℝ) :
    HasDerivAt (scale β Φ) (scale β Φ t * (-β * twist Φ t)) t := by
  have hd := ((h.phase.differentiable (by simp) _).hasDerivAt.comp (h := Real.exp) t
    (Real.hasDerivAt_exp t)).const_mul β
  apply hd.exp.congr_deriv
  simp only [scale, twist, Function.comp_apply]
  ring

theorem weighted_deriv (h : IsRadialProfile β K F Φ) (hx : Differentiable ℝ x) (t : ℝ) :
    HasDerivAt (weighted β Φ x)
      (drift β F Φ t * weighted β Φ x t + gradient β F Φ x t) t := by
  apply ((scale_deriv h t).ofReal_comp.fun_mul (hx t).hasDerivAt).congr_deriv
  simp only [gradient, weighted, drift, ofReal_sub, ofReal_mul, ofReal_neg]
  ring

private theorem gradient_deriv (h : IsRadialProfile β K F Φ) (hx : ContDiff ℝ 2 x)
    (n : ℤ) (ν : ℂ) (t : ℝ) :
    HasDerivAt (gradient β F Φ x) (-(drift β F Φ t : ℂ) * gradient β F Φ x t +
      shift β n ν t * weighted β Φ x t +
      scale β Φ t * (diagonal F Φ n ν x t + 2 * β * transport F Φ n x t)) t := by
  have hd : ContDiff ℝ 1 (deriv x) := hx.deriv'
  apply ((weighted_deriv h (hd.differentiable one_ne_zero) t).fun_sub
    ((h.slope_deriv t).ofReal_comp.fun_mul
      (weighted_deriv h (hx.differentiable (by decide)) t))).congr_deriv
  simp only [gradient, weighted, diagonal, transport, shift, drift, ofReal_sub, ofReal_pow,
    ofReal_mul]
  ring

theorem IsMode.weighted_system (m : IsMode β F Φ n ν x y f g)
    (h : IsRadialProfile β K F Φ) :
    WeightedSystem β F Φ n ν (weighted β Φ x) (sheared β Φ x y)
      (gradient β F Φ x) (phaseGradient β F Φ x y) (weighted β Φ f) (sheared β Φ f g) := by
  have hx := weighted_deriv h (m.radial.differentiable (by decide))
  have hy := weighted_deriv h (m.tangent.differentiable (by decide))
  have ha := gradient_deriv h m.radial n ν
  have hc := gradient_deriv h m.tangent n ν
  refine ⟨hx, ?_, ?_, ?_⟩
  · intro t
    apply ((hy t).fun_sub ((hx t).const_mul (β : ℂ))).congr_deriv
    unfold phaseGradient sheared
    ring
  · intro t
    apply (ha t).congr_deriv
    rw [sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp (m.first t).symm)]
    unfold phaseGradient sheared gradient weighted transport
    simp only [real_smul, ofReal_mul, ofReal_ofNat]
    ring
  intro t
  apply ((hc t).fun_sub ((ha t).const_mul (β : ℂ))).congr_deriv
  rw [sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp (m.first t).symm),
    sub_eq_iff_eq_add.mp (eq_sub_iff_add_eq.mpr (m.second t).symm)]
  unfold phaseGradient sheared gradient weighted transport
  simp only [real_smul, ofReal_mul, ofReal_ofNat, ofReal_add, ofReal_pow, ofReal_one]
  ring

end SpiralWave.CGL.Core
