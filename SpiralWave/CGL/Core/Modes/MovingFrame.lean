/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Frame

/-! # First and second derivatives in a moving CGL frame -/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Complex Function
open scoped ContDiff

variable {φ : ℝ → ℝ} {v : ℝ → ComplexState (ℝ^2)}

theorem component_smul_left (e : ℝ^2) (c : ℝ) (v : ComplexState (ℝ^2)) :
    component (c • e) v = c * component e v := by
  rw [map_smul, smul_apply, real_smul]

private theorem moving_components (hφ : Differentiable ℝ φ) (hv : Differentiable ℝ v)
    (t : ℝ) :
    HasDerivAt (fun s ↦ component (radial (φ s)) (v s))
      (deriv φ t * component (tangent (φ t)) (v t) + component (radial (φ t)) (deriv v t)) t ∧
    HasDerivAt (fun s ↦ component (tangent (φ s)) (v s))
      (-(deriv φ t * component (radial (φ t)) (v t)) + component (tangent (φ t)) (deriv v t)) t := by
  have hr := component_deriv ((radial_deriv _).scomp t (hφ t).hasDerivAt) (hv t).hasDerivAt
  have ht := component_deriv ((tangent_deriv _).scomp t (hφ t).hasDerivAt) (hv t).hasDerivAt
  rw [component_smul_left] at hr
  rw [component_smul_left, map_neg, neg_apply, mul_neg] at ht
  exact ⟨hr, ht⟩

theorem frame_derivatives (hφ : ContDiff ℝ 2 φ) (hv : ContDiff ℝ 2 v) (t : ℝ) :
    let R := component (radial (φ t))
    let T := component (tangent (φ t))
    let x := fun s ↦ component (radial (φ s)) (v s)
    let y := fun s ↦ component (tangent (φ s)) (v s)
    let a : ℂ := ↑(deriv φ t)
    let d : ℂ := ↑(deriv (deriv φ) t)
    R (deriv v t) = deriv x t - a * y t ∧
    T (deriv v t) = deriv y t + a * x t ∧
    R (deriv (deriv v) t) = deriv (deriv x) t - 2 * a * deriv y t - d * y t - a ^ 2 * x t ∧
    T (deriv (deriv v) t) = deriv (deriv y) t + 2 * a * deriv x t + d * x t - a ^ 2 * y t := by
  have hφ' : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hv' : ContDiff ℝ 1 (deriv v) := hv.deriv'
  have hd := moving_components (hφ.differentiable (by decide)) (hv.differentiable (by decide))
  have hd' := moving_components (hφ.differentiable (by decide)) (hv'.differentiable one_ne_zero) t
  have ha := (hφ'.differentiable one_ne_zero t).hasDerivAt.ofReal_comp
  have hr := (ha.fun_mul (hd t).2).fun_add hd'.1
  have ht := (ha.fun_mul (hd t).1).fun_neg.fun_add hd'.2
  dsimp only
  rw [funext fun s ↦ (hd s).1.deriv, funext fun s ↦ (hd s).2.deriv, hr.deriv, ht.deriv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end SpiralWave.CGL
