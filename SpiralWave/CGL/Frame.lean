/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Basic

/-! # The rotating orthonormal frame in the complexified state plane -/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Complex Function
open scoped ContDiff RealInnerProductSpace TensorProduct

/-- Pair a complexified vector with a real direction, complex linearly. -/
def component : ℝ^2 →L[ℝ] ComplexState (ℝ^2) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u ↦ ((ofRealCLM.comp (innerSL ℝ u)).toLinearMap.liftBaseChange
      ℂ).toContinuousLinearMap
    map_add' := by
      intro u v
      ext z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add _ x y, hx, hy, map_add _ x y]
      | tmul a x => simp
    map_smul' := by
      intro c u
      ext z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add _ x y, hx, hy, map_add _ x y]
      | tmul a x => simp [real_smul]; ring }

@[simp] theorem component_real (u v : ℝ^2) :
    component u (realToComplex v) = (⟪u, v⟫ : ℂ) := by
  simp [component, realToComplex_eq]

theorem component_smul (e : ℝ^2) (c : ℝ) (v : ComplexState (ℝ^2)) :
    component e (c • v) = c * component e v := by
  rw [(component e).map_smul_of_tower, real_smul]

theorem component_deriv {e : ℝ → ℝ^2} {v : ℝ → ComplexState (ℝ^2)}
    {t : ℝ} {e' : ℝ^2} {v' : ComplexState (ℝ^2)}
    (he : HasDerivAt e e' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ component (e s) (v s))
      (component e' (v t) + component (e t) v') t := by
  let L : ℝ^2 →L[ℝ] ComplexState (ℝ^2) →L[ℝ] ℂ :=
    (ContinuousLinearMap.restrictScalarsL ℂ (ComplexState (ℝ^2)) ℂ ℝ ℝ).comp component
  rw [add_comm]
  exact ContinuousLinearMap.hasDerivAt_of_bilinear (B := L) (u := e) (v := v)
    (u' := e') (v' := v') (fun _ ↦ he) (fun _ ↦ hv)

private theorem real_expansion (θ : ℝ) (x : ℝ^2) :
    x = ⟪radial θ, x⟫ • radial θ + ⟪tangent θ, x⟫ • tangent θ := by
  ext i
  fin_cases i <;>
    simp [radial, tangent, angularDirection_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
  · linear_combination -x 0 * (Real.cos_sq_add_sin_sq θ)
  · linear_combination -x 1 * (Real.cos_sq_add_sin_sq θ)

theorem frame_expansion (θ : ℝ) (z : ComplexState (ℝ^2)) :
    z = component (radial θ) z • realToComplex (radial θ) +
      component (tangent θ) z • realToComplex (tangent θ) := by
  have hr (v : ℝ^2) : realToComplex v =
      component (radial θ) (realToComplex v) • realToComplex (radial θ) +
        component (tangent θ) (realToComplex v) • realToComplex (tangent θ) := by
    rw [component_real, component_real, coe_smul, coe_smul, ← map_smul, ← map_smul, ← map_add]
    exact congrArg realToComplex (real_expansion _ _)
  conv_lhs => rw [← complex_vector_decompose z, hr, hr (vectorIm z)]
  conv_rhs => rw [← complex_vector_decompose z]
  simp only [map_add, map_smul, smul_eq_mul, add_smul, smul_add, smul_smul]
  abel

theorem linearization_radial (β a θ : ℝ) :
    fderiv ℝ (cgl_f β) (a • radial θ) (radial θ) =
      (1 - 3 * a ^ 2) • radial θ - (3 * β * a ^ 2) • tangent θ := by
  rw [linearization]
  simp only [norm_smul, radial_norm, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, real_inner_self_eq_norm_sq, one_pow, map_smul, tangent]
  module

theorem linearization_tangent (β a θ : ℝ) :
    fderiv ℝ (cgl_f β) (a • radial θ) (tangent θ) =
      (β * a ^ 2) • radial θ + (1 - a ^ 2) • tangent θ := by
  rw [linearization]
  simp only [norm_smul, radial_norm, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, radial_tangent, mul_zero, zero_smul, add_zero, turn_tangent]
  module

theorem component_linearization (β a θ : ℝ) (v : ComplexState (ℝ^2)) :
    let L := complexify (fderiv ℝ (cgl_f β) (a • radial θ))
    let R := component (radial θ)
    let T := component (tangent θ)
    R (L v) = (1 - 3 * ↑(a ^ 2)) * R v + β * ↑(a ^ 2) * T v ∧
      T (L v) = -(3 * β * ↑(a ^ 2)) * R v + (1 - ↑(a ^ 2)) * T v := by
  dsimp only
  have htr : ⟪tangent θ, radial θ⟫ = 0 := (real_inner_comm _ _).trans (radial_tangent θ)
  have he := congrArg (complexify (fderiv ℝ (cgl_f β) (a • radial θ))) (frame_expansion θ v)
  rw [he]
  simp only [map_add, map_smul, complexify_realToComplex, linearization_radial,
    linearization_tangent, component_real, inner_sub_right, component_smul,
    real_inner_smul_right, real_inner_self_eq_norm_sq, tangent_norm, radial_norm,
    radial_tangent, htr, smul_eq_mul]
  push_cast
  constructor <;> ring

end SpiralWave.CGL
