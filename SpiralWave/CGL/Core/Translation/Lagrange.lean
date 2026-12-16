/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.System

/-! # The bilinear Lagrange identity in the translation mode -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open Complex

/-- Bilinear pairing between position components. -/
def dot (Z X : Pair) : ℂ := Z.1 * X.1 + Z.2 * X.2

def bracket (Z X : State) : ℂ := dot Z.1 X.2 - dot Z.2 X.1

theorem bracket_deriv {Z X : ℝ → State} {t : ℝ} {Y W : State}
    (hz : HasDerivAt Z Y t) (hx : HasDerivAt X W t) :
    HasDerivAt (fun s ↦ bracket (Z s) (X s))
      (bracket Y (X t) + bracket (Z t) W) t := by
  obtain ⟨hz₁, hz₂, hz₃, hz₄⟩ := state_deriv hz
  obtain ⟨hx₁, hx₂, hx₃, hx₄⟩ := state_deriv hx
  apply (((hz₁.fun_mul hx₃).fun_add (hz₂.fun_mul hx₄)).fun_sub
    ((hz₃.fun_mul hx₁).fun_add (hz₄.fun_mul hx₂))).congr_deriv
  unfold bracket dot
  ring

theorem Coeff.lagrange (B : Coeff) (Z X : State) (ν : ℂ) :
    bracket (B.transpose.operator 0 Z) X + bracket Z (B.operator ν X) =
      ν * dot Z.1 X.1 := by
  rw [operator_apply, operator_apply]
  simp only [transpose, bracket, dot, ofReal_add]
  ring

variable {β K : ℝ} {F Φ : ℝ → ℝ} {ν : ℂ} {X Z : ℝ → State} {f : ℝ → Pair}

theorem lagrange (hz : Solution .transpose β K F Φ 0 Z 0)
    (hx : Solution .primal β K F Φ ν X f) (t : ℝ) :
    HasDerivAt (fun s ↦ bracket (Z s) (X s))
      ((Real.exp t : ℂ) ^ 2 * dot (Z t).1 (ν • (X t).1 + f t)) t := by
  apply (bracket_deriv (hz.homogeneous t) (hx t)).congr_deriv
  rw [matrix, zero_mul, matrix]
  have he : coeff .transpose β K F Φ t = (coeff .primal β K F Φ t).transpose := rfl
  rw [he]
  have h := (coeff .primal β K F Φ t).lagrange (Z t) (X t) (ν * (Real.exp t : ℂ) ^ 2)
  have h₁ (x : Pair) (r : ℂ) : (r • x).1 = r * x.1 := rfl
  have h₂ (x : Pair) (r : ℂ) : (r • x).2 = r * x.2 := rfl
  simp only [forcing, bracket, dot, Prod.fst_add, Prod.snd_add, h₁, h₂,
    Prod.fst_zero, Prod.snd_zero] at h ⊢
  linear_combination h

theorem bracket_constant (hz : Solution .transpose β K F Φ 0 Z 0)
    (hx : Solution .primal β K F Φ 0 X 0) (s t : ℝ) :
    bracket (Z s) (X s) = bracket (Z t) (X t) := by
  have hd (t : ℝ) : HasDerivAt (fun r ↦ bracket (Z r) (X r)) 0 t := by
    simpa [dot] using lagrange hz hx t
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt)
    (fun r ↦ (hd r).deriv) s t

end SpiralWave.CGL.Core.Translation
