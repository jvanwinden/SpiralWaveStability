/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Vortex.Slope

/-! # The vortex system relative to the slopes of the exact translation -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open Complex
open scoped ComplexConjugate
open LogRadius

namespace Vortex
variable {K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile 0 K F Φ)

def orientation : Side → ℂ
  | .primal => I
  | .transpose => -I

theorem orientation_sq (side : Side) : orientation side ^ 2 = -1 := by cases side <;> simp [orientation]

theorem orientation_conj (side : Side) : conj (orientation side) = -orientation side := by
  cases side <;> simp [orientation]

theorem orientation_norm (side : Side) : ‖orientation side‖ = 1 := by cases side <;> simp [orientation]

def reduced (F : ℝ → ℝ) (X : ℝ → State) (t : ℝ) : State :=
  ((X t).1, ((X t).2.1 - radialSlope F t * (X t).1.1, (X t).2.2 + (X t).1.2))

def mismatch (side : Side) (P : ℝ) (x : Pair) : ℂ :=
  x.1 + orientation side * P * x.2

def velocity (P L : ℝ) (X : State) : Pair :=
  (↑(P + L) * X.1.1 + X.2.1, ↑(P - 1) * X.1.2 + X.2.2)

def force (side : Side) (P L : ℝ) (σ : ℂ) (X : State) : Pair :=
  (-(↑(P + L) * X.2.1) + σ * X.1.1 + 2 / (P : ℂ) * mismatch side P X.1,
    -(↑(P - 1) * X.2.2) + σ * X.1.2 - 2 * orientation side * mismatch side P X.1)

variable {side : Side} {ν : ℂ} {X : ℝ → State}
include h

theorem matrix_apply (side : Side) (ν : ℂ) (t : ℝ) (x : State) :
    let P := logSlope F t
    let r := Real.exp t
    let σ := ν * (r : ℂ) ^ 2
    matrix side 0 K F Φ ν t x =
      ((x.2.1 + P * x.1.1, x.2.2 + P * x.1.2),
      ((1 + 2 * (r : ℂ) ^ 2 * ↑(amp F t) ^ 2 + σ) * x.1.1 + 2 * orientation side * x.1.2 -
        P * x.2.1, -(2 * orientation side * x.1.1) + (1 + σ) * x.1.2 - P * x.2.2)) := by
  cases side <;> simp [matrix, Coeff.operator_apply, coeff, entries, exponent, Coeff.transpose,
    twist_zero h, orientation, -ofReal_exp]

theorem motion (m : Solution side 0 K F Φ ν X 0) (t : ℝ) :
    let P := logSlope F t
    let L := radialSlope F t
    let σ := ν * (Real.exp t : ℂ) ^ 2
    let Y := reduced F X t
    HasDerivAt (reduced F X) (velocity P L Y, force side P L σ Y) t := by
  intro P L σ Y
  have hd := m.homogeneous t
  rw [matrix_apply h] at hd
  obtain ⟨ha, hc, hp, hs⟩ := state_deriv hd
  have h₁ := hp.fun_sub ((radialSlope_deriv h t).ofReal_comp.fun_mul ha)
  have h₂ := hs.fun_add hc
  apply ((ha.prodMk hc).prodMk (h₁.prodMk h₂)).congr_deriv
  ext1
  · ext1 <;> simp only [velocity, Y, reduced, P, L, ofReal_sub, ofReal_one, ofReal_add] <;> ring
  have hn := ofReal_ne_zero.mpr (slope_pos h t).ne'
  ext1
  · simp only [force, Y, P, L, σ, reduced, mismatch, ofReal_add, ofReal_sub, ofReal_mul,
      ofReal_div, ofReal_pow, ofReal_one, ofReal_ofNat]
    field_simp
    ring
  simp only [force, Y, P, L, σ, reduced, mismatch, ofReal_sub, ofReal_one]
  linear_combination 2 * (logSlope F t : ℂ) * (X t).1.2 * orientation_sq side

end Vortex
end SpiralWave.CGL.Core.Translation
