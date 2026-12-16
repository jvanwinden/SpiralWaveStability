/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Frame
public import SpiralWave.General.Fourier.CircleModes
public import SpiralWave.General.Periodic.PeriodicInversion

/-! # Fourier reduction of the CGL Bloch equation -/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Complex Function
open scoped ContDiff

variable {v b : ℝ → ComplexState (ℝ^2)}

def radialPart (hv : Continuous v) : C(ℝ, ℂ) :=
  ⟨fun θ ↦ component (radial θ) (v θ),
    (component.continuous.comp radial_smooth.continuous).clm_apply hv⟩

def tangentPart (hv : Continuous v) : C(ℝ, ℂ) :=
  ⟨fun θ ↦ component (tangent θ) (v θ),
    (component.continuous.comp
      (show Continuous tangent from angularDirection.continuous.comp radial_smooth.continuous)).clm_apply hv⟩

theorem radialPart_periodic (hv : Continuous v) (hp : Periodic v (2 * Real.pi)) :
    Periodic (radialPart hv) (2 * Real.pi) := by
  intro θ
  simp only [radialPart, ContinuousMap.coe_mk, radial_periodic θ, hp θ]

theorem tangentPart_periodic (hv : Continuous v) (hp : Periodic v (2 * Real.pi)) :
    Periodic (tangentPart hv) (2 * Real.pi) := by
  intro θ
  simp only [tangentPart, ContinuousMap.coe_mk, tangent, radial_periodic θ, hp θ]

/-- Differentiation in the rotating basis has symbol `i n + J`. -/
private theorem derivative_modes (hv : Differentiable ℝ v) (hv' : Continuous (deriv v))
    (hp : Periodic v (2 * Real.pi)) (n : ℤ) :
    circleMode n (radialPart hv') =
      I * n * circleMode n (radialPart hv.continuous) - circleMode n (tangentPart hv.continuous) ∧
    circleMode n (tangentPart hv') =
      I * n * circleMode n (tangentPart hv.continuous) + circleMode n (radialPart hv.continuous) := by
  have hr := circleMode_deriv (radialPart_periodic hv.continuous hp)
    (g := tangentPart hv.continuous + radialPart hv')
    (fun t ↦ component_deriv (radial_deriv t) (hv t).hasDerivAt) n
  have ht := circleMode_deriv (tangentPart_periodic hv.continuous hp)
    (g := -radialPart hv.continuous + tangentPart hv') (by
      intro t
      have hd := component_deriv (tangent_deriv t) (hv t).hasDerivAt
      rw [map_neg, neg_apply] at hd
      exact hd) n
  rw [map_add] at hr
  rw [map_add, map_neg] at ht
  exact ⟨by linear_combination hr, by linear_combination ht⟩

variable {β K ξ ζ : ℝ} {μ : ℂ}

private theorem projected_equations (hK : K ^ 2 ≤ 1)
    (h : IsBlochResolventSolution (cgl_f β) cgl_D K (frequency β K) (wave K) ξ ζ μ v b)
    (hb : Continuous b) (hv : Continuous v) (hv' : Continuous (deriv v))
    (hv'' : Continuous (deriv (deriv v))) :
    radialPart hb =
      (K : ℂ) ^ 2 • radialPart hv'' + (frequency β K : ℂ) • radialPart hv' +
        ((1 - 3 * (1 - (K : ℂ) ^ 2)) • radialPart hv +
          (frequency β K : ℂ) • tangentPart hv) +
        (2 * K * ξ * I) • radialPart hv' - ((ξ : ℂ) ^ 2 + (ζ : ℂ) ^ 2) • radialPart hv -
        μ • radialPart hv ∧
    tangentPart hb =
      (K : ℂ) ^ 2 • tangentPart hv'' + (frequency β K : ℂ) • tangentPart hv' +
        ((-(3 * (frequency β K : ℂ))) • radialPart hv + (K : ℂ) ^ 2 • tangentPart hv) +
        (2 * K * ξ * I) • tangentPart hv' - ((ξ : ℂ) ^ 2 + (ζ : ℂ) ^ 2) • tangentPart hv -
        μ • tangentPart hv := by
  have he (t : ℝ) := h.equation t
  simp only [cgl_D, LinearMap.baseChange_id, LinearMap.id_apply, iteratedDeriv_succ,
    iteratedDeriv_zero] at he
  have hl (t : ℝ) := component_linearization β (Real.sqrt (1 - K ^ 2)) t (v t)
  simp only [Real.sq_sqrt (sub_nonneg.mpr hK), ofReal_sub, ofReal_one, ofReal_pow,
    sub_sub_cancel] at hl
  constructor <;> ext1 t <;>
    simp only [radialPart, tangentPart, ContinuousMap.coe_mk, add_apply, sub_apply,
      smul_apply, smul_eq_mul, ← he t,
      map_sub, map_add, component_smul, map_smul, frequency, ofReal_mul, ofReal_sub,
      ofReal_one, ofReal_add, ofReal_pow, ← mul_assoc]
  · rw [← (hl t).1]
    rfl
  · rw [← (hl t).2]
    rfl

/-- Scalar shift in the mode equations. -/
def shift (Ω p ζ : ℝ) (μ : ℂ) (n : ℤ) : ℂ :=
  μ + (p : ℂ) ^ 2 + (ζ : ℂ) ^ 2 - Ω * n * I

theorem bloch_modes (hK : K ^ 2 ≤ 1)
    (h : IsBlochResolventSolution (cgl_f β) cgl_D K (frequency β K) (wave K) ξ ζ μ v b)
    (hb : Continuous b) (n : ℤ) :
    let A := circleMode n (radialPart h.smooth.continuous)
    let B := circleMode n (tangentPart h.smooth.continuous)
    let p := ξ + n * K
    let z := shift (frequency β K) p ζ μ n
    (z + 2 * ↑(1 - K ^ 2 : ℝ)) * A + (2 * K * p * I) * B = -circleMode n (radialPart hb) ∧
    (2 * β * ↑(1 - K ^ 2 : ℝ) - 2 * K * p * I) * A + z * B =
      -circleMode n (tangentPart hb) := by
  have hv := h.smooth.differentiable (by decide)
  have hc : ContDiff ℝ 1 (deriv v) := h.smooth.deriv'
  have hv' := hc.differentiable one_ne_zero
  have hv'' := hc.continuous_deriv (by decide)
  obtain ⟨hr, ht⟩ := projected_equations hK h hb hv.continuous hv'.continuous hv''
  obtain ⟨hr₁, ht₁⟩ := derivative_modes hv hv'.continuous h.periodic n
  obtain ⟨hr₂, ht₂⟩ := derivative_modes hv' hv'' (periodic_deriv h.periodic) n
  dsimp only [shift, frequency]
  rw [hr, ht]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hr₂, ht₂, hr₁, ht₁, frequency]
  push_cast
  constructor <;> ring_nf <;> rw [I_sq] <;> ring

end SpiralWave.CGL
