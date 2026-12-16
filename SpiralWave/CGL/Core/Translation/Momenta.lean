/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Modes.Weighted
public import SpiralWave.CGL.Core.Translation.System

/-! # The translation variables for a solution of the weighted system -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Complex

def state (β : ℝ) (F Φ : ℝ → ℝ) (A C a c : ℝ → ℂ) (t : ℝ) : State :=
  ((A t, C t), (a t - momentum β F Φ t * A t,
    c t - momentum β F Φ t * C t - ↑(2 * (1 + β ^ 2) * twist Φ t : ℝ) * A t))

variable {β K : ℝ} {F Φ : ℝ → ℝ} {ν : ℂ} {A C a c f g : ℝ → ℂ}

private theorem momentum_deriv (h : IsRadialProfile β K F Φ) (t : ℝ) :
    HasDerivAt (momentum β F Φ)
      (β ^ 2 - (β * K) ^ 2 * Real.exp t ^ 2 + (1 + β ^ 2) * β ^ 2 * logSlope F t ^ 2 -
      (drift β F Φ t + (1 + β ^ 2) * logSlope F t) * momentum β F Φ t) t := by
  apply (h.momentum_deriv_log t).congr_deriv
  unfold momentum drift
  ring

private theorem drift_eq (β : ℝ) (F Φ : ℝ → ℝ) (t : ℝ) :
    drift β F Φ t = (1 + β ^ 2) * logSlope F t - momentum β F Φ t := by
  unfold drift momentum
  ring

private theorem state_first (h : IsRadialProfile β K F Φ)
    (m : WeightedSystem β F Φ 1 ν A C a c f g) (t : ℝ) :
    let X := state β F Φ A C a c
    let B := coeff .primal β K F Φ t
    HasDerivAt (fun s ↦ (X s).2.1) ((B.U + ν * ↑(Real.exp t) ^ 2) * A t + B.R * C t -
      ↑(B.H + B.e : ℝ) * (X t).2.1 - B.v * (X t).2.2 + (Real.exp t : ℂ) ^ 2 * f t) t := by
  apply ((m.first t).fun_sub ((momentum_deriv h t).ofReal_comp.fun_mul
    (m.amplitude t))).congr_deriv
  simp only [coeff, entries, state, shift, phase_potential, drift_eq, momentum, Int.cast_one,
    real_smul, ofReal_add, ofReal_mul, ofReal_sub, ofReal_pow, ofReal_one, ofReal_ofNat]
  ring

private theorem state_second (h : IsRadialProfile β K F Φ)
    (m : WeightedSystem β F Φ 1 ν A C a c f g) (t : ℝ) :
    let X := state β F Φ A C a c
    let B := coeff .primal β K F Φ t
    HasDerivAt (fun s ↦ (X s).2.2) (B.S * A t + (B.V + ν * ↑(Real.exp t) ^ 2) * C t -
      B.H * (X t).2.2 + (Real.exp t : ℂ) ^ 2 * g t) t := by
  apply (((m.second t).fun_sub ((momentum_deriv h t).ofReal_comp.fun_mul (m.phase t))).fun_sub
    (((h.twist_coupling t).const_mul (2 * (1 + β ^ 2))).ofReal_comp.fun_mul
      (m.amplitude t))).congr_deriv
  simp only [coeff, entries, state, shift, phase_potential, drift_eq, momentum, coupling,
    Int.cast_one, real_smul, ofReal_add, ofReal_mul, ofReal_sub, ofReal_pow, ofReal_one, ofReal_ofNat]
  ring

theorem solution_of_weighted (h : IsRadialProfile β K F Φ)
    (m : WeightedSystem β F Φ 1 ν A C a c f g) :
    Solution .primal β K F Φ ν (state β F Φ A C a c) (fun t ↦ (f t, g t)) := by
  intro t
  let X := state β F Φ A C a c
  let B := coeff .primal β K F Φ t
  have ha : HasDerivAt A ((X t).2.1 + ↑(B.H + B.d : ℝ) * A t) t := by
    apply (m.amplitude t).congr_deriv
    simp only [X, B, state, coeff, entries, drift_eq, ofReal_sub, add_zero]
    ring
  have hc : HasDerivAt C ((X t).2.2 + B.H * C t + B.u * A t) t := by
    apply (m.phase t).congr_deriv
    simp only [X, B, state, coeff, entries, drift_eq, ofReal_sub]
    ring
  rw [matrix, Coeff.operator_apply, forcing, Prod.mk_add_mk, add_zero]
  exact (ha.prodMk hc).prodMk ((state_first h m t).prodMk (state_second h m t))

end SpiralWave.CGL.Core.Translation
