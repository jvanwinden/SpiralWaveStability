/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Coupling
public import SpiralWave.CGL.Core.Coercivity
public import SpiralWave.CGL.Core.Modes.Weighted

/-! # Energy fluxes for the amplitude and phase equations -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core
open Complex LogRadius
open scoped InnerProductSpace

def amplitudeFlux (β : ℝ) (F Φ : ℝ → ℝ) (A a : ℝ → ℂ) (t : ℝ) :=
  ⟪a t, A t⟫_ℝ + drift β F Φ t * ‖A t‖ ^ 2 / 10 ^ 18

def phaseFlux (β : ℝ) (Φ : ℝ → ℝ) (A C c : ℝ → ℂ) (t : ℝ) :=
  ⟪c t, C t⟫_ℝ - 2 * (1 + β ^ 2) * twist Φ t * ⟪A t, C t⟫_ℝ

variable {β K : ℝ} {F Φ : ℝ → ℝ} {n : ℤ} {ν : ℂ} {A C a c f g : ℝ → ℂ}

private theorem pair_mul_self (z x : ℂ) : ⟪z * x, x⟫_ℝ = z.re * ‖x‖ ^ 2 := by
  rw [real_inner_comm, real_inner_eq_re_inner ℂ, ← smul_eq_mul, inner_smul_right,
    inner_self_eq_norm_sq_to_K]
  simp [sq]

private theorem pair_real_left (r : ℝ) (x y : ℂ) : ⟪(r : ℂ) * x, y⟫_ℝ = r * ⟪x, y⟫_ℝ :=
  real_inner_smul_left x y r

private theorem pair_real_right (r : ℝ) (x y : ℂ) : ⟪x, (r : ℂ) * y⟫_ℝ = r * ⟪x, y⟫_ℝ :=
  real_inner_smul_right x y r

theorem shift_re (β : ℝ) (n : ℤ) (ν : ℂ) (t : ℝ) :
    (shift β n ν t).re = (n : ℝ) ^ 2 + ν.re * Real.exp t ^ 2 := by
  simp [-ofReal_exp, shift, sq, mul_re, mul_im]

theorem mass_deriv {x z : ℝ → ℂ} {G : ℝ → ℝ} {t : ℝ}
    (hd : HasDerivAt x (G t * x t + z t) t) :
    HasDerivAt (fun s ↦ ‖x s‖ ^ 2)
      (2 * (G t * ‖x t‖ ^ 2 + ⟪z t, x t⟫_ℝ)) t := by
  simpa only [inner_add_right, pair_real_right, real_inner_self_eq_norm_sq,
    real_inner_comm (z t)] using hd.norm_sq

namespace WeightedSystem

theorem amplitude_flux (m : WeightedSystem β F Φ n ν A C a c 0 g)
    (h : IsRadialProfile β K F Φ) (t : ℝ) :
    HasDerivAt (amplitudeFlux β F Φ A a)
      (‖a t‖ ^ 2 + ((n : ℝ) ^ 2 + ν.re * Real.exp t ^ 2 +
        2 * Real.exp t ^ 2 * amp F t ^ 2) * ‖A t‖ ^ 2 -
      4 * β * twist Φ t * ⟪a t, A t⟫_ℝ + 2 * ⟪I * n * C t, A t⟫_ℝ -
      2 * twist Φ t * ⟪c t, A t⟫_ℝ +
      (deriv (drift β F Φ) t * ‖A t‖ ^ 2 +
        2 * drift β F Φ t * (drift β F Φ t * ‖A t‖ ^ 2 + ⟪a t, A t⟫_ℝ)) / 10 ^ 18) t := by
  have hd := (h.drift_deriv t).differentiableAt.hasDerivAt
  apply (((m.first t).inner ℝ (m.amplitude t)).fun_add
    ((hd.fun_mul (mass_deriv (m.amplitude t))).div_const _)).congr_deriv
  simp only [Pi.zero_apply, mul_zero, add_zero, inner_add_left, inner_add_right, inner_sub_left,
    neg_mul, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    pair_real_left, pair_real_right, pair_mul_self, add_re, shift_re]
  simp [-ofReal_exp, sq, mul_re, mul_im]
  ring

/-- Transferring the derivative off the amplitude replaces the large
term involving the twist by the smaller coupling coefficient. -/
theorem phase_flux (m : WeightedSystem β F Φ n ν A C a c f g)
    (h : IsRadialProfile β K F Φ) (t : ℝ) :
    HasDerivAt (phaseFlux β Φ A C c)
      (‖c t‖ ^ 2 + ((n : ℝ) ^ 2 + ν.re * Real.exp t ^ 2) * ‖C t‖ ^ 2 +
       ⟪(Real.exp t : ℂ) ^ 2 * g t, C t⟫_ℝ -
       2 * (1 + β ^ 2) * (⟪I * n * A t, C t⟫_ℝ + twist Φ t * ⟪A t, c t⟫_ℝ +
         coupling β K F Φ t * ⟪A t, C t⟫_ℝ)) t := by
  apply (((m.second t).inner ℝ (m.phase t)).fun_sub
    (((h.twist_coupling t).const_mul (2 * (1 + β ^ 2))).fun_mul
      ((m.amplitude t).inner ℝ (m.phase t)))).congr_deriv
  simp only [inner_add_left, inner_add_right, inner_sub_left, neg_mul, inner_neg_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, pair_real_left, pair_real_right,
    pair_mul_self, shift_re]
  ring

private theorem gradient_square (G : ℝ) (x z : ℂ) :
    0 ≤ G ^ 2 * ‖x‖ ^ 2 + 2 * G * ⟪z, x⟫_ℝ + ‖z‖ ^ 2 := by
  have he := real_inner_self_nonneg (x := G • x + z)
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm z x] at he
  linarith only [he]

theorem angular_pair_le (n : ℤ) (x y : ℂ) :
    |⟪I * n * x, y⟫_ℝ| ≤ |(n : ℝ)| * ‖x‖ * ‖y‖ := by
  simpa only [norm_mul, norm_I, norm_intCast, one_mul] using
    abs_real_inner_le_norm (I * n * x) y

/-- Scalar amplitude gap, retaining the two coupling terms and the
angular contribution. The estimate also applies to the rotation mode. -/
theorem amplitude_lower (m : WeightedSystem β F Φ n ν A C a c 0 g)
    (h : IsRadialProfile β K F Φ) (hb : |β| ≤ 1 / 65536) (hν : 0 ≤ ν.re) (t : ℝ) :
    ‖a t‖ ^ 2 / 2 + ((1 + Real.exp t) * ‖A t‖) ^ 2 / 10 ^ 19 +
      (n : ℝ) ^ 2 * ‖A t‖ ^ 2 -
      2 * |(n : ℝ)| * ‖C t‖ * ‖A t‖ -
      4 * |twist Φ t| * ‖A t‖ * (‖a t‖ + ‖c t‖) ≤
      deriv (amplitudeFlux β F Φ A a) t := by
  have ha : β * twist Φ t * ⟪a t, A t⟫_ℝ ≤ |twist Φ t| * (‖a t‖ * ‖A t‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
      (abs_real_inner_le_norm _ _) (abs_nonneg _) (abs_nonneg _)
  have hc : twist Φ t * ⟪c t, A t⟫_ℝ ≤ |twist Φ t| * (‖c t‖ * ‖A t‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  have hs : 0 ≤ ν.re * Real.exp t ^ 2 * ‖A t‖ ^ 2 := by positivity
  have ht : 0 ≤ |twist Φ t| * ‖A t‖ * ‖c t‖ := by positivity
  rw [(m.amplitude_flux h t).deriv]
  linarith only [ha, hc, hs, ht, (abs_le.mp (angular_pair_le n (C t) (A t))).1,
    gradient_square (drift β F Φ t) (A t) (a t), sq_nonneg ‖a t‖,
    mul_le_mul_of_nonneg_right (h.amplitude_coercive hb t) (sq_nonneg ‖A t‖)]

theorem phase_lower (m : WeightedSystem β F Φ n ν A C a c f g)
    (h : IsRadialProfile β K F Φ) (hb : |β| ≤ 1) (hν : 0 ≤ ν.re) (t : ℝ) :
    ‖c t‖ ^ 2 + (n : ℝ) ^ 2 * ‖C t‖ ^ 2 + ⟪(Real.exp t : ℂ) ^ 2 * g t, C t⟫_ℝ -
      2 * (1 + β ^ 2) * |(n : ℝ)| * ‖A t‖ * ‖C t‖ -
      4 * (|twist Φ t| * ‖A t‖ * ‖c t‖ + |coupling β K F Φ t| * ‖A t‖ * ‖C t‖) ≤
      deriv (phaseFlux β Φ A C c) t := by
  have hp : 0 ≤ 2 * (1 + β ^ 2) := by positivity
  have hu : 2 * (1 + β ^ 2) ≤ 4 := by nlinarith [sq_abs β, abs_nonneg β]
  have he (r : ℝ) (x y : ℂ) : 2 * (1 + β ^ 2) * (r * ⟪x, y⟫_ℝ) ≤
      4 * (|r| * (‖x‖ * ‖y‖)) := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp) ?_
    rw [abs_mul]
    exact mul_le_mul hu (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _))
      (by positivity) (by norm_num)
  rw [(m.phase_flux h t).deriv]
  linarith only [he (twist Φ t) (A t) (c t), he (coupling β K F Φ t) (A t) (C t),
    mul_le_mul_of_nonneg_left (abs_le.mp (angular_pair_le n (A t) (C t))).2 hp,
    show 0 ≤ ν.re * Real.exp t ^ 2 * ‖C t‖ ^ 2 by positivity]

end WeightedSystem
end SpiralWave.CGL.Core
