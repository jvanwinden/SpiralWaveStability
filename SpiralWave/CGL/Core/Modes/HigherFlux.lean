/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Modes.Flux

/-! # A strictly increasing energy flux in the higher modes -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core
open LogRadius
open scoped InnerProductSpace

/-- Auxiliary phase flux for controlling the tail past the decay scale. -/
def tailFlux (κ : ℝ) (C : ℝ → ℂ) (t : ℝ) := -(κ * Real.exp t) * ‖C t‖ ^ 2

def higherFlux (β K : ℝ) (F Φ : ℝ → ℝ) (A C a c : ℝ → ℂ) (t : ℝ) :=
  amplitudeFlux β F Φ A a t + phaseFlux β Φ A C c t + tailFlux |β * K| C t / 10 ^ 28

variable {β K : ℝ} {F Φ : ℝ → ℝ} {n : ℤ} {ν : ℂ} {A C a c : ℝ → ℂ}

theorem tail_deriv {κ : ℝ} (t : ℝ) (hc : HasDerivAt C (drift β F Φ t * C t + c t) t) :
    HasDerivAt (tailFlux κ C)
      ((-(κ * Real.exp t) - 2 * (κ * Real.exp t) * drift β F Φ t) * ‖C t‖ ^ 2 -
        2 * (κ * Real.exp t) * ⟪c t, C t⟫_ℝ) t := by
  apply ((((Real.hasDerivAt_exp t).const_mul κ).fun_neg).fun_mul
    (mass_deriv hc)).congr_deriv
  ring

theorem tail_lower (h : IsRadialProfile β K F Φ) (hb : |β| ≤ 1 / 65536) (t : ℝ)
    (hc : HasDerivAt C (drift β F Φ t * C t + c t) t) :
    (|β * K| * Real.exp t * ‖C t‖) ^ 2 / 4 - 100000 * ‖C t‖ ^ 2 - 4 * ‖c t‖ ^ 2 ≤
      deriv (tailFlux |β * K| C) t := by
  rw [(tail_deriv t hc).deriv]
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp (abs_real_inner_le_norm (c t) (C t))).2
    (show 0 ≤ |β * K| * Real.exp t by positivity)
  have he := h.drift_coercive hb t
  dsimp only at he
  linarith only [hu, mul_le_mul_of_nonneg_right he (sq_nonneg ‖C t‖),
    sq_nonneg (|β * K| * Real.exp t * ‖C t‖ - 4 * ‖c t‖)]

private theorem angular_lower {N b x y : ℝ} (hn : 2 ≤ N) (hb : |b| ≤ 1 / 10 ^ 40)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * (x - y) ^ 2 - (x ^ 2 + y ^ 2) / 10 ^ 30 ≤
      N ^ 2 * x ^ 2 + N ^ 2 * y ^ 2 - 2 * N * y * x - 2 * (1 + b ^ 2) * N * x * y := by
  have hb' : b ^ 2 ≤ 1 / 10 ^ 31 := by nlinarith [sq_abs b, abs_nonneg b]
  have hg : 0 ≤ (N + 2) * (x ^ 2 + y ^ 2) - (4 + 2 * b ^ 2) * x * y := by
    linarith only [sq_nonneg (x - y), mul_le_mul_of_nonneg_right hn
      (add_nonneg (sq_nonneg x) (sq_nonneg y)), mul_le_mul_of_nonneg_right hb' (mul_nonneg hx hy),
      mul_nonneg hx hy]
  linarith only [mul_nonneg (sub_nonneg.mpr hn) hg, sq_nonneg (x - y), mul_nonneg hx hy,
    mul_le_mul_of_nonneg_right hb' (mul_nonneg hx hy)]

private theorem errors_small {B x u v p z : ℝ}
    (hb' : B ≤ 1 / 10 ^ 40) (hx : 0 ≤ x)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hz : 0 ≤ z) :
    4 * (4097 * B * x * (u + v)) + 4 * (4097 * B * x * v + 3000000 * B * x * (p + z)) ≤
      (x ^ 2 + u ^ 2 + v ^ 2 + z ^ 2) / 10 ^ 31 + p ^ 2 / 10 ^ 31 := by
  have he (a : ℝ) (ha : 0 ≤ a) : B * x * a ≤ (x ^ 2 + a ^ 2) / 10 ^ 40 := by
    linarith only [sq_nonneg (x - a), mul_nonneg hx ha,
      mul_le_mul_of_nonneg_right hb' (mul_nonneg hx ha)]
  linarith only [he u hu, he v hv, he p hp, he z hz, sq_nonneg x, sq_nonneg u,
    sq_nonneg v, sq_nonneg p, sq_nonneg z]

private theorem coupling_errors (h : IsRadialProfile β K F Φ) (hb : |β| ≤ 1 / 10 ^ 40)
    (hb' : 0 < |β|) (t : ℝ) (x y u v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    4 * |twist Φ t| * x * (u + v) +
      4 * (|twist Φ t| * x * v + |coupling β K F Φ t| * x * y) ≤
      (((1 + Real.exp t) * x) ^ 2 + u ^ 2 + v ^ 2 + (|β * K| * Real.exp t * y) ^ 2) / 10 ^ 31 +
      y ^ 2 / 10 ^ 31 := by
  have hw : |twist Φ t| * x ≤ 4097 * |β| * ((1 + Real.exp t) * x) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((h.twist_over_radius (by linarith) t).trans ?_) hx
    gcongr
    linarith
  have he : |coupling β K F Φ t| * x * y ≤
      3000000 * |β| * ((1 + Real.exp t) * x) * (y + |β * K| * Real.exp t * y) := by
    have hc := mul_le_mul_of_nonneg_right (h.coupling_bound (by linarith) hb' t) (mul_nonneg hx hy)
    have hl := mul_le_mul_of_nonneg_left (envelope_le t)
      (show 0 ≤ 3000000 * |β| * (1 + Real.exp t) * x * y by positivity)
    linarith only [hc, hl]
  linarith only [he, mul_le_mul_of_nonneg_right hw (add_nonneg hu hv),
    mul_le_mul_of_nonneg_right hw hv, errors_small hb
      (show 0 ≤ (1 + Real.exp t) * x by positivity) hu hv hy
      (show 0 ≤ |β * K| * Real.exp t * y by positivity)]

namespace WeightedSystem

theorem higher_differentiable (m : WeightedSystem β F Φ n ν A C a c 0 0)
    (h : IsRadialProfile β K F Φ) (t : ℝ) : DifferentiableAt ℝ (higherFlux β K F Φ A C a c) t :=
  (((m.amplitude_flux h t).fun_add (m.phase_flux h t)).fun_add
    ((tail_deriv (κ := |β * K|) t (m.phase t)).div_const _)).differentiableAt

private theorem higher_deriv (m : WeightedSystem β F Φ n ν A C a c 0 0)
    (h : IsRadialProfile β K F Φ) (t : ℝ) :
    deriv (higherFlux β K F Φ A C a c) t =
      deriv (amplitudeFlux β F Φ A a) t + deriv (phaseFlux β Φ A C c) t +
      deriv (tailFlux |β * K| C) t / 10 ^ 28 :=
  (((m.amplitude_flux h t).differentiableAt.hasDerivAt.fun_add
    (m.phase_flux h t).differentiableAt.hasDerivAt).fun_add
    ((tail_deriv (κ := |β * K|) t (m.phase t)).differentiableAt.hasDerivAt.div_const _)).deriv

theorem higher_lower (m : WeightedSystem β F Φ n ν A C a c 0 0)
    (h : IsRadialProfile β K F Φ) (hb : |β| ≤ 1 / 10 ^ 40) (hb' : 0 < |β|)
    (hν : 0 ≤ ν.re) (hn : 2 ≤ |(n : ℝ)|) (t : ℝ) :
    (‖A t‖ ^ 2 + ‖C t‖ ^ 2) / 10 ^ 21 ≤ deriv (higherFlux β K F Φ A C a c) t := by
  have hb₀ : |β| ≤ 1 / 65536 := by linarith
  have hu := m.amplitude_lower h hb₀ hν t
  have hv := m.phase_lower h (by linarith) hν t
  simp only [Pi.zero_apply, mul_zero, inner_zero_left, add_zero] at hv
  have ht := tail_lower h hb₀ t (m.phase t)
  have he := coupling_errors h hb hb' t _ _ _ _ (norm_nonneg (A t)) (norm_nonneg (C t))
    (norm_nonneg (a t)) (norm_nonneg (c t))
  have hg := angular_lower hn hb (norm_nonneg (A t)) (norm_nonneg (C t))
  rw [sq_abs] at hg
  have hh : ‖A t‖ ^ 2 ≤ ((1 + Real.exp t) * ‖A t‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (Real.exp_pos _).le)) 2
  rw [m.higher_deriv h t]
  linarith only [hu, hv, ht, he, hg, hh, sq_nonneg ‖A t‖, sq_nonneg ‖a t‖, sq_nonneg ‖c t‖,
    sq_nonneg (|β * K| * Real.exp t * ‖C t‖), sq_nonneg (2 * ‖A t‖ - ‖C t‖),
    sq_nonneg (‖A t‖ - ‖C t‖)]

end WeightedSystem
end SpiralWave.CGL.Core
