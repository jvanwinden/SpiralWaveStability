/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Propagation.Bound

/-! # An integrable bound on the errors in the two phase equations -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate
open Filter Set
open scoped Topology

variable {β K t : ℝ} {ν : ℂ} {F Φ : ℝ → ℝ} {X : ℝ → State} {side : Side}

def errorPrimitive (β K : ℝ) (ν : ℂ) (X : ℝ → State) (t : ℝ) :=
  10 ^ 5 * costIntegral β K ν t - 10 * cost β K ν t * scaledFlux X t

namespace ExteriorSolution
variable (m : ExteriorSolution side β K F Φ ν X)
include m

theorem errorPrimitive_diff (t : ℝ) : DifferentiableAt ℝ (errorPrimitive β K ν X) t :=
  (((costIntegral_deriv β K ν t).const_mul ((10 : ℝ) ^ 5)).fun_sub
    ((((cost_deriv β K ν t).choose_spec.2).const_mul 10).fun_mul (m.scaled_deriv t))).differentiableAt

private theorem errorPrimitive_lower (ht : 400 ≤ t) :
    10 * cost β K ν t * (1 + exp t ^ 2 * deriv (fun s ↦ flux 1 (X s)) t) ≤
      deriv (errorPrimitive β K ν X) t := by
  obtain ⟨d, hd, he⟩ := cost_deriv β K ν t
  have hh := ((costIntegral_deriv β K ν t).const_mul ((10 : ℝ) ^ 5)).fun_sub
    ((he.const_mul 10).fun_mul (m.scaled_deriv t))
  unfold errorPrimitive
  rw [hh.deriv]
  linarith only [mul_le_mul_of_nonneg_right hd (m.nonnegative ht),
    mul_le_mul_of_nonneg_left (m.bound ht) (cost_pos β K ν t).le, cost_pos β K ν t]

private theorem errorPrimitive_abs (ht : 400 ≤ t) (hu : t ≤ cutoff β K ν - 50) :
    |errorPrimitive β K ν X t| ≤ 1 / 10 ^ 12 := by
  have hv : t ≤ cutoff β K 0 + 1 := by linarith only [hu, cutoff_le m.wave ν]
  have hc := mul_le_mul (cost_small m.wave m.small ht hu) (m.bound ht)
    (m.nonnegative ht) (by norm_num)
  unfold errorPrimitive costIntegral
  apply abs_le.mpr
  constructor <;> linarith only [hc, integrated_lower ht β,
    integrated_upper m.profile m.positive m.small hv, shiftMass_small m.wave hu,
    shiftMass_nonneg β K ν t, mul_nonneg (cost_pos β K ν t).le (m.nonnegative ht)]

theorem errorPrimitive_increment {a b : ℝ} (ha : 400 ≤ a) (hab : a ≤ b) (hb : b ≤ cutoff β K ν - 50) :
    errorPrimitive β K ν X b - errorPrimitive β K ν X a ≤ 1 / 10 ^ 10 := by
  linarith only [(abs_le.mp (m.errorPrimitive_abs ha (hab.trans hb))).1,
    (abs_le.mp (m.errorPrimitive_abs (ha.trans hab) hb)).2]

private theorem scaled_component {x : ℝ} (ht : 400 ≤ t)
    (he : x ^ 2 ≤ energy (exp t) (decayScale β K t) (X t)) :
    exp t * x ≤ 1 + exp t ^ 2 * deriv (fun s ↦ flux 1 (X s)) t := by
  have hu : x ^ 2 ≤ 2 * deriv (fun s ↦ flux 1 (X s)) t := by linarith only [he, m.lower ht]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (exp t)), sq_nonneg (exp t * x - 1)]

omit m in
private theorem error_norm {B : Coeff} {r q δ : ℝ} (h : Exterior B β r q δ)
    (hq : q ≤ 1) (ν A C s : ℂ) :
    let d := δ + (q ^ 2 + ‖ν‖ * r ^ 2)
    ‖(B.H * C + B.u * A : ℂ)‖ +
      ‖B.S * A + (B.V + ν * (r : ℂ) ^ 2 - exponent β ^ 2) * C - B.H * s‖ ≤
      3 * d * (‖C‖ + r * ‖A‖ + ‖s‖) := by
  intro d
  have hd : δ ≤ d := le_add_of_nonneg_right (by positivity)
  have hn := h.scale.le.trans hd
  have hr := zero_le_one.trans h.radius
  have he : ‖B.V + ν * (r : ℂ) ^ 2 - exponent β ^ 2‖ ≤ d := by
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_real, norm_eq_abs, abs_of_nonneg hr]
    unfold d
    linarith only [h.phase_error]
  have hu : ‖B.S‖ ≤ 2 * d * r := by
    refine h.S.trans ?_
    linarith only [mul_le_mul (mul_le_mul_of_nonneg_right hd hr) (by linarith : 1 + q ≤ 2)
      (by linarith [h.decay]) (by positivity)]
  have hh : ‖(B.H : ℂ)‖ ≤ d := by
    rw [Complex.norm_real, norm_eq_abs]
    exact h.slope.trans hd
  have hv : ‖(B.u : ℂ)‖ ≤ d * r := by
    rw [Complex.norm_real, norm_eq_abs]
    exact h.u.trans (mul_le_mul_of_nonneg_right hd hr)
  refine (add_le_add (norm_add_le _ _) ((norm_sub_le _ _).trans
    (add_le_add_left (norm_add_le _ _) _))).trans ?_
  simp only [norm_mul] at *
  linarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg C),
    mul_le_mul_of_nonneg_right hh (norm_nonneg s), mul_le_mul_of_nonneg_right hv (norm_nonneg A),
    mul_le_mul_of_nonneg_right hu (norm_nonneg A), mul_le_mul_of_nonneg_right he (norm_nonneg C),
    mul_nonneg hn (norm_nonneg C), mul_nonneg hn (norm_nonneg s)]

theorem phase_errors (ht : 400 ≤ t) (hu : t ≤ cutoff β K ν - 50) :
    ∃ f g : ℂ, HasDerivAt (fun s ↦ (X s).1.2) ((X t).2.2 + f) t ∧
      HasDerivAt (fun s ↦ (X s).2.2) (exponent β ^ 2 * (X t).1.2 + g) t ∧
      exp t * (‖f‖ + ‖g‖) ≤ deriv (errorPrimitive β K ν X) t := by
  let B := coeff side β K F Φ t
  let f := (B.H : ℂ) * (X t).1.2 + B.u * (X t).1.1
  let g := B.S * (X t).1.1 + (B.V + ν * (exp t : ℂ) ^ 2 - exponent β ^ 2) * (X t).1.2 -
    B.H * (X t).2.2
  obtain ⟨_, hc, _, hs⟩ := state_deriv (m.equation.homogeneous t)
  refine ⟨f, g, hc.congr_deriv ?_, hs.congr_deriv ?_, ?_⟩
  · rw [matrix, Coeff.operator_apply]
    unfold f B
    ring
  · rw [matrix, Coeff.operator_apply]
    unfold g B
    ring
  have hq : decayScale β K t ≤ 1 := by
    have hh := shiftMass_small m.wave hu
    rw [shiftMass_eq] at hh
    nlinarith only [hh, mul_nonneg (norm_nonneg ν) (sq_nonneg (exp t))]
  have he : ‖f‖ + ‖g‖ ≤ 3 * cost β K ν t *
      (‖(X t).1.2‖ + exp t * ‖(X t).1.1‖ + ‖(X t).2.2‖) := by
    rw [cost, shiftMass_eq]
    exact error_norm (exterior m.profile m.positive m.small' (by linarith : 200 ≤ t) side)
      hq ν _ _ _
  refine (mul_le_mul_of_nonneg_left he (exp_pos t).le).trans (le_trans ?_ (m.errorPrimitive_lower ht))
  rw [mul_left_comm, mul_assoc (3 : ℝ), mul_assoc (10 : ℝ)]
  have h₁ := energy_lower (exp t) (decayScale β K t) (X t)
  have h₂ : (exp t * ‖(X t).1.1‖) ^ 2 ≤ energy (exp t) (decayScale β K t) (X t) := by
    rw [mul_pow, energy]
    exact le_add_of_nonneg_left (add_nonneg (mass_nonneg _) (mul_nonneg (by positivity) (mass_nonneg _)))
  unfold mass at h₁
  have h₃ := m.scaled_component (x := ‖(X t).1.2‖) ht (by
    linarith only [h₁, sq_nonneg ‖(X t).2.1‖, sq_nonneg ‖(X t).2.2‖, sq_nonneg ‖(X t).1.1‖])
  have h₄ := m.scaled_component (x := ‖(X t).2.2‖) ht (by
    linarith only [h₁, sq_nonneg ‖(X t).2.1‖, sq_nonneg ‖(X t).1.2‖, sq_nonneg ‖(X t).1.1‖])
  rw [mul_left_comm 3, mul_left_comm 10]
  apply mul_le_mul_of_nonneg_left _ (cost_pos _ _ _ _).le
  linarith only [h₃, h₄, m.scaled_component ht h₂, mul_nonneg (exp_pos t).le (norm_nonneg (X t).1.2)]

end ExteriorSolution
end SpiralWave.CGL.Core.Translation
