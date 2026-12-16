/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Exterior.Flux

/-! # Mass and flux estimates in the exterior -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate

variable {β K t : ℝ} {F Φ : ℝ → ℝ} {side : Side} {X : ℝ → State} {ν : ℂ} {f : ℝ → Pair}

theorem Solution.mass_diff (m : Solution side β K F Φ ν X f) :
    Differentiable ℝ (fun t ↦ mass (X t).1) := fun t ↦ (mass_deriv (m t)).differentiableAt

theorem Solution.flux_diff (m : Solution side β K F Φ ν X f) (ζ : ℂ) :
    Differentiable ℝ (fun t ↦ flux ζ (X t)) := fun t ↦ (flux_deriv ζ (m t)).differentiableAt

private theorem position_bound {B : Coeff} {r q δ : ℝ} (he : Exterior B β r q δ)
    (X : State) (σ : ℂ) :
    |(herm X.1 (B.operator σ X).1).re - flux 1 X| ≤
      mass X.1 + δ * r * ‖X.1.1‖ * (‖X.1.1‖ + ‖X.1.2‖) := by
  have hh : |B.H| ≤ 1 := he.slope.trans (by linarith [he.small])
  have hr := zero_le_one.trans he.radius
  have hd := he.scale
  have h₁ : herm X.1 (B.operator σ X).1 - herm X.1 X.2 =
      (B.H : ℂ) * ↑(mass X.1) +
        conj X.1.1 * (B.d * X.1.1) + conj X.1.2 * (B.u * X.1.1) := by
    rw [Coeff.operator_apply, ← herm_self]
    simp only [herm, Complex.ofReal_add]
    ring
  rw [flux, one_mul, ← Complex.sub_re, h₁]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  simp only [norm_mul, Complex.norm_real, norm_eq_abs, Complex.norm_conj, abs_of_nonneg (mass_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_right hh (mass_nonneg X.1),
    mul_le_mul_of_nonneg_right he.d (sq_nonneg ‖X.1.1‖),
    mul_le_mul_of_nonneg_right he.u (show 0 ≤ ‖X.1.1‖ * ‖X.1.2‖ by positivity)]

namespace Solution
variable (h : IsRadialProfile β K F Φ) (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 12)
  (ht : 200 ≤ t)
include h hb hs ht

theorem right_mass_error (m : Solution side β K F Φ ν X f) :
    |deriv (fun s ↦ mass (X s).1) t / 2 - flux 1 (X t)| ≤
      mass (X t).1 + errorScale β t * exp t * ‖(X t).1.1‖ * (‖(X t).1.1‖ + ‖(X t).1.2‖) := by
  rw [(mass_deriv (m t)).deriv, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Prod.fst_add, forcing, add_zero]
  exact position_bound (exterior h hb hs ht side) _ _

theorem right_mass (m : Solution side β K F Φ ν X f) :
    |deriv (fun s ↦ mass (X s).1) t| ≤ 10 * energy (exp t) (decayScale β K t) (X t) := by
  have he := abs_le.mp (m.right_mass_error h hb hs ht)
  have hu := abs_le.mp (show |flux 1 (X t)| ≤ energy (exp t) (decayScale β K t) (X t) / 2
    from by linarith only [flux_energy (exp t) (decayScale β K t) (X t)])
  have h₁ := mul_le_mul_of_nonneg_right (errorScale_small hs ht)
    (show 0 ≤ exp t * ‖(X t).1.1‖ * (‖(X t).1.1‖ + ‖(X t).1.2‖) by positivity)
  have h₂ : mass (X t).1 + exp t ^ 2 * ‖(X t).1.1‖ ^ 2 ≤
      energy (exp t) (decayScale β K t) (X t) := by
    unfold energy
    linarith only [mass_nonneg (X t).2, mul_nonneg (sq_nonneg (decayScale β K t))
      (mass_nonneg (X t).1)]
  have h₃ : exp t * ‖(X t).1.1‖ * (‖(X t).1.1‖ + ‖(X t).1.2‖) ≤
      mass (X t).1 + exp t ^ 2 * ‖(X t).1.1‖ ^ 2 := by
    unfold mass
    linarith only [sq_nonneg (exp t * ‖(X t).1.1‖ - ‖(X t).1.1‖),
      sq_nonneg (exp t * ‖(X t).1.1‖ - ‖(X t).1.2‖), sq_nonneg ‖(X t).1.1‖, sq_nonneg ‖(X t).1.2‖]
  apply abs_le.mpr
  constructor <;> linarith only [he.1, he.2, hu.1, hu.2, h₁, h₂, h₃,
    mul_nonneg (sq_nonneg (exp t)) (sq_nonneg ‖(X t).1.1‖), energy_nonneg (exp t)
      (decayScale β K t) (X t)]

theorem right_flux (m : Solution side β K F Φ ν X f) (hν : 0 ≤ ν.re) :
    (1 - 20 * errorScale β t) * energy (exp t) (decayScale β K t) (X t) +
      exp t ^ 2 * (herm (X t).1 (f t)).re ≤ deriv (fun s ↦ flux 1 (X s)) t := by
  have he := m.exterior_flux h hb hs ht (ζ := 1) rfl (by norm_num)
  rw [Complex.one_im, abs_zero, mul_zero, zero_mul, sub_zero, one_mul, one_mul] at he
  exact le_trans (add_le_add_left (le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg hν (sq_nonneg _)) (mass_nonneg _))) _) he

theorem right_lower (m : Solution side β K F Φ ν X 0) (hν : 0 ≤ ν.re) :
    (1 - 20 * errorScale β t) * energy (exp t) (decayScale β K t) (X t) ≤
      deriv (fun s ↦ flux 1 (X s)) t := by
  simpa [herm] using m.right_flux h hb hs ht hν

theorem right_rotated (m : Solution side β K F Φ ν X 0) (hν : 0 ≤ ν.re) :
    energy (exp t) (decayScale β K t) (X t) / 2 + ‖ν‖ * exp t ^ 2 * mass (X t).1 ≤
      deriv (fun s ↦ flux (rotateShift ν) (X s)) t := by
  have he := m.exterior_flux h hb hs ht (rotateShift_re _) (rotateShift_norm ν)
  have hz : herm (X t).1 ((0 : ℝ → Pair) t) = 0 := by simp [herm]
  rw [hz, mul_zero, Complex.zero_re, mul_zero, add_zero] at he
  refine le_trans (add_le_add ?_ ?_) he
  · have hu := mul_le_mul ((Complex.abs_im_le_norm _).trans (rotateShift_norm ν)) hs
      (abs_nonneg _) zero_le_two
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hu, errorScale_small hs ht])
      (energy_nonneg _ _ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rotateShift_lower hν)
    (sq_nonneg _)) (mass_nonneg _)

end Solution
end SpiralWave.CGL.Core.Translation
