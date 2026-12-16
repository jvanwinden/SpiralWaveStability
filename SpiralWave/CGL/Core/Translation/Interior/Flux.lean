/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Interior.Bounds

/-! # Global and left endpoint inequalities in interior coordinates -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open Complex
open scoped ComplexConjugate
open LogRadius

def leftFlux (Y : ℝ → State) (t : ℝ) :=
  flux 1 (Y t) + 10 ^ 7 * Real.exp t ^ 2 * mass (Y t).1

private theorem angular_form (side : Side) (Y : State) (ν : ℂ) (r : ℝ) (a b f : Pair) :
    herm (Y.2 + a) Y.2 + herm Y.1 (angular side Y.1 + (ν * (r : ℂ) ^ 2) • Y.1 + b +
      (r : ℂ) ^ 2 • f) =
    ↑(mass Y.2) + herm Y.1 (angular side Y.1) + ν * ↑(r ^ 2) * ↑(mass Y.1) +
    (herm a Y.2 + herm Y.1 b) + ↑(r ^ 2) * herm Y.1 f := by
  rw [← herm_self, ← herm_self]
  simp only [herm, Prod.fst_add, Prod.snd_add, map_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, ofReal_pow]
  ring

private theorem mixed_bound (Y : State) {r : ℝ} {a b : Pair}
    (ha : ‖a‖ ≤ 16 * r * ‖Y.1‖) (hb : ‖b‖ ≤ 2000 * r ^ 2 * ‖Y.1‖ + 32 * r * ‖Y.2‖)
    {ζ : ℂ} (hz : ‖ζ‖ ≤ 2) :
    -(mass Y.2 / 2 + 10 ^ 6 * r ^ 2 * mass Y.1) ≤ (ζ * (herm a Y.2 + herm Y.1 b)).re := by
  refine neg_le.mp ((neg_le_abs _).trans ((abs_re_le_norm _).trans ?_))
  rw [norm_mul]
  refine (mul_le_mul hz ((norm_add_le _ _).trans (add_le_add (herm_le _ _) (herm_le _ _)))
    (norm_nonneg _) zero_le_two).trans ?_
  linarith only [mul_le_mul_of_nonneg_right ha (norm_nonneg Y.2),
    mul_le_mul_of_nonneg_left hb (norm_nonneg Y.1), mass_lower Y.2,
    mul_le_mul_of_nonneg_left (mass_lower Y.1) (sq_nonneg r),
    sq_nonneg (‖Y.2‖ - 192 * r * ‖Y.1‖), sq_nonneg (r * ‖Y.1‖)]

variable {β K t : ℝ} {F Φ : ℝ → ℝ} {X : ℝ → State} {side : Side} {ν : ℂ} {f : ℝ → Pair}

namespace Solution

variable (m : Solution side β K F Φ ν X f) (h : IsRadialProfile β K F Φ)
include m h

theorem interior_mass_diff : Differentiable ℝ (fun t ↦ mass (interior side β F X t).1) :=
  fun t ↦ (mass_deriv (m.motion h t)).differentiableAt

theorem interior_flux_diff (ζ : ℂ) :
    Differentiable ℝ (fun t ↦ flux ζ (interior side β F X t)) :=
  fun t ↦ (flux_deriv ζ (m.motion h t)).differentiableAt

theorem left_diff : Differentiable ℝ (leftFlux (interior side β F X)) :=
  (m.interior_flux_diff h 1).add
    ((differentiable_const _ |>.mul (Real.differentiable_exp.pow 2)).mul (m.interior_mass_diff h))

variable (hb : |β| ≤ 1 / 65536)
include hb

theorem interior_flux {ζ : ℂ} (hζ : ζ.re = 1) (hz : ‖ζ‖ ≤ 2) (t : ℝ) :
    let Y := interior side β F X
    mass (Y t).2 / 2 + ((ζ * ν).re - 10 ^ 6) * Real.exp t ^ 2 * mass (Y t).1 +
      Real.exp t ^ 2 * (ζ * herm (Y t).1 (shear side β (f t))).re ≤
      deriv (fun s ↦ flux ζ (Y s)) t := by
  intro Y
  obtain ⟨a, b, hd, ha, _, he⟩ := m.interior_errors h hb t
  rw [(flux_deriv ζ hd).deriv, angular_form]
  simp only [mul_add, add_re, ← mul_assoc, re_mul_ofReal, hζ, one_mul]
  have hc := mixed_bound (Y t) ha he hz
  rw [mul_add, add_re] at hc
  have hh : (ζ * ↑(Real.exp t ^ 2) * herm (Y t).1 (shear side β (f t))).re =
      Real.exp t ^ 2 * (ζ * herm (Y t).1 (shear side β (f t))).re := by
    rw [mul_comm ζ, mul_assoc, re_ofReal_mul]
  linarith only [hh, hc, angular_nonneg side (Y t).1 hζ]

theorem interior_mass_error (t : ℝ) :
    let Y := interior side β F X
    |deriv (fun s ↦ mass (Y s).1) t / 2 - flux 1 (Y t)| ≤ 32 * Real.exp t ^ 2 * mass (Y t).1 := by
  intro Y
  obtain ⟨a, b, hd, _, ha, _⟩ := m.interior_errors h hb t
  rw [(mass_deriv hd).deriv, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), flux,
    one_mul, ← sub_re]
  have he (x y : Pair) : herm x (y + a) - herm x y = herm x a := by
    simp only [herm, Prod.fst_add, Prod.snd_add]
    ring
  rw [he]
  refine (abs_re_le_norm _).trans ((herm_le _ _).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left ha (norm_nonneg (Y t).1),
    mul_le_mul_of_nonneg_left (mass_lower (Y t).1) (sq_nonneg (Real.exp t))]

end Solution

theorem left_small (ht : t ≤ -50) : Real.exp t ≤ 1 / 10 ^ 8 := by
  have he : (2 : ℝ) ^ 50 ≤ Real.exp (-t) := by
    refine (pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1) 50).trans ?_
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr (by norm_num; linarith)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at he
  linarith only [he]

private theorem left_correction {r d : ℝ} {Y : State} (hr : 0 < r) (hs : r ≤ 1 / 10 ^ 8)
    (he : |d / 2 - flux 1 Y| ≤ 32 * r ^ 2 * mass Y.1) :
    10 ^ 6 * r ^ 2 * mass Y.1 - mass Y.2 / 4 + r ^ 2 * mass Y.1 ≤
      10 ^ 7 * r ^ 2 * (2 * mass Y.1 + d) := by
  have hf := flux_sq 1 Y hr.le
  rw [norm_one, one_mul] at hf
  have hh : -(mass Y.2 + r ^ 2 * mass Y.1) ≤ 2 * r * flux 1 Y := by
    linarith only [hf, mul_le_mul_of_nonneg_left (neg_le_abs (flux 1 Y)) hr.le]
  have hw : -(mass Y.2 + r ^ 2 * mass Y.1) / 4 ≤ 10 ^ 7 * r * (2 * r * flux 1 Y) := by
    have hu := mul_le_mul_of_nonneg_left hh (show 0 ≤ 10 ^ 7 * r by positivity)
    linarith only [hu, mul_le_mul_of_nonneg_right hs (show 0 ≤ mass Y.2 + r ^ 2 * mass Y.1 from
      add_nonneg (mass_nonneg _) (mul_nonneg (sq_nonneg _) (mass_nonneg _))),
      mass_nonneg Y.2, mul_nonneg (sq_nonneg r) (mass_nonneg Y.1)]
  have he' := mul_le_mul_of_nonneg_left (abs_le.mp he).1 (sq_nonneg r)
  have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hs 2)
    (mul_nonneg (sq_nonneg r) (mass_nonneg Y.1))
  linarith only [hw, he', hc, mul_nonneg (sq_nonneg r) (mass_nonneg Y.1)]

namespace Solution

variable (m : Solution side β K F Φ ν X f) (h : IsRadialProfile β K F Φ) (hb : |β| ≤ 1 / 65536)
include m h hb

theorem left_mass_error (t : ℝ) :
    let Y := interior side β F X
    |deriv (fun s ↦ mass (Y s).1) t / 2 - leftFlux Y t| ≤
      10 ^ 8 * Real.exp t ^ 2 * mass (Y t).1 := by
  intro Y
  rw [leftFlux, ← sub_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ 10 ^ 7 * Real.exp t ^ 2 * mass (Y t).1 from
    mul_nonneg (by positivity) (mass_nonneg _))]
  linarith only [m.interior_mass_error h hb t, mul_nonneg (sq_nonneg (Real.exp t))
    (mass_nonneg (Y t).1)]

theorem left_lower (hν : 0 ≤ ν.re) (ht : t ≤ -50) :
    let Y := interior side β F X
    mass (Y t).2 / 4 + Real.exp t ^ 2 * mass (Y t).1 +
      Real.exp t ^ 2 * (herm (Y t).1 (shear side β (f t))).re ≤ deriv (leftFlux Y) t := by
  intro Y
  have he := m.interior_flux h hb (ζ := 1) rfl (by norm_num) t
  simp only [one_mul] at he
  have hd := (m.interior_flux_diff h 1 t).hasDerivAt.fun_add
    ((((Real.hasDerivAt_exp t).fun_pow 2).const_mul ((10 : ℝ) ^ 7)).fun_mul
      (m.interior_mass_diff h t).hasDerivAt)
  unfold leftFlux
  rw [hd.deriv]
  norm_num
  linarith only [he, left_correction (Real.exp_pos _) (left_small ht) (m.interior_mass_error h hb t),
    mul_nonneg (mul_nonneg hν (sq_nonneg (Real.exp t))) (mass_nonneg (Y t).1)]

end Solution
end SpiralWave.CGL.Core.Translation
