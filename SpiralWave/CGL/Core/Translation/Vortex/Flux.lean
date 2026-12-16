/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Vortex.Motion

/-! # Rigidity from the vortex flux and a scalar Riccati inequality -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open Complex
open scoped ComplexConjugate
open LogRadius

namespace Vortex
variable {K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile 0 K F Φ)

private theorem identity (side : Side) {P : ℝ} (hp : 0 < P) (L : ℝ) (ν : ℂ) (r : ℝ)
    (Y : State) :
    (herm (velocity P L Y) Y.2 + herm Y.1 (force side P L (ν * (r : ℂ) ^ 2) Y)).re =
      mass Y.2 + ν.re * r ^ 2 * mass Y.1 + 2 / P * ‖mismatch side P Y.1‖ ^ 2 := by
  have he : herm (velocity P L Y) Y.2 + herm Y.1 (force side P L (ν * (r : ℂ) ^ 2) Y) =
      ↑(mass Y.2) + ν * ↑(r ^ 2) * ↑(mass Y.1) +
        ↑(2 / P : ℝ) * ↑(‖mismatch side P Y.1‖ ^ 2) := by
    rw [← herm_self, ← herm_self, ofReal_pow, ofReal_pow, ← conj_mul']
    simp only [herm, velocity, force, mismatch, map_add, map_mul, conj_ofReal, orientation_conj,
      ofReal_div, ofReal_ofNat]
    have hn := ofReal_ne_zero.mpr hp.ne'
    field_simp
    ring
  rw [he, add_re, add_re, re_mul_ofReal, re_mul_ofReal, re_mul_ofReal, ofReal_re, ofReal_re]

variable {side : Side} {ν : ℂ} {X : ℝ → State} (m : Solution side 0 K F Φ ν X 0)
include h m

theorem vortex_flux (t : ℝ) :
    let Y := reduced F X
    HasDerivAt (fun s ↦ flux 1 (Y s))
      (mass (Y t).2 + ν.re * Real.exp t ^ 2 * mass (Y t).1 +
        2 / logSlope F t * ‖mismatch side (logSlope F t) (Y t).1‖ ^ 2) t := by
  apply (flux_deriv 1 (motion h m t)).congr_deriv
  rw [one_mul]
  exact identity _ (slope_pos h t) _ _ _ _

theorem rigidity (hν : 0 ≤ ν.re) {B : ℝ} (hb : ∀ t, ‖(X t).1‖ ≤ B) (t : ℝ) :
    (reduced F X t).2 = 0 ∧ mismatch side (logSlope F t) (X t).1 = 0 := by
  let Y := reduced F X
  let J := fun s ↦ flux 1 (Y s)
  have he (u : ℝ) : mass (Y u).2 + 2 / logSlope F u * ‖mismatch side (logSlope F u) (X u).1‖ ^ 2 ≤
      deriv J u := by
    unfold J Y
    rw [(vortex_flux h m u).deriv]
    exact add_le_add_left (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hν (sq_nonneg _)) (mass_nonneg _))) _
  have hn (u : ℝ) : mass (Y u).2 ≤ deriv J u :=
    (le_add_of_nonneg_right (mul_nonneg (div_nonneg zero_le_two (slope_pos h u).le)
      (sq_nonneg _))).trans (he u)
  have hz : J = 0 := by
    apply eq_zero_of_riccati (C := 4 * B ^ 2 + 1) (by positivity)
      (fun u ↦ (vortex_flux h m u).differentiableAt)
    intro u
    have hu := flux_le 1 (Y u)
    rw [norm_one, one_mul] at hu
    have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs, mul_pow, mul_pow] at hh
    refine hh.trans (mul_le_mul ?_ ((mass_lower _).trans (hn u)) (sq_nonneg _) (by positivity))
    change 2 ^ 2 * ‖(X u).1‖ ^ 2 ≤ _
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (hb u) 2]
  have hl := he t
  rw [hz] at hl
  simp only [Pi.zero_def, deriv_const] at hl
  have h₁ := div_pos zero_lt_two (slope_pos h t)
  constructor
  · apply norm_eq_zero.mp
    nlinarith only [hl, mass_lower (Y t).2, norm_nonneg (Y t).2, mul_nonneg h₁.le
      (sq_nonneg ‖mismatch side (logSlope F t) (X t).1‖)]
  by_contra hne
  linarith only [hl, mass_nonneg (Y t).2, mul_pos h₁ (sq_pos_of_pos (norm_pos_iff.mpr hne))]

end Vortex
end SpiralWave.CGL.Core.Translation
