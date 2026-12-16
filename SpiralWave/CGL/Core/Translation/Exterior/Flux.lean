/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Exterior.Coefficients

/-! # Exterior flux inequality for the translation equations -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open Complex
open scoped ComplexConjugate

def energy (r q : ℝ) (X : State) : ℝ :=
  mass X.2 + (1 + q ^ 2) * mass X.1 + r ^ 2 * ‖X.1.1‖ ^ 2

theorem energy_lower (r q : ℝ) (X : State) :
    mass X.2 + mass X.1 ≤ energy r q X := by
  unfold energy
  linarith only [mul_nonneg (sq_nonneg q) (mass_nonneg X.1),
    mul_nonneg (sq_nonneg r) (sq_nonneg ‖X.1.1‖)]

theorem energy_nonneg (r q : ℝ) (X : State) : 0 ≤ energy r q X :=
  (add_nonneg (mass_nonneg _) (mass_nonneg _)).trans (energy_lower _ _ _)

theorem flux_energy (r q : ℝ) (X : State) : 2 * |flux 1 X| ≤ energy r q X := by
  have he := flux_sq 1 X (q := 1) zero_le_one
  rw [norm_one, one_mul, one_pow, one_mul, mul_one] at he
  exact he.trans (energy_lower _ _ _)

def Coeff.cross (B : Coeff) (X : State) : ℂ :=
  conj X.1.1 * (B.R * X.1.2 + (B.d - B.e) * X.2.1 + (B.u - B.v) * X.2.2) +
    conj X.1.2 * (B.S * X.1.1)

theorem Coeff.flux_form (B : Coeff) (σ : ℂ) (X : State) :
    herm (B.operator σ X).1 X.2 + herm X.1 (B.operator σ X).2 =
      ↑(mass X.2) + B.U * ↑(‖X.1.1‖ ^ 2) + B.V * ↑(‖X.1.2‖ ^ 2) +
      σ * ↑(mass X.1) + B.cross X := by
  rw [operator_apply, ← herm_self, ← herm_self, ofReal_pow, ofReal_pow, ← conj_mul', ← conj_mul']
  simp only [herm, cross, map_mul, map_add, conj_ofReal, ofReal_add]
  ring

variable {B : Coeff} {β r q δ : ℝ}

theorem Exterior.cross_bound (h : Exterior B β r q δ) (X : State) :
    ‖B.cross X‖ ≤ 8 * δ * energy r q X := by
  have hr : 0 ≤ r := zero_le_one.trans h.radius
  have hq := h.decay
  have hd := h.scale
  have h₁ : ‖(B.d : ℂ) - B.e‖ ≤ 2 * δ * r := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith only [h.d, h.e]
  have h₂ : ‖(B.u : ℂ) - B.v‖ ≤ 2 * δ * r := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith only [h.u, h.v]
  have he : ‖B.cross X‖ ≤ ‖X.1.1‖ * (δ * r * (1 + q) * ‖X.1.2‖ +
      2 * δ * r * ‖X.2.1‖ + 2 * δ * r * ‖X.2.2‖) + ‖X.1.2‖ * (δ * r * (1 + q) * ‖X.1.1‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_conj, norm_conj]
    gcongr
    · refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · rw [norm_mul, norm_mul]
        gcongr
        exact h.R
      rw [norm_mul]
      gcongr
    exact h.S
  refine he.trans ?_
  rw [show ‖X.1.1‖ * (δ * r * (1 + q) * ‖X.1.2‖ + 2 * δ * r * ‖X.2.1‖ +
    2 * δ * r * ‖X.2.2‖) + ‖X.1.2‖ * (δ * r * (1 + q) * ‖X.1.1‖) =
    δ * (2 * (r * ‖X.1.1‖) * (‖X.1.2‖ + q * ‖X.1.2‖ + ‖X.2.1‖ + ‖X.2.2‖)) by ring,
    mul_comm 8, mul_assoc δ 8]
  apply mul_le_mul_of_nonneg_left _ hd.le
  unfold energy mass
  linarith only [sq_nonneg (r * ‖X.1.1‖ - ‖X.1.2‖), sq_nonneg (r * ‖X.1.1‖ - q * ‖X.1.2‖),
    sq_nonneg (r * ‖X.1.1‖ - ‖X.2.1‖), sq_nonneg (r * ‖X.1.1‖ - ‖X.2.2‖),
    sq_nonneg ‖X.1.1‖, sq_nonneg (q * ‖X.1.1‖), sq_nonneg ‖X.1.2‖, sq_nonneg (q * ‖X.1.2‖),
    sq_nonneg ‖X.2.1‖, sq_nonneg ‖X.2.2‖, sq_nonneg (r * ‖X.1.1‖)]

theorem Exterior.flux_lower (h : Exterior B β r q δ) {ζ : ℂ}
    (hζ : ζ.re = 1) (hz : ‖ζ‖ ≤ 2) (ν : ℂ) (X : State) :
    (1 - 20 * δ - 2 * |ζ.im| * |β|) * energy r q X + (ζ * ν).re * r ^ 2 * mass X.1 ≤
      (ζ * (herm (B.operator (ν * (r : ℂ) ^ 2) X).1 X.2 +
        herm X.1 (B.operator (ν * (r : ℂ) ^ 2) X).2)).re := by
  have hc : -(16 * δ * energy r q X) ≤ (ζ * B.cross X).re := by
    refine neg_le.mp ((neg_le_abs _).trans ((abs_re_le_norm _).trans ?_))
    rw [norm_mul]
    linarith only [mul_le_mul hz (h.cross_bound X) (norm_nonneg _) zero_le_two]
  have hi {z : ℂ} (hm : |z.im| ≤ 2 * |β|) :
      z.re - 2 * |ζ.im| * |β| ≤ (ζ * z).re := by
    rw [mul_re, hζ]
    have he := le_abs_self (ζ.im * z.im)
    rw [abs_mul] at he
    linarith only [he, mul_le_mul_of_nonneg_left hm (abs_nonneg ζ.im)]
  have he : r ^ 2 * ‖X.1.1‖ ^ 2 + ‖X.1.2‖ ^ 2 ≤ energy r q X := by
    unfold energy mass
    linarith only [sq_nonneg ‖X.1.1‖, sq_nonneg (q * ‖X.1.1‖),
      sq_nonneg (q * ‖X.1.2‖), sq_nonneg ‖X.2.1‖, sq_nonneg ‖X.2.2‖]
  have hh : mass X.1 ≤ energy r q X :=
    (le_add_of_nonneg_left (mass_nonneg _)).trans (energy_lower _ _ _)
  have he' : (ζ * ↑(mass X.2)).re = mass X.2 := by rw [mul_re]; simp [hζ]
  rw [Coeff.flux_form]
  simp only [← ofReal_pow, mul_add, ← mul_assoc, add_re, he', re_mul_ofReal]
  have hl := mul_le_mul_of_nonneg_left he h.scale.le
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ |ζ.im| * |β| by positivity)
  have hn := mul_nonneg h.scale.le (energy_nonneg r q X)
  unfold energy mass at hc hl hm hn ⊢
  linarith only [hc, hl, hm, hn,
    mul_le_mul_of_nonneg_right h.amplitude (sq_nonneg ‖X.1.1‖),
    mul_le_mul_of_nonneg_right (hi h.amplitude_im) (sq_nonneg ‖X.1.1‖),
    mul_le_mul_of_nonneg_right h.phase (sq_nonneg ‖X.1.2‖),
    mul_le_mul_of_nonneg_right (hi h.phase_im) (sq_nonneg ‖X.1.2‖)]

theorem Solution.exterior_flux {β K t : ℝ} {F Φ : ℝ → ℝ} {side : Side}
    {X : ℝ → State} {ν ζ : ℂ} {f : ℝ → Pair} (m : Solution side β K F Φ ν X f)
    (h : IsRadialProfile β K F Φ) (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 12)
    (ht : 200 ≤ t) (hζ : ζ.re = 1) (hz : ‖ζ‖ ≤ 2) :
    (1 - 20 * errorScale β t - 2 * |ζ.im| * |β|) *
        energy (Real.exp t) (decayScale β K t) (X t) +
      (ζ * ν).re * Real.exp t ^ 2 * mass (X t).1 +
      Real.exp t ^ 2 * (ζ * herm (X t).1 (f t)).re ≤
        deriv (fun s ↦ flux ζ (X s)) t := by
  rw [(flux_deriv ζ (m t)).deriv]
  refine (add_le_add_left ((exterior h hb hs ht side).flux_lower hζ hz ν (X t)) _).trans
    (le_of_eq ?_)
  rw [← re_ofReal_mul, ← add_re]
  congr 1
  simp only [matrix, forcing, herm, Prod.fst_add, Prod.snd_add,
    add_zero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ofReal_pow]
  ring

end SpiralWave.CGL.Core.Translation
