/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Rotation.Poincare

/-! # The amplitude and phase energy estimate for mode zero -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Rotation
open Real LogRadius
open scoped InnerProductSpace

/-- A multiple of the rotation mode in the weighted variables. -/
def source (β : ℝ) (F Φ : ℝ → ℝ) (z : ℂ) (t : ℝ) := weight β F Φ t • z

def flux (β : ℝ) (F Φ : ℝ → ℝ) (A C a c : ℝ → ℂ) (t : ℝ) :=
  amplitudeFlux β F Φ A a t + 10 ^ 34 * |β| ^ 2 * phaseFlux β Φ A C c t

def energy (β : ℝ) (A a c : ℝ → ℂ) (t : ℝ) :=
  ‖a t‖ ^ 2 + ((1 + exp t) * ‖A t‖) ^ 2 + |β| ^ 2 * ‖c t‖ ^ 2

def remainder (β K : ℝ) (C : ℝ → ℂ) (t : ℝ) :=
  10 ^ 105 * |β| ^ 6 * ((envelope t ^ 2 + (|β * K| * exp t) ^ 2) * ‖C t‖ ^ 2)

variable {β K : ℝ} {F Φ : ℝ → ℝ} {A C a c : ℝ → ℂ} {ν z : ℂ}

theorem subtract_system (h : IsRadialProfile β K F Φ)
    (m : WeightedSystem β F Φ 0 ν A C a c 0 (source β F Φ z)) (d : ℂ) :
    WeightedSystem β F Φ 0 ν A (subtractPhase β F Φ C d) a c 0
      (source β F Φ (z + ν * d)) := by
  refine ⟨m.amplitude, subtract_deriv h m.phase d, ?_, ?_⟩
  · intro t
    simpa only [Int.cast_zero, mul_zero, zero_mul] using m.first t
  intro t
  apply (m.second t).congr_deriv
  simp only [shift, Int.cast_zero, mul_zero, zero_mul, source, subtractPhase, Complex.real_smul]
  ring

private theorem absorb {b x a c y : ℝ} (hb : 0 ≤ b) (hs : b ≤ 1 / 10 ^ 300)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (a ^ 2 + x ^ 2 + b ^ 2 * c ^ 2) / 10 ^ 20 - 10 ^ 104 * b ^ 6 * y ^ 2 ≤
      (a ^ 2 / 2 + x ^ 2 / 10 ^ 19 - 4 * 4097 * b * x * (a + c)) +
      10 ^ 34 * b ^ 2 * (c ^ 2 - 4 * (4097 * b * x * c + 3000000 * b * x * y)) := by
  have hs : b ≤ 1 / 10 ^ 40 := hs.trans (by gcongr <;> norm_num)
  have h₁ : 4 * 4097 * b * x * a ≤ a ^ 2 / 4 + x ^ 2 / 10 ^ 21 := by
    linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg hx ha), sq_nonneg (x - a),
      sq_nonneg x, sq_nonneg a]
  have h₂ : 4 * 4097 * b * x * c * (1 + 10 ^ 34 * b ^ 2) ≤ x ^ 2 / 10 ^ 21 +
      10 ^ 31 * b ^ 2 * c ^ 2 := by
    have hu : 10 ^ 34 * b ^ 2 ≤ 1 := by
      linarith only [pow_le_pow_left₀ hb (show b ≤ 1 / 10 ^ 20 by linarith) 2]
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ b * x * c by positivity),
      sq_nonneg (x - 10 ^ 26 * b * c), sq_nonneg x, sq_nonneg (b * c)]
  have h₃ : 4 * 10 ^ 34 * 3000000 * b ^ 3 * x * y ≤ x ^ 2 / 10 ^ 21 +
      10 ^ 104 * b ^ 6 * y ^ 2 := by
    linarith only [sq_nonneg (x - 10 ^ 62 * b ^ 3 * y), sq_nonneg x, sq_nonneg (b ^ 3 * y)]
  linarith only [h₁, h₂, h₃, sq_nonneg x, sq_nonneg a, sq_nonneg (b * c)]

theorem flux_differentiable (h : IsRadialProfile β K F Φ)
    (m : WeightedSystem β F Φ 0 ν A C a c 0 (source β F Φ z)) :
    Differentiable ℝ (flux β F Φ A C a c) := fun t ↦
  ((m.amplitude_flux h t).fun_add ((m.phase_flux h t).const_mul _)).differentiableAt

theorem flux_lower (h : IsRadialProfile β K F Φ)
    (m : WeightedSystem β F Φ 0 ν A C a c 0 (source β F Φ z))
    (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 300) (hν : 0 ≤ ν.re) (t : ℝ) :
    energy β A a c t / 10 ^ 20 - remainder β K C t +
      10 ^ 34 * |β| ^ 2 * (exp t ^ 2 * weight β F Φ t * ⟪z, C t⟫_ℝ) ≤
      deriv (flux β F Φ A C a c) t := by
  have hs' : |β| ≤ 1 / 65536 := hs.trans (by
    rw [show (300 : ℕ) = 150 + 150 from rfl, pow_add]
    norm_num)
  have hd : deriv (flux β F Φ A C a c) t =
      deriv (amplitudeFlux β F Φ A a) t + 10 ^ 34 * |β| ^ 2 *
        deriv (phaseFlux β Φ A C c) t :=
    ((m.amplitude_flux h t).differentiableAt.hasDerivAt.fun_add
      ((m.phase_flux h t).differentiableAt.hasDerivAt.const_mul _)).deriv
  have h₁ := m.amplitude_lower h hs' hν t
  have h₂ := m.phase_lower h (by linarith) hν t
  have hi : ⟪(exp t : ℂ) ^ 2 * source β F Φ z t, C t⟫_ℝ =
      exp t ^ 2 * (weight β F Φ t * ⟪z, C t⟫_ℝ) := by
    rw [source, ← Complex.ofReal_pow, ← Complex.real_smul, real_inner_smul_left,
      real_inner_smul_left]
  rw [hi] at h₂
  norm_num only [Int.cast_zero, abs_zero, zero_pow, zero_mul, mul_zero, add_zero, sub_zero] at h₁ h₂
  let X := (1 + exp t) * ‖A t‖
  let Y := (envelope t + |β * K| * exp t) * ‖C t‖
  have hw : |twist Φ t| * ‖A t‖ ≤ 4097 * |β| * X := by
    unfold X
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((h.twist_over_radius hs' t).trans ?_) (norm_nonneg _)
    gcongr
    linarith
  have hc : |coupling β K F Φ t| * ‖A t‖ * ‖C t‖ ≤ 3000000 * |β| * X * Y := by
    unfold X Y
    linarith only [mul_le_mul_of_nonneg_right (h.coupling_bound hs' hb t)
      (mul_nonneg (norm_nonneg (A t)) (norm_nonneg (C t)))]
  have hx : 0 ≤ X := by unfold X; positivity
  have ha := absorb (y := Y) hb.le hs hx (norm_nonneg (a t)) (norm_nonneg (c t))
  have he : 10 ^ 104 * |β| ^ 6 * Y ^ 2 ≤ remainder β K C t := by
    unfold Y remainder
    linarith only [mul_nonneg (pow_nonneg hb.le 6)
      (mul_nonneg (sq_nonneg (envelope t - |β * K| * exp t)) (sq_nonneg ‖C t‖)),
      mul_nonneg (pow_nonneg hb.le 6)
        (mul_nonneg (sq_nonneg (envelope t + |β * K| * exp t)) (sq_nonneg ‖C t‖))]
  have hl := mul_le_mul_of_nonneg_right hw (add_nonneg (norm_nonneg (a t)) (norm_nonneg (c t)))
  have ht := mul_le_mul_of_nonneg_right hw (norm_nonneg (c t))
  unfold X at ha hc ht hl
  rw [hd, energy]
  linarith only [ha, he, hl, h₁, mul_le_mul_of_nonneg_left h₂ (sq_nonneg |β|),
    mul_le_mul_of_nonneg_left ht (sq_nonneg |β|), mul_le_mul_of_nonneg_left hc (sq_nonneg |β|)]

end SpiralWave.CGL.Core.Rotation
