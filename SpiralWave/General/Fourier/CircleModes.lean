/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Fourier.IntervalReconstruction

/-! # Angular Fourier modes of continuous functions of a real variable -/

@[expose] public noncomputable section

namespace SpiralWave
open Complex Function MeasureTheory Set

/-- Fourier coefficient over a full turn, linear in the continuous function. -/
def circleMode (n : ℤ) : C(ℝ, ℂ) →ₗ[ℂ] ℂ where
  toFun f := AddCircle.fourierCoeffOn Real.two_pi_pos f n
  map_add' f g := by
    have hc : Continuous (fun t : ℝ ↦ AddCircle.fourier (-n) (t : AddCircle (2 * Real.pi - 0))) :=
      (AddCircle.fourier (-n)).continuous.comp continuous_quot_mk
    simp only [AddCircle.fourierCoeffOn_eq_integral, add_apply, smul_add]
    rw [intervalIntegral.integral_add, smul_add]
    · apply Continuous.intervalIntegrable
      exact hc.smul f.continuous
    · apply Continuous.intervalIntegrable
      exact hc.smul g.continuous
  map_smul' c f := AddCircle.fourierCoeffOn_const_mul f c n Real.two_pi_pos

theorem circleMode_deriv {f g : C(ℝ, ℂ)} (hp : Periodic f (2 * Real.pi))
    (hd : ∀ t, HasDerivAt f (g t) t) (n : ℤ) :
    circleMode n g = I * n * circleMode n f := by
  have he : f (2 * Real.pi) = f 0 := by simpa using hp 0
  have h := g.continuous.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  change AddCircle.fourierCoeffOn Real.two_pi_pos g n =
    _ * AddCircle.fourierCoeffOn Real.two_pi_pos f n
  by_cases hn : n = 0
  · have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) h
    simp [hn, AddCircle.fourierCoeffOn_eq_integral, hint, he]
  have hi := AddCircle.fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hn (fun x _ ↦ hd x) h
  rw [hi, he, sub_self, mul_zero, zero_sub]
  push_cast
  have hπ := Real.pi_pos.ne'
  field_simp
  ring

theorem eq_zero_of_circleMode_eq_zero {f : C(ℝ, ℂ)} (hp : Periodic f (2 * Real.pi))
    (hm : ∀ n, circleMode n f = 0) : ∀ x, f x = 0 := by
  intro x
  obtain ⟨y, hy, he⟩ := hp.exists_mem_Ioc Real.two_pi_pos x 0
  rw [he]
  exact eq_zero_on_Ioc_of_fourierCoeffOn_eq_zero Real.two_pi_pos f.continuous.continuousOn
    hm y (by simpa using hy)

/-- A single complex harmonic on the real line. -/
def circleHarmonic (n : ℤ) : C(ℝ, ℂ) :=
  ⟨fun θ ↦ AddCircle.fourier n (θ : AddCircle (2 * Real.pi)),
    (AddCircle.fourier n).continuous.comp continuous_quot_mk⟩

theorem circleHarmonic_periodic (n : ℤ) : Periodic (circleHarmonic n) (2 * Real.pi) := by
  intro t
  exact congrArg (AddCircle.fourier n) (AddCircle.coe_add_period _ t)

theorem circleMode_harmonic (n m : ℤ) :
    circleMode n (circleHarmonic m) = if n = m then 1 else 0 := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have he := congrFun (AddCircle.fourierCoeff_fourier (T := 2 * Real.pi) m) n
  rw [Pi.single_apply, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add] at he
  change AddCircle.fourierCoeffOn Real.two_pi_pos (circleHarmonic m) n = _
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero]
  exact he

theorem circleHarmonic_zero (θ : ℝ) : circleHarmonic 0 θ = 1 := AddCircle.fourier_zero

theorem circleHarmonic_one (θ : ℝ) :
    circleHarmonic 1 θ = (Real.cos θ : ℂ) + Real.sin θ * I := by
  change AddCircle.fourier 1 (θ : AddCircle (2 * Real.pi)) = _
  rw [AddCircle.fourier_coe_apply, ofReal_cos, ofReal_sin, ← exp_mul_I]
  congr 1
  have hπ := Real.pi_pos.ne'
  push_cast
  field_simp

theorem circleHarmonic_neg_one (θ : ℝ) :
    circleHarmonic (-1) θ = (Real.cos θ : ℂ) - Real.sin θ * I := by
  have he : circleHarmonic (-1) θ = starRingEnd ℂ (circleHarmonic 1 θ) := AddCircle.fourier_neg
  rw [he, circleHarmonic_one, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I, mul_neg,
    sub_eq_add_neg]

/-- A continuous periodic function supported at frequency zero equals its mean. -/
theorem eq_mean_of_circleMode_eq_zero {f : C(ℝ, ℂ)} (hp : Periodic f (2 * Real.pi))
    (hm : ∀ n ≠ 0, circleMode n f = 0) : ∀ x, f x = circleMode 0 f := by
  let c := circleMode 0 f • circleHarmonic 0
  have hc : Periodic c (2 * Real.pi) := (circleHarmonic_periodic 0).smul _
  have he (n : ℤ) : circleMode n (f - c) = 0 := by
    simp only [c, map_sub, map_smul, circleMode_harmonic, smul_eq_mul]
    by_cases hn : n = 0
    · simp [hn]
    simp [hn, hm n hn]
  intro x
  have hz := eq_zero_of_circleMode_eq_zero (f := f - c) (hp.sub hc) he x
  simpa [c, circleHarmonic_zero, sub_eq_zero] using hz

theorem eq_three_modes {f : C(ℝ, ℂ)} (hp : Periodic f (2 * Real.pi))
    (hm : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → n ≠ -1 → circleMode n f = 0) (θ : ℝ) :
    f θ = circleMode 0 f + circleMode 1 f * circleHarmonic 1 θ +
      circleMode (-1) f * circleHarmonic (-1) θ := by
  let g := f - circleMode 1 f • circleHarmonic 1 - circleMode (-1) f • circleHarmonic (-1)
  have hg : Periodic g (2 * Real.pi) :=
    (hp.sub ((circleHarmonic_periodic 1).smul _)).sub ((circleHarmonic_periodic (-1)).smul _)
  have he (n : ℤ) (hn : n ≠ 0) : circleMode n g = 0 := by
    by_cases ha : n = 1
    · norm_num [g, ha, circleMode_harmonic]
    by_cases hb : n = -1
    · norm_num [g, hb, circleMode_harmonic]
    simp [g, circleMode_harmonic, ha, hb, hm n hn ha hb]
  have h := eq_mean_of_circleMode_eq_zero hg he θ
  norm_num [g, circleMode_harmonic] at h
  linear_combination h

theorem circleMode_bound {f : C(ℝ, ℂ)} {M : ℝ} (hf : ∀ θ, ‖f θ‖ ≤ M) (n : ℤ) :
    ‖circleMode n f‖ ≤ M := by
  change ‖AddCircle.fourierCoeffOn Real.two_pi_pos f n‖ ≤ _
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have he (θ : ℝ) (_ : θ ∈ uIoc (0 : ℝ) (2 * Real.pi)) :
      ‖AddCircle.fourier (-n) (θ : AddCircle (2 * Real.pi)) • f θ‖ ≤ M := by
    rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    exact hf θ
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const he)
    (by positivity)).trans_eq ?_
  rw [sub_zero, abs_of_pos Real.two_pi_pos]
  have := Real.pi_pos.ne'
  field_simp

end SpiralWave
