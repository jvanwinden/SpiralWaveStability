/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Calculus.ParametricIntegral
public import SpiralWave.General.Fourier.CircleModes
public import SpiralWave.General.Periodic.PeriodicInversion

/-! # Angular Fourier coefficients with a real parameter -/

@[expose] public noncomputable section

namespace SpiralWave
open Complex Function MeasureTheory Set
open scoped ContDiff

namespace Cylinder

/-- Derivative in the nonperiodic variable. -/
def D (f : ℝ → ℝ → ℂ) (t θ : ℝ) := deriv (fun s ↦ f s θ) t

variable {f : ℝ → ℝ → ℂ}

def slice (hf : Continuous (uncurry f)) (t : ℝ) : C(ℝ, ℂ) :=
  ⟨f t, hf.comp (continuous_const.prodMk continuous_id')⟩

def mode (n : ℤ) (f : ℝ → ℝ → ℂ) (t : ℝ) := AddCircle.fourierCoeffOn Real.two_pi_pos (f t) n

theorem mode_eq (hf : Continuous (uncurry f)) (n : ℤ) (t : ℝ) :
    mode n f t = circleMode n (slice hf t) := rfl

theorem mode_continuous (hf : Continuous (uncurry f)) (n : ℤ) : Continuous (mode n f) := by
  have hc : Continuous (fun t : ℝ ↦ AddCircle.fourier (-n) (t : AddCircle (2 * Real.pi - 0))) :=
    (AddCircle.fourier (-n)).continuous.comp continuous_quot_mk
  unfold mode
  simp only [AddCircle.fourierCoeffOn_eq_integral]
  refine continuous_const.smul ?_
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (hc.comp continuous_snd).smul hf

theorem D_smooth {m : ℕ∞ω} (hf : ContDiff ℝ (m + 1) (uncurry f)) :
    ContDiff ℝ m (uncurry (D f)) := contDiff_deriv_first hf

theorem D_continuous (hf : ContDiff ℝ 1 (uncurry f)) : Continuous (uncurry (D f)) :=
  (D_smooth (m := 0) (by simpa using hf)).continuous

theorem mode_deriv (hf : ContDiff ℝ 1 (uncurry f)) (n : ℤ) (t : ℝ) :
    HasDerivAt (mode n f) (mode n (D f) t) t := by
  let g (s : ℝ) := AddCircle.fourier (-n) (s : AddCircle (2 * Real.pi - 0))
  have hg : Continuous g := (AddCircle.fourier (-n)).continuous.comp continuous_quot_mk
  have hd (θ x : ℝ) : HasDerivAt (fun y ↦ g θ • f y θ) (g θ • D f x θ) x := by
    have hc : ContDiff ℝ 1 (fun y ↦ f y θ) := hf.comp (contDiff_id.prodMk contDiff_const)
    exact (hc.differentiable one_ne_zero x).hasDerivAt.fun_const_smul (g θ)
  have he := hasDerivAt_parametric_integral (F := fun x θ ↦ g θ • f x θ)
    (G := fun x θ ↦ g θ • D f x θ) Real.two_pi_pos.le
    (fun x ↦ hg.smul (slice hf.continuous x).continuous)
    ((hg.comp continuous_snd).smul (D_continuous hf)) hd t
  unfold mode
  simp only [AddCircle.fourierCoeffOn_eq_integral]
  exact he.fun_const_smul (1 / (2 * Real.pi - 0))

theorem mode_smooth (hf : ContDiff ℝ 2 (uncurry f)) (n : ℤ) :
    ContDiff ℝ 2 (mode n f) := by
  have hd : ContDiff ℝ 1 (uncurry (D f)) := D_smooth hf
  have he := mode_deriv (hf.of_le (by decide)) n
  have he' := mode_deriv hd n
  rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (he t).differentiableAt, by simp, ?_⟩
  rw [funext fun t ↦ (he t).deriv, show (1 : ℕ∞ω) = 0 + 1 by simp, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (he' t).differentiableAt, by simp, ?_⟩
  rw [funext fun t ↦ (he' t).deriv, contDiff_zero]
  exact mode_continuous (D_continuous hd) n

theorem slice_smooth (hf : ContDiff ℝ 2 (uncurry f)) (t : ℝ) :
    ContDiff ℝ 2 (f t) := hf.comp (contDiff_const.prodMk contDiff_id)

def angular (hf : ContDiff ℝ 2 (uncurry f)) (t : ℝ) : C(ℝ, ℂ) :=
  ⟨deriv (f t), (slice_smooth hf t).continuous_deriv (by decide)⟩

def angularSecond (hf : ContDiff ℝ 2 (uncurry f)) (t : ℝ) : C(ℝ, ℂ) :=
  ⟨deriv (deriv (f t)), (show ContDiff ℝ 1 (deriv (f t)) from
    (slice_smooth hf t).deriv').continuous_deriv (by decide)⟩

theorem mode_angular (hf : ContDiff ℝ 2 (uncurry f)) {t : ℝ}
    (hp : Periodic (f t) (2 * Real.pi)) (n : ℤ) :
    circleMode n (angular hf t) = I * n * mode n f t :=
  circleMode_deriv (f := slice hf.continuous t) (g := angular hf t) hp
    (fun s ↦ ((slice_smooth hf t).differentiable (by decide) s).hasDerivAt) n

theorem mode_angularSecond (hf : ContDiff ℝ 2 (uncurry f)) {t : ℝ}
    (hp : Periodic (f t) (2 * Real.pi)) (n : ℤ) :
    circleMode n (angularSecond hf t) = -(n : ℂ) ^ 2 * mode n f t := by
  have hd : ContDiff ℝ 1 (deriv (f t)) := (slice_smooth hf t).deriv'
  have he := circleMode_deriv (f := angular hf t) (g := angularSecond hf t)
    (periodic_deriv hp) (fun s ↦ (hd.differentiable one_ne_zero s).hasDerivAt) n
  rw [he, mode_angular hf hp]
  linear_combination ((n : ℂ) ^ 2 * mode n f t) * I_sq

theorem mode_D (hf : ContDiff ℝ 2 (uncurry f)) (n : ℤ) (t : ℝ) :
    mode n (D f) t = deriv (mode n f) t :=
  (mode_deriv (hf.of_le (by decide)) n t).deriv.symm

theorem mode_DD (hf : ContDiff ℝ 2 (uncurry f)) (n : ℤ) (t : ℝ) :
    mode n (D (D f)) t = deriv (deriv (mode n f)) t := by
  rw [← funext (mode_D hf n)]
  exact (mode_deriv (D_smooth hf) n t).deriv.symm

end Cylinder
end SpiralWave
