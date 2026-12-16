/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Calculus.ParametricIntegral

/-! # Weighted averages over dilations

A positive power of the integration variable makes the average a regular
solution operator for a first-order Euler equation at the origin.
-/

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function MeasureTheory Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def dilationAverage (n : ℕ) (f : ℝ → E) (t : ℝ) : E :=
  ∫ s in (0 : ℝ)..1, s ^ n • f (s * t)

variable {f : ℝ → E}

theorem continuous_dilationAverage (hf : Continuous f) (n : ℕ) :
    Continuous (dilationAverage n f) := by
  unfold dilationAverage
  fun_prop

theorem hasDerivAt_dilationAverage (hf : ContDiff ℝ 1 f) (n : ℕ) (t : ℝ) :
    HasDerivAt (dilationAverage n f) (dilationAverage (n + 1) (deriv f) t) t := by
  let F (x s : ℝ) := s ^ n • f (s * x)
  let G (x s : ℝ) := s ^ (n + 1) • deriv f (s * x)
  have hc := hf.continuous
  have hd := hf.continuous_deriv le_rfl
  have hcF (x : ℝ) : Continuous (F x) := by unfold F; fun_prop
  have hcG : Continuous (uncurry G) := by unfold uncurry G; fun_prop
  have hdiff (s x : ℝ) : HasDerivAt (fun y ↦ F y s) (G x s) x := by
    have hg := ((hf.differentiable one_ne_zero (s * x)).hasDerivAt.scomp x
      ((hasDerivAt_id' x).const_mul s)).const_smul (s ^ n)
    simpa only [F, G, mul_one, smul_smul, pow_succ] using! hg
  exact hasDerivAt_parametric_integral zero_le_one hcF hcG hdiff t

theorem contDiff_dilationAverage {m : ℕ} (hf : ContDiff ℝ m f) (n : ℕ) :
    ContDiff ℝ m (dilationAverage n f) := by
  induction m generalizing n f with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero] at hf ⊢
    exact continuous_dilationAverage hf n
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv] at hf ⊢
    have hf' : ContDiff ℝ 1 f :=
      (contDiff_succ_iff_deriv.mpr hf).of_le (by exact le_add_self)
    have hd := hasDerivAt_dilationAverage hf' n
    refine ⟨fun t ↦ (hd t).differentiableAt, by simp, ?_⟩
    rw [funext (fun t ↦ (hd t).deriv)]
    exact ih hf.2.2 (n + 1)

theorem dilationAverage_euler [CompleteSpace E] (hf : ContDiff ℝ 1 f) (t : ℝ) :
    t • deriv (dilationAverage 1 f) t + (2 : ℝ) • dilationAverage 1 f t = f t := by
  rw [(hasDerivAt_dilationAverage hf 1 t).deriv]
  have hc := hf.continuous
  have hd := hf.continuous_deriv le_rfl
  let H (s : ℝ) := s ^ 2 • f (s * t)
  let G (s : ℝ) := t • s ^ 2 • deriv f (s * t) + (2 : ℝ) • s • f (s * t)
  have hH (s : ℝ) : HasDerivAt H (G s) s := by
    have hp := ((hasDerivAt_id' s).fun_pow 2).smul
      ((hf.differentiable one_ne_zero (s * t)).hasDerivAt.scomp s ((hasDerivAt_id' s).mul_const t))
    apply hp.congr_deriv
    norm_num [G, smul_smul, mul_comm]
  unfold dilationAverage
  simp only [pow_one]
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hH s)
    ((show Continuous G by unfold G; fun_prop).intervalIntegrable _ _)]
  simp [H]

end SpiralWave
