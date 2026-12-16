/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Heat.HeatGradient
public import SpiralWave.General.FunctionSpaces.WeightedEstimates

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function MeasureTheory Set
open scoped NNReal Topology

theorem exp_linear_le_gaussian {b : ℝ} (hb : 0 < b) (r s : ℝ) :
    Real.exp (s * r) ≤ Real.exp (b / 2 * r ^ 2) * Real.exp (s ^ 2 / (2 * b)) := by
  rw [← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (b * r - s)]

namespace BUC

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem norm_weighted_kernelAverage {K : ℝ^2 → E →L[ℝ] F} (hK : Integrable K)
    {b : ℝ} (hb : 0 < b)
    (hi : Integrable (fun y ↦ ‖K y‖ * Real.exp (b / 2 * ‖y‖ ^ 2)))
    (a : BUC (ℝ^2) ℝ) {η t : ℝ}
    (ha : ∀ x y, ‖a x‖ ≤ Real.exp (η * ‖y - x‖) * ‖a y‖)
    (ht : 0 ≤ t) (u : BUC (ℝ^2) E) :
    ‖scalarAction a (kernelAverage hK (2 * Real.sqrt t) u)‖ ≤
      (∫ y, ‖K y‖ * Real.exp (b / 2 * ‖y‖ ^ 2)) *
        Real.exp (2 * η ^ 2 * b⁻¹ * t) * ‖scalarAction a u‖ := by
  let r := 2 * Real.sqrt t
  have hI : 0 ≤ ∫ y, ‖K y‖ * Real.exp (b / 2 * ‖y‖ ^ 2) :=
    integral_nonneg (fun _ ↦ by positivity)
  apply (norm_le (by positivity)).mpr
  intro x
  rw [scalarAction_apply, kernelAverage_apply, ← integral_smul, ← integral_mul_const,
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hi.mul_const _).mul_const _)
  refine Eventually.of_forall fun y ↦ ?_
  have hw := ha x (x + r • y)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (show 0 ≤ r by unfold r; positivity), ← mul_assoc] at hw
  have he := exp_linear_le_gaussian hb ‖y‖ (η * r)
  rw [show (η * r) ^ 2 / (2 * b) = 2 * η ^ 2 * b⁻¹ * t by
    unfold r
    rw [mul_pow, mul_pow, Real.sq_sqrt ht]
    ring] at he
  have hu := (scalarAction a u).norm_apply_le (x + r • y)
  rw [scalarAction_apply, norm_smul] at hu
  rw [norm_smul]
  refine (mul_le_mul (hw.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
    ((K y).le_opNorm _) (norm_nonneg _) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by unfold r; ring)) (mul_le_mul_of_nonneg_left hu (by positivity))

end BUC

namespace IsSmoothParabolic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} (h : IsSmoothParabolic f D)

local instance : NormedAddCommGroup (H →L[ℝ] ℝ^2 →L[ℝ] H) :=
  ContinuousLinearMap.toNormedAddCommGroup

def heatSpread : ℝ≥0 := ⟨h.heatRate⁻¹, inv_nonneg.mpr h.heatRate_pos.le⟩

def heatBound : ℝ≥0 :=
  ⟨∫ y, ‖h.heatKernel y‖ * Real.exp (h.heatRate / 2 * ‖y‖ ^ 2), integral_nonneg (fun _ ↦ by positivity)⟩

theorem weighted_heatKernel_integrable :
    Integrable (fun y ↦ ‖h.heatKernel y‖ * Real.exp (h.heatRate / 2 * ‖y‖ ^ 2)) := by
  obtain ⟨M, _, hm⟩ := h.heatKernel_bound
  apply ((integrable_gaussian (half_pos h.heatRate_pos)).const_mul M).mono'
  · have := h.heatKernel_continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  refine Eventually.of_forall fun y ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_right (hm y) (Real.exp_pos _).le).trans_eq
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

theorem norm_scalarAction_diffusionHeat_le (a : BUC (ℝ^2) ℝ) {η t : ℝ}
    (ha : ∀ x y, ‖a x‖ ≤ Real.exp (η * ‖y - x‖) * ‖a y‖)
    (ht : 0 ≤ t) (u : BUC (ℝ^2) H) :
    ‖BUC.scalarAction a (h.diffusionHeat t u)‖ ≤
      (h.heatBound : ℝ) * Real.exp (2 * η ^ 2 * h.heatSpread * t) * ‖BUC.scalarAction a u‖ :=
  BUC.norm_weighted_kernelAverage h.integrable_heatKernel h.heatRate_pos
    h.weighted_heatKernel_integrable a ha ht u

theorem exists_weighted_diffusionGradient_bound (a : BUC (ℝ^2) ℝ) {η : ℝ}
    (ha : ∀ x y, ‖a x‖ ≤ Real.exp (η * ‖y - x‖) * ‖a y‖) (T : ℝ) :
    ∃ C ≥ 0, ∀ t ∈ Ioc 0 T, ∀ u : BUC (ℝ^2) H,
      ‖BUC.scalarAction a (h.diffusionGradient t u)‖ ≤ C / Real.sqrt t * ‖BUC.scalarAction a u‖ := by
  let W (y : ℝ^2) := ‖h.gradientKernel y‖ * Real.exp (h.heatRate / 2 * ‖y‖ ^ 2)
  have hi : Integrable W := by
    obtain ⟨M, _, hm⟩ := h.gradientKernel_bound
    apply ((integrable_norm_pow_mul_gaussian (half_pos h.heatRate_pos) 1).const_mul M).mono'
    · unfold W
      have := h.gradientKernel_continuous
      exact (this.norm.mul (by fun_prop)).aestronglyMeasurable
    refine Eventually.of_forall fun y ↦ ?_
    unfold W
    rw [Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_right (hm y) (Real.exp_pos _).le).trans_eq
    rw [mul_assoc, mul_assoc, ← Real.exp_add, pow_one]
    ring_nf
  let c := 2 * η ^ 2 * h.heatRate⁻¹
  have hc : 0 ≤ c := by have := h.heatRate_pos; unfold c; positivity
  have hw : 0 ≤ ∫ y, W y := integral_nonneg (fun _ ↦ by unfold W; positivity)
  refine ⟨(∫ y, W y) * Real.exp (c * T) / 2, by positivity, fun t ht u ↦ ?_⟩
  have hh := BUC.norm_weighted_kernelAverage h.integrable_gradientKernel h.heatRate_pos
    hi a ha ht.1.le u
  rw [diffusionGradient, _root_.smul_apply, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  change (2 * Real.sqrt t)⁻¹ * ((∫ y, W y) * Real.exp (c * t) * _) ≤ _
  rw [show (∫ y, W y) * Real.exp (c * T) / 2 / Real.sqrt t =
      (2 * Real.sqrt t)⁻¹ * ((∫ y, W y) * Real.exp (c * T)) by ring, mul_assoc (2 * Real.sqrt t)⁻¹ ((∫ y, W y) * Real.exp (c * T))]
  gcongr
  exact ht.2

end IsSmoothParabolic
end SpiralWave
