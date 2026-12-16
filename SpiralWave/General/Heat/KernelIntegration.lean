/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Heat.HeatKernel

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace IsSmoothParabolic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} (h : IsSmoothParabolic f D)

theorem integrable_kernel_apply {g : ℝ^2 → H} (hc : Continuous g) {M : ℝ}
    (hb : ∀ y, ‖g y‖ ≤ M) : Integrable (fun y ↦ h.heatKernel y (g y)) := by
  apply (h.integrable_heatKernel.norm.mul_const M).mono'
    (h.heatKernel_continuous.clm_apply hc).aestronglyMeasurable
  exact Eventually.of_forall fun y ↦ ((h.heatKernel y).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _))

theorem integrable_linear_kernel :
    Integrable (fun y ↦ ‖h.heatKernel y‖ * ‖y‖) := by
  obtain ⟨C, _, hc⟩ := h.heatKernel_bound
  apply ((integrable_norm_pow_mul_gaussian h.heatRate_pos 1).const_mul C).mono'
    (h.heatKernel_continuous.norm.mul continuous_norm).aestronglyMeasurable
  exact Eventually.of_forall fun y ↦ by
    change ‖‖h.heatKernel y‖ * ‖y‖‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (hc y) (norm_nonneg _)).trans_eq (by ring)

theorem integrable_kernel_inner {g : ℝ^2 → H} (hc : Continuous g) {M : ℝ}
    (hb : ∀ y, ‖g y‖ ≤ M) (v : ℝ^2) :
    Integrable (fun y ↦ ⟪y, v⟫ • h.heatKernel y (g y)) := by
  apply (h.integrable_linear_kernel.mul_const (‖v‖ * M)).mono'
    ((continuous_id.inner continuous_const).smul
      (h.heatKernel_continuous.clm_apply hc)).aestronglyMeasurable
  refine Eventually.of_forall fun y ↦ ?_
  change ‖⟪y, v⟫ • h.heatKernel y (g y)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul (abs_real_inner_le_norm y v)
    (((h.heatKernel y).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)))
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Gaussian integration by parts. The inverse in the exponent cancels the
diffusion matrix, leaving the same scalar factor as in the heat equation. -/
theorem heatKernel_integral_derivative {g : ℝ^2 → H} {g' : ℝ^2 → ℝ^2 →L[ℝ] H}
    (hg : ∀ y, HasFDerivAt g (g' y) y) {M : ℝ} (hb : ∀ y, ‖g y‖ ≤ M)
    (v : ℝ^2) (hi : Integrable (fun y ↦ h.heatKernel y (D (g' y v)))) :
    (∫ y, h.heatKernel y (D (g' y v))) = (2 : ℝ) • ∫ y, ⟪y, v⟫ • h.heatKernel y (g y) := by
  let K (y : ℝ^2) := h.heatKernel y * D.toContinuousLinearMap
  let K' (y : ℝ^2) := ((-2 : ℝ) • innerSL ℝ y).smulRight (h.heatKernel y)
  have hk (y : ℝ^2) : HasFDerivAt K (K' y) y := by
    let L := (ContinuousLinearMap.mul ℝ (H →L[ℝ] H)).flip D.toContinuousLinearMap
    apply (L.hasFDerivAt.comp y (h.hasFDerivAt_heatKernel y)).congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    change ((2 * ⟪y, w⟫) • (h.heatKernel y * h.heatExponent)) * D.toContinuousLinearMap =
      (-2 * ⟪y, w⟫) • h.heatKernel y
    rw [smul_mul_assoc, heatKernel_mul_diffusion, neg_mul, neg_smul, smul_neg]
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt
  have he : (fun y ↦ K' y v (g y)) =
      fun y ↦ (-2 : ℝ) • ⟪y, v⟫ • h.heatKernel y (g y) := by
    funext y
    simp [K', mul_smul]
  have hi' : Integrable (fun y ↦ K' y v (g y)) := by
    rw [he]
    exact (h.integrable_kernel_inner hc hb v).smul _
  have hi'' : Integrable (fun y ↦ K y (g y)) :=
    h.integrable_kernel_apply (D.toContinuousLinearMap.continuous.comp hc)
      (fun y ↦ (D.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)))
  have hh := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.id ℝ (H →L[ℝ] H)) (v := v)
    (f := K) (f' := K') (g := g) (g' := g') hi' hi hi'' (fun y _ ↦ hk y) (fun y _ ↦ hg y)
  change _ = -(∫ y, K' y v (g y)) at hh
  rw [he, integral_smul, neg_smul, neg_neg] at hh
  exact hh

end IsSmoothParabolic
end SpiralWave
