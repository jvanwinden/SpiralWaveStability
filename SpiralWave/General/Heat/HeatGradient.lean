/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Heat.DiffusionHeat

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function MeasureTheory Set
open scoped NNReal RealInnerProductSpace Topology

namespace IsSmoothParabolic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} (h : IsSmoothParabolic f D)

local instance : NormedAddCommGroup (H →L[ℝ] ℝ^2 →L[ℝ] H) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The derivative falls on the kernel of the translated convolution. -/
def gradientKernel (y : ℝ^2) : H →L[ℝ] (ℝ^2 →L[ℝ] H) :=
  -(fderiv ℝ h.heatKernel y).flip

theorem gradientKernel_apply (y : ℝ^2) (u : H) :
    h.gradientKernel y u =
      ((-2 : ℝ) • innerSL ℝ y).smulRight ((h.heatKernel y * h.heatExponent) u) := by
  ext v
  simp [gradientKernel, (h.hasFDerivAt_heatKernel y).fderiv]

theorem gradientKernel_continuous : Continuous h.gradientKernel := by
  have he : h.gradientKernel = fun y ↦
      ((StrongDual.smulRightL ℝ (ℝ^2) H) ((-2 : ℝ) • innerSL ℝ y)).comp
        (h.heatKernel y * h.heatExponent) := funext fun y ↦
    ContinuousLinearMap.ext (h.gradientKernel_apply y)
  rw [he]
  have hc := h.heatKernel_continuous
  fun_prop

theorem gradientKernel_bound :
    ∃ M > 0, ∀ y, ‖h.gradientKernel y‖ ≤ M * (‖y‖ * Real.exp (-h.heatRate * ‖y‖ ^ 2)) := by
  obtain ⟨C, hC, hc⟩ := h.heatKernel_bound
  refine ⟨2 * C * ‖h.heatExponent‖ + 1, by positivity, fun y ↦ ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [gradientKernel_apply, ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm,
    norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * ‖y‖ * ((C * Real.exp (-h.heatRate * ‖y‖ ^ 2) * ‖h.heatExponent‖) * ‖x‖) := by
      gcongr
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hc y) (norm_nonneg _))) (norm_nonneg _))
    _ ≤ _ := by
      rw [add_mul, add_mul]
      exact le_add_of_le_of_nonneg (by exact le_of_eq (by ring)) (by positivity)

theorem integrable_gradientKernel : Integrable h.gradientKernel := by
  obtain ⟨M, _, hm⟩ := h.gradientKernel_bound
  have hi := integrable_norm_pow_mul_gaussian h.heatRate_pos 1
  simp only [pow_one] at hi
  exact (hi.const_mul M).mono' h.gradientKernel_continuous.aestronglyMeasurable
    (Eventually.of_forall hm)

private theorem shifted_gradient_bound :
    ∃ B : ℝ^2 → ℝ, Integrable B ∧ ∀ y a, ‖a‖ ≤ 1 → ‖h.gradientKernel (y - a)‖ ≤ B y := by
  obtain ⟨M, hM, hm⟩ := h.gradientKernel_bound
  have hr := h.heatRate_pos
  have hi := (integrable_gaussian (half_pos hr)).add
    (integrable_norm_pow_mul_gaussian (half_pos hr) 1)
  simp only [pow_one] at hi
  refine ⟨_, hi.const_mul (M * Real.exp h.heatRate), fun y a ha ↦ ?_⟩
  have hu : ‖y - a‖ ≤ 1 + ‖y‖ := by linarith [norm_sub_le y a]
  have hl : ‖y‖ ≤ ‖y - a‖ + ‖a‖ := by simpa using norm_add_le (y - a) a
  have hq : ‖y‖ ^ 2 ≤ 2 * ‖y - a‖ ^ 2 + 2 := by
    nlinarith [norm_nonneg (y - a), norm_nonneg y, norm_nonneg a, sq_nonneg (‖y - a‖ - ‖a‖)]
  have he : Real.exp (-h.heatRate * ‖y - a‖ ^ 2) ≤
      Real.exp h.heatRate * Real.exp (-(h.heatRate / 2) * ‖y‖ ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  exact (hm _).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul hu he (Real.exp_pos _).le (by positivity)) hM.le).trans_eq (by simp only [Pi.add_apply]; ring))

private theorem shifted_kernel_deriv (u : BUC (ℝ^2) H) (x : ℝ^2) (r : ℝ) :
    HasFDerivAt (fun a ↦ ∫ y, h.heatKernel (y - a) (u (x + r • y)))
      (BUC.kernelAverage h.integrable_gradientKernel r u x) 0 := by
  obtain ⟨B, hi, hb⟩ := h.shifted_gradient_bound
  rw [BUC.kernelAverage_apply]
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun a y ↦ h.gradientKernel (y - a) (u (x + r • y)))
    (s := Metric.ball 0 1) (bound := fun y ↦ B y * ‖u‖) (Metric.ball_mem_nhds _ zero_lt_one)
    ?_ ?_ ?_ ?_ ?_ ?_).congr_fderiv (by simp)
  · have hc := h.heatKernel_continuous
    have hu := u.continuous
    exact Eventually.of_forall fun a ↦ Continuous.aestronglyMeasurable (by fun_prop)
  · simp only [sub_zero]
    exact (BUC.evaluation x).integrable_comp (BUC.integrable_kernel_translate h.integrable_heatKernel r u)
  · simp only [sub_zero]
    exact (BUC.evaluation x).integrable_comp
      (BUC.integrable_kernel_translate h.integrable_gradientKernel r u) |>.aestronglyMeasurable
  · refine Eventually.of_forall fun y a ha ↦ ?_
    have ha' : ‖a‖ < 1 := by simpa using ha
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hb _ _ ha'.le) (u.norm_apply_le _) (norm_nonneg _)
        ((norm_nonneg _).trans (hb _ _ ha'.le)))
  · exact hi.mul_const _
  · refine Eventually.of_forall fun y a _ ↦ ?_
    have hd := (ContinuousLinearMap.apply ℝ H (u (x + r • y))).hasFDerivAt.comp a
      ((h.hasFDerivAt_heatKernel (y - a)).comp a ((hasFDerivAt_id a).const_sub y))
    apply hd.congr_fderiv
    ext v
    simp [gradientKernel, (h.hasFDerivAt_heatKernel _).fderiv]


def diffusionGradient (t : ℝ) : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) (ℝ^2 →L[ℝ] H) :=
  (2 * Real.sqrt t)⁻¹ • BUC.kernelAverage h.integrable_gradientKernel (2 * Real.sqrt t)

theorem hasFDerivAt_diffusionHeat {t : ℝ} (ht : 0 < t) (u : BUC (ℝ^2) H) (x : ℝ^2) :
    HasFDerivAt (h.diffusionHeat t u) (h.diffusionGradient t u x) x := by
  let r := 2 * Real.sqrt t
  have hr : r ≠ 0 := by unfold r; positivity
  let F (a : ℝ^2) := ∫ y, h.heatKernel (y - a) (u (x + r • y))
  have hd : HasFDerivAt F (BUC.kernelAverage h.integrable_gradientKernel r u x)
      (r⁻¹ • (x - x)) := by
    rw [sub_self, smul_zero]
    exact h.shifted_kernel_deriv u x r
  have he : (h.diffusionHeat t u : ℝ^2 → H) = F ∘ (fun z ↦ r⁻¹ • (z - x)) := by
    funext z
    rw [h.diffusionHeat_apply, comp_apply]
    unfold F
    conv_rhs => rw [← integral_add_left_eq_self _ (r⁻¹ • (z - x))]
    simp only [add_sub_cancel_left, smul_add, smul_inv_smul₀ hr, ← add_assoc,
      show x + (z - x) = z by abel]
    rfl
  rw [he]
  exact (hd.comp x (((hasFDerivAt_id x).sub_const x).const_smul r⁻¹)).congr_fderiv (by
    ext v
    simp [diffusionGradient, r])

def diffusionGradientBound : ℝ := (∫ y, ‖h.gradientKernel y‖) / 2

theorem diffusionGradientBound_nonneg : 0 ≤ h.diffusionGradientBound :=
  div_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _)) two_pos.le

theorem norm_diffusionGradient_le {t : ℝ} (ht : 0 < t) (u : BUC (ℝ^2) H) :
    ‖h.diffusionGradient t u‖ ≤ h.diffusionGradientBound / Real.sqrt t * ‖u‖ := by
  rw [diffusionGradient, _root_.smul_apply, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (BUC.norm_kernelAverage_le _ _ _)
    (by positivity)).trans_eq (by unfold diffusionGradientBound; ring)

theorem continuousAt_diffusionGradient {t : ℝ} (ht : 0 < t) (u : BUC (ℝ^2) H) :
    ContinuousAt (fun p : ℝ × BUC (ℝ^2) H ↦ h.diffusionGradient p.1 p.2) (t, u) := by
  have hc := continuous_apply_of_uniform_bound (BUC.kernelAverage h.integrable_gradientKernel)
    _ (BUC.norm_kernelAverage_le _) (BUC.continuous_kernelAverage _)
  have hr : Continuous (fun p : ℝ × BUC (ℝ^2) H ↦ 2 * Real.sqrt p.1) := by fun_prop
  exact (hr.continuousAt.inv₀ (by dsimp; positivity)).smul
    (hc.comp (hr.prodMk continuous_snd)).continuousAt


end IsSmoothParabolic
end SpiralWave
