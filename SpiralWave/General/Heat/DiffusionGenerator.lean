/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Calculus.SpatialRegularity
public import SpiralWave.General.Heat.KernelIntegration
public import SpiralWave.General.Heat.WeightedHeat

@[expose] public noncomputable section

namespace SpiralWave
open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Laplacian Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H}

/-! Arbitrary spatial smoothing, using the semigroup law and the BUC derivative. -/

/-- Each directional derivative evolves by the same matrix diffusion. -/
theorem IsSmoothParabolic.fderiv_diffusionHeat_apply (h : IsSmoothParabolic f D)
    (u : BUC (ℝ^2) H) (u' : BUC (ℝ^2) (ℝ^2 →L[ℝ] H))
    (hu : ∀ x, HasFDerivAt u (u' x) x) (t : ℝ) (x v : ℝ^2) :
    fderiv ℝ (h.diffusionHeat t u) x v =
      h.diffusionHeat t (BUC.postcomp (ContinuousLinearMap.apply ℝ H v) u') x := by
  have hd := ((BUC.evaluation (0 : ℝ^2)).comp (h.diffusionHeat t)).hasFDerivAt.comp x
    (BUC.hasFDerivAt_translate u u' hu x)
  have he (y : ℝ^2) : h.diffusionHeat t (BUC.translate y u) 0 = h.diffusionHeat t u y := by
    rw [← h.translate_diffusionHeat, BUC.translate_apply, zero_add]
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, BUC.evaluation_apply, he] at hd
  rw [hd.fderiv]
  change h.diffusionHeat t (BUC.translate x (BUC.postcomp (ContinuousLinearMap.apply ℝ H v) u')) 0 = _
  rw [← h.translate_diffusionHeat, BUC.translate_apply, zero_add]

theorem IsSmoothParabolic.diffusionGradient_apply_direction (h : IsSmoothParabolic f D)
    (u : BUC (ℝ^2) H) (u' : BUC (ℝ^2) (ℝ^2 →L[ℝ] H))
    (hu : ∀ x, HasFDerivAt u (u' x) x) {t : ℝ} (ht : 0 < t) (v : ℝ^2) :
    BUC.postcomp (ContinuousLinearMap.apply ℝ H v) (h.diffusionGradient t u) =
      h.diffusionHeat t (BUC.postcomp (ContinuousLinearMap.apply ℝ H v) u') := by
  apply BUC.ext
  intro x
  change h.diffusionGradient t u x v = _
  rw [← (h.hasFDerivAt_diffusionHeat ht u x).fderiv]
  exact h.fderiv_diffusionHeat_apply u u' hu t x v

/-! Every spatial derivative of heat evolution is a continuous BUC field,
also for continuously varying positive times and initial data. -/
variable {s : Set ℝ}

theorem IsSmoothParabolic.diffusionHeat_hasBUCRegularity_zero (h : IsSmoothParabolic f D)
    {a : ℝ → ℝ} (ha : ContinuousOn a s)
    (U : ℝ → BUC (ℝ^2) H) (hU : ContinuousOn U s) :
    SpatialRegularity .buc 0 s (fun t x ↦ h.diffusionHeat (a t) (U t) x) := by
  have hp : ContinuousOn (fun t : ℝ ↦ (a t, U t)) s := ha.prodMk hU
  have hc : ContinuousOn (fun t : ℝ ↦ h.diffusionHeat (a t) (U t)) s := by
    simpa only [Function.comp_def] using! h.diffusionSemigroup.jointContinuous.comp_continuousOn hp
  exact SpatialRegularity.zero_of_continuousOn hc

theorem IsSmoothParabolic.diffusionHeat_hasBUCRegularity (h : IsSmoothParabolic f D)
    (k : ℕ) {a : ℝ → ℝ} (ha : ContinuousOn a s) (hapos : ∀ t ∈ s, 0 < a t)
    (U : ℝ → BUC (ℝ^2) H) (hU : ContinuousOn U s) :
    SpatialRegularity .buc k s (fun t x ↦ h.diffusionHeat (a t) (U t) x) := by
  induction k generalizing a U with
  | zero => exact h.diffusionHeat_hasBUCRegularity_zero ha U hU
  | succ k ih =>
      have hzero := h.diffusionHeat_hasBUCRegularity_zero ha U hU
      apply SpatialRegularity.of_fderiv_apply_basis (EuclideanSpace.basisFun (Fin 2) ℝ) hzero
        (fun t ht x ↦ (h.hasFDerivAt_diffusionHeat (hapos t ht) (U t) x).differentiableAt)
      intro i
      let v := EuclideanSpace.basisFun (Fin 2) ℝ i
      let V (t : ℝ) := BUC.postcomp (ContinuousLinearMap.apply ℝ H v)
        (h.diffusionGradient (a t / 2) (U t))
      have hG : ContinuousOn (fun t : ℝ ↦ h.diffusionGradient (a t / 2) (U t)) s := by
        intro t ht
        exact (h.continuousAt_diffusionGradient (half_pos (hapos t ht)) (U t)).comp_continuousWithinAt
          (f := fun r : ℝ ↦ (a r / 2, U r)) (x := t) (((ha.div_const 2).prodMk hU) t ht)
      have hV : ContinuousOn V s :=
        (BUC.postcomp (ContinuousLinearMap.apply ℝ H v)).continuous.comp_continuousOn hG
      have hreg := ih (ha.div_const 2) (fun t ht ↦ half_pos (hapos t ht)) V hV
      apply hreg.congr
      intro t ht x
      have he : h.diffusionHeat (a t) (U t) =
          h.diffusionHeat (a t / 2) (h.diffusionHeat (a t / 2) (U t)) := by
        simpa only [add_halves] using
          h.diffusionHeat_add (half_pos (hapos t ht)).le (half_pos (hapos t ht)).le (U t)
      rw [he]
      exact h.fderiv_diffusionHeat_apply (h.diffusionHeat (a t / 2) (U t))
        (h.diffusionGradient (a t / 2) (U t))
        (h.hasFDerivAt_diffusionHeat (half_pos (hapos t ht)) (U t)) (a t / 2) x v

namespace IsSmoothParabolic
open BUC
variable (h : IsSmoothParabolic f D)

/-! Differentiate the scale of the Gaussian average. Integration by parts
turns the derivative into the heat evolution of the Laplacian. -/

private theorem scale_derivative
    (u : BUC (ℝ^2) H) (v : BUC (ℝ^2) (ℝ^2 →L[ℝ] H))
    (hu : ∀ x, HasFDerivAt u (v x) x) (r : ℝ) :
    let G (y : ℝ^2) := postcomp (h.heatKernel y) (parameterFieldL (translate (r • y) v) y)
    Integrable G ∧ HasDerivAt (fun s ↦ kernelAverage h.integrable_heatKernel s u)
      (∫ y, G y) r := by
  let G (s : ℝ) (y : ℝ^2) := postcomp (h.heatKernel y) (parameterFieldL (translate (s • y) v) y)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    (F := fun s y ↦ postcomp (h.heatKernel y) (translate (s • y) u)) (F' := G)
    (bound := fun y ↦ ‖h.heatKernel y‖ * ‖y‖ * ‖parameterFieldL v‖) univ_mem
  · exact Eventually.of_forall fun s ↦
      (integrable_kernel_translate h.integrable_heatKernel s u).aestronglyMeasurable
  · exact integrable_kernel_translate h.integrable_heatKernel r u
  · have hc : Continuous (fun y : ℝ^2 ↦ r • y) := by fun_prop
    exact ((postcompL.continuous.comp h.heatKernel_continuous).clm_apply
      ((parameterFieldL.continuous.comp (v.continuous_translate.comp hc)).clm_apply
        continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun y s _ ↦ ?_
    have he : parameterFieldL (translate (s • y) v) y = BUC.translate (s • y) (parameterFieldL v y) := rfl
    unfold G
    apply (norm_postcomp_le _ _).trans
    rw [he, norm_translate, mul_assoc, mul_comm ‖y‖]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
  · exact h.integrable_linear_kernel.mul_const _
  · refine Eventually.of_forall fun y s _ ↦ ?_
    have hd := (hasFDerivAt_translate u v hu (s • y)).comp_hasDerivAt s
      ((hasDerivAt_id s).smul_const y)
    simpa only [Function.comp_def, one_smul, id_eq] using!
      (postcomp (h.heatKernel y)).hasFDerivAt.comp_hasDerivAt s hd

private theorem scale_trace
    (v : BUC (ℝ^2) (ℝ^2 →L[ℝ] H)) (w : BUC (ℝ^2) (ℝ^2 →L[ℝ] ℝ^2 →L[ℝ] H))
    (hv : ∀ x, HasFDerivAt v (w x) x) (r : ℝ) (x : ℝ^2) :
    (∫ y, h.heatKernel y (v (x + r • y) y)) =
      (r / 2) • ∫ y, h.heatKernel y (D (hessianTrace (w (x + r • y)))) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let V (i : Fin 2) (y : ℝ^2) := v (x + r • y) (b i)
  let W (i : Fin 2) (y : ℝ^2) := w (x + r • y) (b i) (b i)
  have hV (i : Fin 2) : Continuous (V i) := by
    have := v.continuous
    unfold V
    fun_prop
  have hb (i : Fin 2) (y : ℝ^2) : ‖V i y‖ ≤ ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by rw [b.norm_eq_one, mul_one]; apply norm_apply_le)
  have hi (i : Fin 2) : Integrable (fun y ↦ h.heatKernel y (D (W i y))) := by
    apply h.integrable_kernel_apply (M := ‖D.toContinuousLinearMap‖ * ‖w‖)
    · apply D.toContinuousLinearMap.continuous.comp
      have := w.continuous
      unfold W
      fun_prop
    · intro y
      apply (D.toContinuousLinearMap.le_opNorm _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact ((w _).le_opNorm₂ (b i) (b i)).trans
        (by rw [b.norm_eq_one, mul_one, mul_one]; apply norm_apply_le)
  have he (i : Fin 2) : (∫ y, ⟪y, b i⟫_ℝ • h.heatKernel y (V i y)) =
      (r / 2) • ∫ y, h.heatKernel y (D (W i y)) := by
    have hd (y : ℝ^2) : HasFDerivAt (V i) (r • (w (x + r • y)).flip (b i)) y := by
      apply ((ContinuousLinearMap.apply ℝ H (b i)).hasFDerivAt.comp y
        ((hv _).comp y (((hasFDerivAt_id y).const_smul r).const_add x))).congr_fderiv
      ext z
      simp
    have hh := h.heatKernel_integral_derivative hd (hb i) (b i) (by
      simp only [ _root_.smul_apply, ContinuousLinearMap.flip_apply, map_smul]
      exact (hi i).smul r)
    simp only [_root_.smul_apply, ContinuousLinearMap.flip_apply, map_smul, integral_smul] at hh
    apply smul_right_injective H (two_ne_zero : (2 : ℝ) ≠ 0)
    dsimp only
    rw [← hh, smul_smul, show 2 * (r / 2) = r by ring]
  have hvy (y : ℝ^2) : h.heatKernel y (v (x + r • y) y) =
      ∑ i, ⟪y, b i⟫_ℝ • h.heatKernel y (V i y) := by
    unfold V
    conv => lhs; arg 2; arg 2; rw [← b.sum_repr' y]
    simp only [map_sum, map_smul, real_inner_comm y]
  simp_rw [hvy, hessianTrace_apply, map_sum]
  rw [integral_finsetSum _ (fun i _ ↦ h.integrable_kernel_inner (hV i) (hb i) (b i)),
    integral_finsetSum _ (fun i _ ↦ hi i), Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ he i

theorem hasDerivAt_diffusionHeat (u : BUC (ℝ^2) H) (v : BUC (ℝ^2) (ℝ^2 →L[ℝ] H))
    (w : BUC (ℝ^2) (ℝ^2 →L[ℝ] ℝ^2 →L[ℝ] H))
    (hu : ∀ x, HasFDerivAt u (v x) x) (hv : ∀ x, HasFDerivAt v (w x) x)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ h.diffusionHeat s u)
      (h.diffusionHeat t (postcomp (D.toContinuousLinearMap.comp hessianTrace) w)) t := by
  let r := 2 * Real.sqrt t
  obtain ⟨hi, hd⟩ := h.scale_derivative u v hu r
  have hr := ((hasDerivAt_id' t).sqrt ht.ne').const_mul 2
  apply (hd.scomp t hr).congr_deriv
  ext x
  change (2 * (1 / (2 * Real.sqrt t))) • (evaluation (E := H) x _) = _
  rw [← (evaluation x).integral_comp_comm hi, h.diffusionHeat_apply]
  change (2 * (1 / (2 * Real.sqrt t))) • (∫ y, h.heatKernel y (v (x + r • y) y)) = _
  rw [h.scale_trace v w hv, smul_smul, show 2 * (1 / (2 * Real.sqrt t)) * (r / 2) = 1 by
    unfold r
    field_simp, one_smul]
  rfl

theorem hasDerivWithinAt_diffusionHeat_zero (u : BUC (ℝ^2) H)
    (v : BUC (ℝ^2) (ℝ^2 →L[ℝ] H)) (w : BUC (ℝ^2) (ℝ^2 →L[ℝ] ℝ^2 →L[ℝ] H))
    (hu : ∀ x, HasFDerivAt u (v x) x) (hv : ∀ x, HasFDerivAt v (w x) x) :
    HasDerivWithinAt (fun t ↦ h.diffusionHeat t u)
      (postcomp (D.toContinuousLinearMap.comp hessianTrace) w) (Ici 0) 0 := by
  have hd := fun t (ht : 0 < t) ↦ h.hasDerivAt_diffusionHeat u v w hu hv ht
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (h.continuous_diffusionHeat u).continuousWithinAt self_mem_nhdsWithin
  have hc := (h.continuous_diffusionHeat
    (postcomp (D.toContinuousLinearMap.comp hessianTrace) w)).continuousWithinAt
    (x := 0) (s := Ioi 0) |>.tendsto
  rw [h.diffusionHeat_zero] at hc
  exact hc.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ (hd t ht).deriv.symm)


end IsSmoothParabolic
end SpiralWave
