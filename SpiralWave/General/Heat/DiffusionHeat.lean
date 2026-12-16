/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.FunctionSpaces.BUCIsometries
public import SpiralWave.General.Heat.HeatKernel
public import SpiralWave.General.PDE.MildSolution

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function MeasureTheory Set
open scoped NNReal RealInnerProductSpace Topology

namespace BUC

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance : NormedAddCommGroup (BUC (ℝ^2) E →L[ℝ] BUC (ℝ^2) F) :=
  ContinuousLinearMap.toNormedAddCommGroup

def postcompL : (E →L[ℝ] F) →L[ℝ] BUC (ℝ^2) E →L[ℝ] BUC (ℝ^2) F :=
  ({ toFun := postcomp
     map_add' := fun _ _ ↦ by ext u x; rfl
     map_smul' := fun _ _ ↦ by ext u x; rfl } :
    (E →L[ℝ] F) →ₗ[ℝ] BUC (ℝ^2) E →L[ℝ] BUC (ℝ^2) F).mkContinuous 1
      (fun L ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_postcomp_le L))

variable {K : ℝ^2 → E →L[ℝ] F} (hK : Integrable K)
include hK in
theorem integrable_kernel_translate (r : ℝ) (u : BUC (ℝ^2) E) :
    Integrable (fun y ↦ postcomp (K y) (translate (r • y) u)) := by
  refine (hK.norm.mul_const ‖u‖).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
  · have hc : Continuous (fun p : (E →L[ℝ] F) × ℝ^2 ↦
        postcompL p.1 (translate (r • p.2) u)) :=
      (postcompL.continuous.comp continuous_fst).clm_apply
        (u.continuous_translate.comp (by fun_prop))
    exact hc.comp_aestronglyMeasurable
      (hK.aestronglyMeasurable.prodMk continuous_id.aestronglyMeasurable)
  · exact (norm_postcomp_le _ _).trans_eq (by rw [norm_translate])



/-- Integration of translates against a fixed operator kernel. -/
def kernelAverage (r : ℝ) : BUC (ℝ^2) E →L[ℝ] BUC (ℝ^2) F :=
  ({ toFun := fun u ↦ ∫ y, postcomp (K y) (translate (r • y) u)
     map_add' := fun u v ↦ by
       simp only [map_add]
       exact integral_add (integrable_kernel_translate hK r u) (integrable_kernel_translate hK r v)
     map_smul' := fun c u ↦ by
       simp only [map_smul]
       exact integral_smul c _ } : BUC (ℝ^2) E →ₗ[ℝ] BUC (ℝ^2) F).mkContinuous (∫ y, ‖K y‖)
    (fun u ↦ by
      rw [← integral_mul_const]
      exact norm_integral_le_of_norm_le (hK.norm.mul_const ‖u‖) (Eventually.of_forall fun y ↦
        (norm_postcomp_le _ _).trans_eq (by rw [norm_translate])))

theorem kernelAverage_apply [CompleteSpace F] (r : ℝ) (u : BUC (ℝ^2) E) (x : ℝ^2) :
    kernelAverage hK r u x = ∫ y, K y (u (x + r • y)) :=
  ((evaluation x).integral_comp_comm (integrable_kernel_translate hK r u)).symm

theorem norm_kernelAverage_le (r : ℝ) (u : BUC (ℝ^2) E) :
    ‖kernelAverage hK r u‖ ≤ (∫ y, ‖K y‖) * ‖u‖ := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hK.norm.mul_const ‖u‖) (Eventually.of_forall fun y ↦
    (norm_postcomp_le _ _).trans_eq (by rw [norm_translate]))

theorem continuous_kernelAverage (u : BUC (ℝ^2) E) :
    Continuous (fun r ↦ kernelAverage hK r u) := by
  apply continuous_of_dominated (bound := fun y ↦ ‖K y‖ * ‖u‖)
  · exact fun r ↦ (integrable_kernel_translate hK r u).aestronglyMeasurable
  · exact fun r ↦ Eventually.of_forall fun y ↦ (norm_postcomp_le _ _).trans_eq
      (by rw [norm_translate])
  · exact hK.norm.mul_const _
  · exact Eventually.of_forall fun y ↦ (postcomp (K y)).continuous.comp
      (u.continuous_translate.comp (continuous_id.smul continuous_const))

end BUC

private theorem rotation_sq (c d : ℝ) (h : c ^ 2 + d ^ 2 = 1) (y z : ℝ^2) :
    ‖c • y + d • z‖ ^ 2 + ‖c • z - d • y‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  simp only [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm z y]
  linear_combination (‖y‖ ^ 2 + ‖z‖ ^ 2) * h

private theorem rotate_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c d : ℝ) (h : c ^ 2 + d ^ 2 = 1) (F : ℝ^2 × ℝ^2 → E) :
    (∫ p : ℝ^2 × ℝ^2, F (c • p.1 + d • p.2, c • p.2 - d • p.1)) = ∫ p, F p := by
  let L : WithLp 2 (ℝ^2 × ℝ^2) →ₗᵢ[ℝ] WithLp 2 (ℝ^2 × ℝ^2) :=
    { toFun := fun p ↦ WithLp.toLp 2 (c • p.fst + d • p.snd, c • p.snd - d • p.fst)
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp <;> module
      map_smul' := fun a x ↦ by apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp <;> module
      norm_map' := fun x ↦ by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        exact rotation_sq c d h _ _ }
  let e := L.toLinearIsometryEquiv rfl
  have hp := (WithLp.volume_preserving_ofLp (ℝ^2) (ℝ^2)).comp
    (e.measurePreserving.comp (WithLp.volume_preserving_toLp (ℝ^2) (ℝ^2)))
  exact hp.integral_comp (hp.measurable.measurableEmbedding
    ((WithLp.ofLp_injective 2).comp (e.injective.comp (WithLp.toLp_injective 2)))) F

namespace IsSmoothParabolic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} (h : IsSmoothParabolic f D)

def diffusionHeat (t : ℝ) : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H :=
  BUC.kernelAverage h.integrable_heatKernel (2 * Real.sqrt t)

theorem diffusionHeat_apply (t : ℝ) (u : BUC (ℝ^2) H) (x : ℝ^2) :
    h.diffusionHeat t u x = ∫ y, h.heatKernel y (u (x + (2 * Real.sqrt t) • y)) :=
  BUC.kernelAverage_apply _ _ _ _

@[simp] theorem diffusionHeat_zero (u : BUC (ℝ^2) H) : h.diffusionHeat 0 u = u := by
  ext x
  rw [h.diffusionHeat_apply]
  simp only [Real.sqrt_zero, mul_zero, zero_smul, add_zero]
  rw [← ContinuousLinearMap.integral_apply h.integrable_heatKernel, h.heatKernel_mass]
  rfl

theorem norm_diffusionHeat_le (t : ℝ) (u : BUC (ℝ^2) H) :
    ‖h.diffusionHeat t u‖ ≤ (∫ y, ‖h.heatKernel y‖) * ‖u‖ :=
  BUC.norm_kernelAverage_le _ _ _

theorem continuous_diffusionHeat (u : BUC (ℝ^2) H) :
    Continuous (fun t ↦ h.diffusionHeat t u) :=
  (BUC.continuous_kernelAverage h.integrable_heatKernel u).comp
    (continuous_const.mul Real.continuous_sqrt)

private theorem heatKernel_product (y z : ℝ^2) :
    h.heatKernel y * h.heatKernel z =
      ((-1 / Real.pi) ^ 2) • (NormedSpace.exp ((‖y‖ ^ 2 + ‖z‖ ^ 2) • h.heatExponent) *
        h.heatExponent ^ 2) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)
  have hc := ((Commute.refl h.heatExponent).smul_right (‖z‖ ^ 2)).exp_right
  rw [heatKernel, heatKernel, smul_mul_assoc, mul_smul_comm, smul_smul, add_smul,
    NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _),
    mul_assoc, ← mul_assoc h.heatExponent, hc.eq, sq (-1 / Real.pi), sq h.heatExponent]
  simp only [mul_assoc]

private theorem diffusionHeat_twice (s t : ℝ) (u : BUC (ℝ^2) H) (x : ℝ^2) :
    h.diffusionHeat s (h.diffusionHeat t u) x =
      ∫ p : ℝ^2 × ℝ^2, (h.heatKernel p.1 * h.heatKernel p.2)
        (u (x + (2 * Real.sqrt s) • p.1 + (2 * Real.sqrt t) • p.2)) := by
  have hi := h.integrable_heatKernel
  rw [h.diffusionHeat_apply, Measure.volume_eq_prod, integral_prod]
  · apply integral_congr_ae
    refine Eventually.of_forall fun y ↦ ?_
    dsimp only
    rw [h.diffusionHeat_apply, ← (h.heatKernel y).integral_comp_comm]
    · rfl
    · exact (BUC.evaluation _).integrable_comp (BUC.integrable_kernel_translate hi _ u)
  · refine ((hi.mul_prod hi).norm.mul_const ‖u‖).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · have hk := h.heatKernel_continuous
      have hu := u.continuous
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (u.norm_apply_le _) (norm_nonneg _))

/-- The product kernel depends only on the sum of the squared radii.
An orthogonal change of integration variables combines both translations. -/
theorem diffusionHeat_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u : BUC (ℝ^2) H) :
    h.diffusionHeat (s + t) u = h.diffusionHeat s (h.diffusionHeat t u) := by
  rcases hs.eq_or_lt with he | hs
  · simp [← he]
  let c := Real.sqrt s / Real.sqrt (s + t)
  let d := Real.sqrt t / Real.sqrt (s + t)
  have hp : 0 < s + t := by positivity
  have hn : Real.sqrt (s + t) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hu : c ^ 2 + d ^ 2 = 1 := by
    unfold c d
    rw [div_pow, div_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hs.le, Real.sq_sqrt ht, ← add_div,
      div_self hp.ne']
  ext x
  conv_lhs => rw [← h.diffusionHeat_zero u, h.diffusionHeat_twice, ← rotate_integral c d hu]
  rw [h.diffusionHeat_twice]
  apply integral_congr_ae
  refine Eventually.of_forall fun p ↦ ?_
  have hc : 2 * Real.sqrt (s + t) * c = 2 * Real.sqrt s := by unfold c; field_simp
  have hd : 2 * Real.sqrt (s + t) * d = 2 * Real.sqrt t := by unfold d; field_simp
  dsimp only
  rw [h.heatKernel_product, rotation_sq _ _ hu, ← h.heatKernel_product,
    Real.sqrt_zero, mul_zero, zero_smul, add_zero, smul_add, smul_smul, smul_smul, hc, hd, add_assoc]


theorem translate_diffusionHeat (a : ℝ^2) (t : ℝ) (u : BUC (ℝ^2) H) :
    BUC.translate a (h.diffusionHeat t u) = h.diffusionHeat t (BUC.translate a u) := by
  ext x
  simp only [BUC.translate_apply, diffusionHeat_apply, add_right_comm x a]

theorem precompIsometry_diffusionHeat (e : ℝ^2 ≃ₗᵢ[ℝ] ℝ^2) (t : ℝ) (u : BUC (ℝ^2) H) :
    BUC.precompIsometry e (h.diffusionHeat t u) =
      h.diffusionHeat t (BUC.precompIsometry e u) := by
  ext x
  rw [BUC.precompIsometry_apply, diffusionHeat_apply, diffusionHeat_apply,
    ← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
  simp only [BUC.precompIsometry_apply, heatKernel, map_add, map_smul, e.norm_map]

def diffusionSemigroup : BoundedSemigroup (BUC (ℝ^2) H) where
  op := h.diffusionHeat
  bound := ⟨∫ y, ‖h.heatKernel y‖, integral_nonneg (fun _ ↦ norm_nonneg _)⟩
  norm_bound := h.norm_diffusionHeat_le
  continuous := h.continuous_diffusionHeat
  zero := h.diffusionHeat_zero
  add := fun _ hs _ ht u ↦ h.diffusionHeat_add hs ht u

end IsSmoothParabolic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H}

def IsSmoothParabolic.transportDiffusion (h : IsSmoothParabolic f D) (c : ℝ^2) (t : ℝ) :
    BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H := (BUC.translate (t • c)).comp (h.diffusionHeat t)

theorem IsSmoothParabolic.continuous_transportDiffusion (h : IsSmoothParabolic f D)
    (c : ℝ^2) (u : BUC (ℝ^2) H) : Continuous (fun t ↦ h.transportDiffusion c t u) := by
  exact BUC.continuous_translate_joint.comp
    ((continuous_id.smul continuous_const).prodMk (h.continuous_diffusionHeat u))

theorem IsSmoothParabolic.norm_transportDiffusion_le (h : IsSmoothParabolic f D)
    (c : ℝ^2) (t : ℝ) (u : BUC (ℝ^2) H) : ‖h.transportDiffusion c t u‖ ≤ (∫ y, ‖h.heatKernel y‖) * ‖u‖ := by
  change ‖BUC.translate (t • c) (h.diffusionHeat t u)‖ ≤ _
  rw [BUC.norm_translate]
  exact h.norm_diffusionHeat_le t u

theorem IsSmoothParabolic.transportDiffusion_zero (h : IsSmoothParabolic f D)
    (c : ℝ^2) (u : BUC (ℝ^2) H) : h.transportDiffusion c 0 u = u := by
  change BUC.translate ((0 : ℝ) • c) (h.diffusionHeat 0 u) = _
  rw [zero_smul, h.diffusionHeat_zero, BUC.translate_zero]

theorem IsSmoothParabolic.transportDiffusion_add (h : IsSmoothParabolic f D)
    (c : ℝ^2) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u : BUC (ℝ^2) H) :
    h.transportDiffusion c (s + t) u = h.transportDiffusion c s (h.transportDiffusion c t u) := by
  change BUC.translate ((s + t) • c) (h.diffusionHeat (s + t) u) =
    BUC.translate (s • c) (h.diffusionHeat s (BUC.translate (t • c) (h.diffusionHeat t u)))
  rw [h.diffusionHeat_add hs ht, ← h.translate_diffusionHeat, BUC.translate_add, add_smul]

def IsSmoothParabolic.transportDiffusionSemigroup (h : IsSmoothParabolic f D) (c : ℝ^2) :
    BoundedSemigroup (BUC (ℝ^2) H) where
  op := h.transportDiffusion c
  bound := ⟨∫ y, ‖h.heatKernel y‖, integral_nonneg (fun _ ↦ norm_nonneg _)⟩
  norm_bound := h.norm_transportDiffusion_le c
  continuous := h.continuous_transportDiffusion c
  zero := h.transportDiffusion_zero c
  add := fun _ hs _ ht u ↦ h.transportDiffusion_add c hs ht u

/-! Matrix diffusion commutes with fixed affine spatial isometries. -/
theorem IsSmoothParabolic.affinePullback_diffusionHeat (hp : IsSmoothParabolic f D)
    (e : ℝ^2 ≃ₗᵢ[ℝ] ℝ^2) (b : ℝ^2) (t : ℝ) (u : BUC (ℝ^2) H) :
    BUC.affinePullback e b (hp.diffusionHeat t u) =
      hp.diffusionHeat t (BUC.affinePullback e b u) := by
  simp only [BUC.affinePullback, ContinuousLinearMap.comp_apply,
    hp.translate_diffusionHeat, hp.precompIsometry_diffusionHeat]
end SpiralWave
