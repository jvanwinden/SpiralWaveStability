/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Stationary.Core.ProfileRegularity
public import SpiralWave.General.PDE.WeightedNonlinearReturn

@[expose] public noncomputable section

namespace SpiralWave
open MeasureTheory Set
open scoped ContDiff Laplacian

namespace IsSmoothSpiral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

/-! The spiral's reaction derivative as a norm-continuous periodic family on BUC. -/

section
variable (h : IsSmoothSpiral f D ω₀ m U K w) (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w)

def referenceReactionCoefficient (t : ℝ) : BUC (ℝ^2) (H →L[ℝ] H) :=
  BUC.compContinuous (fderiv ℝ f) (hf.continuous_fderiv (by simp)) (h.referenceBUC hw t)

@[simp] theorem referenceReactionCoefficient_apply (t : ℝ) (x : ℝ^2) :
    h.referenceReactionCoefficient hf hw t x = fderiv ℝ f (U (rotate (-ω₀ * t) x)) := rfl

def referenceReactionOperator (t : ℝ) : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H :=
  BUC.actionL (h.referenceReactionCoefficient hf hw t)

@[simp] theorem referenceReactionOperator_apply (t : ℝ) (u : BUC (ℝ^2) H) (x : ℝ^2) :
    h.referenceReactionOperator hf hw t u x = fderiv ℝ f (U (rotate (-ω₀ * t) x)) (u x) := rfl

theorem continuous_referenceReactionCoefficient : Continuous (h.referenceReactionCoefficient hf hw) :=
  (BUC.continuous_compContinuous (fderiv ℝ f) (hf.continuous_fderiv (by simp))).comp
    (h.continuous_referenceBUC hw)

theorem continuous_referenceReactionOperator : Continuous (h.referenceReactionOperator hf hw) :=
  BUC.actionL.continuous.comp (h.continuous_referenceReactionCoefficient hf hw)

theorem referenceReactionOperator_periodic :
    Function.Periodic (h.referenceReactionOperator hf hw) (rotationPeriod ω₀) := by
  intro t
  ext u x
  simp only [referenceReactionOperator_apply, rotate_time_periodic ω₀ x t]

def periodicReactionOperator :
    PeriodicMap ℝ (rotationPeriod ω₀) (BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H) :=
  PeriodicMap.ofContinuous (ne_of_gt (rotationPeriod_pos ω₀)) (h.referenceReactionOperator hf hw)
    (h.continuous_referenceReactionOperator hf hw) (h.referenceReactionOperator_periodic hf hw)

@[simp] theorem periodicReactionOperator_apply (t : ℝ) :
    h.periodicReactionOperator hf hw t = h.referenceReactionOperator hf hw t := rfl
end

variable (h : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)

variable (hw : ContDiff ℝ ∞ w)

/-! The spiral's linearized laboratory evolution on bounded uniformly continuous data. -/

/-- Both arguments are absolute laboratory times. -/
def laboratoryEvolution (t r : ℝ) : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H :=
  hp.diffusionSemigroup.periodicEvolution
    (h.periodicReactionOperator hp.smooth hw) (t - r) r

@[simp] theorem laboratoryEvolution_initial (r : ℝ) (u : BUC (ℝ^2) H) :
    h.laboratoryEvolution hp hw r r u = u := by
  simp only [laboratoryEvolution, sub_self, BoundedSemigroup.periodicEvolution_initial]

theorem laboratoryEvolution_mild (r : ℝ) (u : BUC (ℝ^2) H) :
    hp.diffusionSemigroup.IsTimeDependentMild
      (fun τ ↦ h.referenceReactionOperator hp.smooth hw (r + τ)) u
      (fun τ ↦ h.laboratoryEvolution hp hw (r + τ) r u) := by
  simpa only [laboratoryEvolution, add_sub_cancel_left, periodicReactionOperator_apply] using
    hp.diffusionSemigroup.periodicEvolution_mild
      (h.periodicReactionOperator hp.smooth hw) r u

/-! The spiral's laboratory evolution as a complex-linear operator family. -/
def complexLaboratoryEvolution
    (t r : ℝ) : BUC (ℝ^2) (ComplexState H) →L[ℂ] BUC (ℝ^2) (ComplexState H) :=
  BUC.complexifyOperatorC (h.laboratoryEvolution hp hw t r)

/-! The actual spiral evolution in coordinates centered at an arbitrary observation point. -/
def localizedReactionCoefficient (a : ℝ^2) (r τ : ℝ) : BUC (ℝ^2) (H →L[ℝ] H) :=
  BUC.translate a (h.referenceReactionCoefficient hp.smooth hw (r + τ))

@[simp] theorem localizedReactionCoefficient_apply (a : ℝ^2) (r τ : ℝ) (x : ℝ^2) :
    h.localizedReactionCoefficient hp hw a r τ x = fderiv ℝ f (U (rotate (-ω₀ * (r + τ)) (x + a))) := rfl

theorem continuous_localizedReactionCoefficient (a : ℝ^2) (r : ℝ) :
    Continuous (h.localizedReactionCoefficient hp hw a r) :=
  (BUC.translate a).continuous.comp
    ((BUC.continuous_compContinuous (fderiv ℝ f) (hp.smooth.continuous_fderiv (by simp))).comp
      ((h.continuous_referenceBUC hw).comp (continuous_const.add continuous_id)))

theorem norm_localizedReactionCoefficient_le (a : ℝ^2) (r τ : ℝ) :
    ‖h.localizedReactionCoefficient hp hw a r τ‖ ≤ ‖h.referenceReactionCoefficient hp.smooth hw 0‖ := by
  rw [localizedReactionCoefficient, BUC.norm_translate]
  apply (BUC.norm_le (norm_nonneg _)).mpr
  intro x
  simpa only [referenceReactionCoefficient_apply, mul_zero, rotate_zero] using
    (h.referenceReactionCoefficient hp.smooth hw 0).norm_apply_le (rotate (-ω₀ * (r + τ)) x)

/-- Elapsed time `τ`, initial time `r`, and spatial center `a`. -/
def localizedEvolution (a : ℝ^2) (r τ : ℝ) : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H :=
  (BUC.translate a).comp ((h.laboratoryEvolution hp hw (r + τ) r).comp (BUC.translate (-a)))

theorem localizedEvolution_apply (a : ℝ^2) (r τ : ℝ) (u : BUC (ℝ^2) H) :
    h.localizedEvolution hp hw a r τ u =
      BUC.translate a (h.laboratoryEvolution hp hw (r + τ) r (BUC.translate (-a) u)) := rfl

theorem localizedEvolution_mild (a : ℝ^2) (r : ℝ) (u : BUC (ℝ^2) H) :
    hp.diffusionSemigroup.IsTimeDependentMild
      (fun τ ↦ BUC.actionL (h.localizedReactionCoefficient hp hw a r τ)) u
      (fun τ ↦ h.localizedEvolution hp hw a r τ u) := by
  have hu := h.laboratoryEvolution_mild hp hw r (BUC.translate (-a) u)
  have hc := (h.continuous_referenceReactionOperator hp.smooth hw).comp
    ((continuous_const (y := r)).add continuous_id)
  have hm := hu.map (hc.clm_apply hu.1) (BUC.translate a) (T := hp.diffusionSemigroup)
    (fun t _ z ↦ hp.translate_diffusionHeat a t z)
    (J := fun τ ↦ BUC.actionL (h.localizedReactionCoefficient hp hw a r τ)) (fun _ ↦ rfl)
  simpa only [BUC.translate_add, add_neg_cancel, BUC.translate_zero,
    localizedEvolution_apply] using hm

/-! The complex period map and its exact relation to the laboratory evolution. -/
def periodMap : BUC (ℝ^2) (ComplexState H) →L[ℂ] BUC (ℝ^2) (ComplexState H) :=
  h.complexLaboratoryEvolution hp hw (rotationPeriod ω₀) 0

/-! The period map on real-valued perturbations and its complexification. -/
def realPeriodMap : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H :=
  h.laboratoryEvolution hp hw (rotationPeriod ω₀) 0

theorem complexify_realPeriodMap : BUC.complexifyOperatorC (h.realPeriodMap hp hw) =
    h.periodMap hp hw := rfl

theorem laboratoryEvolution_add_period {t : ℝ} (ht : 0 ≤ t) :
    h.laboratoryEvolution hp hw (t + rotationPeriod ω₀) 0 =
      (h.laboratoryEvolution hp hw t 0).comp (h.realPeriodMap hp hw) := by
  apply ContinuousLinearMap.ext
  intro u
  simpa only [realPeriodMap, laboratoryEvolution, sub_zero, ContinuousLinearMap.comp_apply] using
    hp.diffusionSemigroup.periodicEvolution_add_period
      (h.periodicReactionOperator hp.smooth hw) (rotationPeriod_pos ω₀).le ht u

/-! Powers of the real period map equal the actual evolution over multiple periods. -/
theorem realPeriodMap_pow (j : ℕ) :
    h.realPeriodMap hp hw ^ j = h.laboratoryEvolution hp hw (j * rotationPeriod ω₀) 0 := by
  induction j with
  | zero =>
    apply ContinuousLinearMap.ext
    intro u
    simp
  | succ j ih =>
    have hj := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (rotationPeriod_pos ω₀).le
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, h.laboratoryEvolution_add_period hp hw hj]
    rfl

/-! Weighted finite-time estimates and spatial localization of the spiral evolution. -/
theorem norm_weighted_laboratoryEvolution_le (a : BUC (ℝ^2) ℝ) {η : ℝ}
    (ha : ∀ x y, ‖a x‖ ≤ Real.exp (η * ‖y - x‖) * ‖a y‖)
    {t r : ℝ} (hrt : r ≤ t) (u : BUC (ℝ^2) H) :
    ‖BUC.scalarAction a (h.laboratoryEvolution hp hw t r u)‖ ≤
      (hp.heatBound : ℝ) * ‖BUC.scalarAction a u‖ *
        Real.exp ((2 * η ^ 2 * ↑hp.heatSpread +
          ↑hp.heatBound * ‖h.periodicReactionOperator hp.smooth hw‖) * (t - r)) := by
  simpa only [add_sub_cancel] using hp.norm_weighted_linear_evolution_le a ha
    (A := fun s ↦ h.referenceReactionCoefficient hp.smooth hw (r + s))
    ((h.continuous_referenceReactionOperator hp.smooth hw).comp (continuous_const.add continuous_id))
    (norm_nonneg (h.periodicReactionOperator hp.smooth hw))
    (fun s _ ↦ (h.periodicReactionOperator hp.smooth hw).norm_apply_le (r + s))
    (h.laboratoryEvolution_mild hp hw r u) (sub_nonneg.mpr hrt)

/-- The extra exponent in the radial weight measures the distance to the input support. -/
theorem norm_weighted_laboratoryEvolution_tail {t r : ℝ} (hrt : r ≤ t)
    (u : BUC (ℝ^2) H) (c : ℝ^2) {R : ℝ} (hz : ∀ y, dist y c < R → u y = 0)
    {η : ℝ} (hη : 0 ≤ η) :
    let a := BUC.radialWeight hη (0 : ℝ^2)
    ‖a c • h.laboratoryEvolution hp hw t r u c‖ ≤
      (hp.heatBound : ℝ) * Real.exp ((2 * (η + 1) ^ 2 * ↑hp.heatSpread +
        ↑hp.heatBound * ‖h.periodicReactionOperator hp.smooth hw‖) * (t - r) - R) *
          ‖BUC.scalarAction a u‖ := by
  intro a
  have he := h.norm_weighted_laboratoryEvolution_le hp hw _
    (BUC.radialWeight_ratio (add_nonneg hη zero_le_one) c) hrt u
  have hi := BUC.norm_radialWeight_le_of_weighted_vanish hη c u hz a
    (BUC.radialWeight_ratio hη 0 c) zero_le_one
  rw [norm_smul]
  apply (mul_le_mul_of_nonneg_left ((BUC.norm_apply_center_le_weighted _ c _).trans he)
    (norm_nonneg (a c))).trans
  rw [← mul_assoc, mul_left_comm ‖a c‖]
  grw [hi]
  rw [one_mul, sub_eq_add_neg _ R, Real.exp_add]
  exact le_of_eq (by ring)

section
variable (hw : ContDiff ℝ ∞ w) {η : ℝ} (hη : 0 ≤ η)

/-! Extension of the spiral laboratory evolution to the weighted completion. -/
theorem norm_complexWeight_laboratoryEvolution_le
    {t r : ℝ} (hrt : r ≤ t) (u : BUC (ℝ^2) (ComplexState H)) :
    ‖BUC.complexWeight (ℝ^2) H hη (h.complexLaboratoryEvolution hp hw t r u)‖ ≤
      2 * (↑hp.heatBound * Real.exp ((2 * η ^ 2 * ↑hp.heatSpread +
        ↑hp.heatBound * ‖h.periodicReactionOperator hp.smooth hw‖) * (t - r))) *
          ‖BUC.complexWeight (ℝ^2) H hη u‖ := by
  apply BUC.norm_weighted_complexifyOperatorC_le _ _ (by positivity) _ u
  intro v
  rw [mul_right_comm (hp.heatBound : ℝ)]
  exact h.norm_weighted_laboratoryEvolution_le hp hw _ (BUC.radialWeight_ratio hη 0) hrt v

theorem exists_complexWeight_laboratoryEvolution_bound {t r : ℝ} (hrt : r ≤ t) :
    ∃ C : ℝ, ∀ u, ‖BUC.complexWeight (ℝ^2) H hη (h.complexLaboratoryEvolution hp hw t r u)‖ ≤
      C * ‖BUC.complexWeight (ℝ^2) H hη u‖ :=
  ⟨_, h.norm_complexWeight_laboratoryEvolution_le hp hw hη hrt⟩

def weightedLaboratoryEvolution (t r : ℝ) :
    WeightedSpace (ℝ^2) H hη →L[ℂ] WeightedSpace (ℝ^2) H hη :=
  operatorOnRangeClosure (BUC.complexWeight (ℝ^2) H hη) (h.complexLaboratoryEvolution hp hw t r)

theorem weightedLaboratoryEvolution_inclusion
    {t r : ℝ} (hrt : r ≤ t) (u : BUC (ℝ^2) (ComplexState H)) :
    h.weightedLaboratoryEvolution hp hw hη t r (WeightedSpace.inclusion hη u) =
      WeightedSpace.inclusion hη (h.complexLaboratoryEvolution hp hw t r u) :=
  operatorOnRangeClosure_apply _ _ (h.exists_complexWeight_laboratoryEvolution_bound hp hw hη hrt) u

theorem norm_weightedLaboratoryEvolution_le {t r : ℝ} (hrt : r ≤ t) :
    ‖h.weightedLaboratoryEvolution hp hw hη t r‖ ≤
      2 * (↑hp.heatBound * Real.exp ((2 * η ^ 2 * ↑hp.heatSpread +
        ↑hp.heatBound * ‖h.periodicReactionOperator hp.smooth hw‖) * (t - r))) :=
  norm_operatorOnRangeClosure_le _ _ (by positivity)
    (h.norm_complexWeight_laboratoryEvolution_le hp hw hη hrt)

def weightedPeriodMap : WeightedSpace (ℝ^2) H hη →L[ℂ] WeightedSpace (ℝ^2) H hη :=
  h.weightedLaboratoryEvolution hp hw hη (rotationPeriod ω₀) 0

theorem weightedPeriodMap_inclusion (u : BUC (ℝ^2) (ComplexState H)) :
    h.weightedPeriodMap hp hw hη (WeightedSpace.inclusion hη u) =
      WeightedSpace.inclusion hη (h.periodMap hp hw u) :=
  h.weightedLaboratoryEvolution_inclusion hp hw hη (rotationPeriod_pos ω₀).le u

/-! Strong continuity and the return-time identity on the weighted completion. -/
theorem weightedLaboratoryEvolution_bound_slab (r b : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc r b, ‖h.weightedLaboratoryEvolution hp hw hη t r‖ ≤ C := by
  let c (t : ℝ) := 2 * (↑hp.heatBound * Real.exp ((2 * η ^ 2 * ↑hp.heatSpread +
    ↑hp.heatBound * ‖h.periodicReactionOperator hp.smooth hw‖) * (t - r)))
  have hc : Continuous c := by unfold c; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc r b)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht ↦ ?_⟩
  exact (h.norm_weightedLaboratoryEvolution_le hp hw hη ht.1).trans
    ((le_abs_self (c t)).trans ((hC t ht).trans (le_max_left _ _)))

theorem weightedLaboratoryEvolution_add_period {t : ℝ} (ht : 0 ≤ t) (u : WeightedSpace (ℝ^2) H hη) :
    h.weightedLaboratoryEvolution hp hw hη (t + rotationPeriod ω₀) 0 u =
      h.weightedLaboratoryEvolution hp hw hη t 0 (h.weightedPeriodMap hp hw hη u) := by
  refine (WeightedSpace.denseRange_inclusion hη).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨v, rfl⟩
  rw [h.weightedLaboratoryEvolution_inclusion hp hw hη (add_nonneg ht (rotationPeriod_pos ω₀).le),
    h.weightedPeriodMap_inclusion, h.weightedLaboratoryEvolution_inclusion hp hw hη ht]
  unfold complexLaboratoryEvolution
  rw [h.laboratoryEvolution_add_period hp hw ht, BUC.complexifyOperatorC_comp]
  rfl
end

/-! Classical regularity for the evolution from the reference profile. -/
theorem laboratoryEvolution_mild_zero (u : BUC (ℝ^2) H) :
    hp.diffusionSemigroup.IsTimeDependentMild (h.referenceReactionOperator hp.smooth hw) u
      (fun t ↦ h.laboratoryEvolution hp hw t 0 u) := by
  simpa only [zero_add] using h.laboratoryEvolution_mild hp hw 0 u

theorem laboratoryEvolution_spatial_hasBUCRegularity (u : BUC (ℝ^2) H) (k : ℕ) :
    SpatialRegularity .buc k (Ioi 0) (fun t x ↦ h.laboratoryEvolution hp hw t 0 u x) :=
  (h.laboratoryEvolution_mild_zero hp hw u).spatial_hasBUCRegularity
    (h.continuous_referenceReactionCoefficient hp.smooth hw) (fun j ↦
      (h.reference_hasBUCRegularity hp hw j).comp (fderiv ℝ f) (hp.smooth.fderiv_right (by simp))) k

theorem laboratoryEvolution_spatial_smooth {t : ℝ} (ht : 0 < t)
    (u : BUC (ℝ^2) H) : ContDiff ℝ ∞ (h.laboratoryEvolution hp hw t 0 u) :=
  contDiff_infty.mpr fun k ↦ (h.laboratoryEvolution_spatial_hasBUCRegularity hp hw u k).contDiff ht

theorem laboratoryEvolution_hasDerivAt {t : ℝ} (ht : 0 < t) (u : BUC (ℝ^2) H) (x : ℝ^2) :
    HasDerivAt (fun s ↦ h.laboratoryEvolution hp hw s 0 u x)
      (D (Δ (h.laboratoryEvolution hp hw t 0 u : ℝ^2 → H) x) +
        fderiv ℝ f (U (rotate (-ω₀ * t) x)) (h.laboratoryEvolution hp hw t 0 u x)) t :=
  (h.laboratoryEvolution_mild_zero hp hw u).hasDerivAt_reactionDiffusion_apply
    (h.continuous_referenceReactionOperator hp.smooth hw)
    (h.laboratoryEvolution_spatial_hasBUCRegularity hp hw u 2) ht x

theorem laboratoryEvolution_spaceTime_smooth (u : BUC (ℝ^2) H) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ^2 ↦ h.laboratoryEvolution hp hw p.1 0 u p.2)
      (Ioi 0 ×ˢ univ) := by
  have hc := (hp.smooth.fderiv_right (m := ∞) (by simp)).comp (contDiff_rotating_profile h.smooth ω₀)
  exact spaceTime_smooth_of_evolution
    (J := fun t x ↦ fderiv ℝ f (U (rotate (-ω₀ * t) x)) (h.laboratoryEvolution hp hw t 0 u x))
    (h.laboratoryEvolution_spatial_hasBUCRegularity hp hw u)
    (fun _ ht ↦ h.laboratoryEvolution_hasDerivAt hp hw ht u)
    (fun m k hreg ↦ (SpatialRegularity.of_contDiffOn isOpen_Ioi hc.contDiffOn m k).clm_apply hreg)

/-! Joint smoothness and the classical PDE for complex spiral perturbations. -/
theorem complexLaboratoryEvolution_spatial_smooth {t : ℝ} (ht : 0 < t)
    (u : BUC (ℝ^2) (ComplexState H)) : ContDiff ℝ ∞ (h.complexLaboratoryEvolution hp hw t 0 u) :=
  BUC.contDiff_complexOfParts (h.laboratoryEvolution_spatial_smooth hp hw ht _)
    (h.laboratoryEvolution_spatial_smooth hp hw ht _)

theorem complexLaboratoryEvolution_spaceTime_smooth (u : BUC (ℝ^2) (ComplexState H)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ^2 ↦ h.complexLaboratoryEvolution hp hw p.1 0 u p.2)
      (Ioi 0 ×ˢ univ) :=
  (realToComplex.contDiff.comp_contDiffOn
    (h.laboratoryEvolution_spaceTime_smooth hp hw (BUC.postcomp vectorRe u))).add
    (imaginaryToComplexCLM.contDiff.comp_contDiffOn
      (h.laboratoryEvolution_spaceTime_smooth hp hw (BUC.postcomp vectorIm u)))

theorem complexLaboratoryEvolution_hasDerivAt {t : ℝ} (ht : 0 < t)
    (u : BUC (ℝ^2) (ComplexState H)) (x : ℝ^2) :
    HasDerivAt (fun s ↦ h.complexLaboratoryEvolution hp hw s 0 u x)
      (complexify D.toContinuousLinearMap (Δ (h.complexLaboratoryEvolution hp hw t 0 u : ℝ^2 → ComplexState H) x) +
        complexify (fderiv ℝ f (U (rotate (-ω₀ * t) x)))
          (h.complexLaboratoryEvolution hp hw t 0 u x)) t := by
  have hs (v : BUC (ℝ^2) H) : ContDiff ℝ 2 (h.laboratoryEvolution hp hw t 0 v) :=
    (h.laboratoryEvolution_spatial_smooth hp hw ht v).of_le (by simp)
  exact BUC.hasDerivAt_complexOfParts
    (u := fun s ↦ h.laboratoryEvolution hp hw s 0 (BUC.postcomp vectorRe u))
    (v := fun s ↦ h.laboratoryEvolution hp hw s 0 (BUC.postcomp vectorIm u))
    D.toContinuousLinearMap _ (hs _) (hs _) (h.laboratoryEvolution_hasDerivAt hp hw ht _ x)
    (h.laboratoryEvolution_hasDerivAt hp hw ht _ x)
end IsSmoothSpiral
end SpiralWave
