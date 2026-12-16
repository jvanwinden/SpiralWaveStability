/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Heat.DiffusionGenerator
public import SpiralWave.General.Calculus.MixedRegularity

@[expose] public noncomputable section

namespace SpiralWave
open Filter MeasureTheory Set
open scoped ContDiff Laplacian Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H}

/-! A continuous BUC forcing produces a BUC spatial derivative of its Duhamel integral. -/
theorem ae_mem_duhamelInterval {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ s ∂volume.restrict (uIoc (0 : ℝ) t), s ∈ Ioo 0 t := by
  rw [uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

def IsSmoothParabolic.duhamel (h : IsSmoothParabolic f D)
    (J : ℝ → BUC (ℝ^2) H) (t : ℝ) : BUC (ℝ^2) H :=
  ∫ s in (0 : ℝ)..t, h.diffusionHeat (t - s) (J s)

def IsSmoothParabolic.duhamelGradient (h : IsSmoothParabolic f D)
    (J : ℝ → BUC (ℝ^2) H) (t : ℝ) : BUC (ℝ^2) (ℝ^2 →L[ℝ] H) :=
  ∫ s in (0 : ℝ)..t, h.diffusionGradient (t - s) (J s)

theorem IsSmoothParabolic.continuous_duhamelIntegrand (h : IsSmoothParabolic f D)
    {J : ℝ → BUC (ℝ^2) H} (hJ : Continuous J) (t : ℝ) :
    Continuous (fun s : ℝ ↦ h.diffusionHeat (t - s) (J s)) := by
  have hc : Continuous (fun s : ℝ ↦ (t - s, J s)) := (continuous_const.sub continuous_id).prodMk hJ
  simpa only [Function.comp_def] using! h.diffusionSemigroup.jointContinuous.comp hc

theorem IsSmoothParabolic.continuousOn_duhamelGradientIntegrand (h : IsSmoothParabolic f D)
    {J : ℝ → BUC (ℝ^2) H} (hJ : Continuous J) (t : ℝ) :
    ContinuousOn (fun s : ℝ ↦ h.diffusionGradient (t - s) (J s)) (Iio t) := by
  have hc : Continuous (fun s : ℝ ↦ (t - s, J s)) := (continuous_const.sub continuous_id).prodMk hJ
  intro s hs
  exact ((h.continuousAt_diffusionGradient (sub_pos.mpr hs) (J s)).comp
    (f := fun r : ℝ ↦ (t - r, J r)) (x := s) hc.continuousAt).continuousWithinAt

theorem IsSmoothParabolic.aestronglyMeasurable_duhamelGradientIntegrand
    (h : IsSmoothParabolic f D) {J : ℝ → BUC (ℝ^2) H} (hJ : Continuous J)
    {t : ℝ} (ht : 0 ≤ t) :
    AEStronglyMeasurable (fun s : ℝ ↦ h.diffusionGradient (t - s) (J s))
      (volume.restrict (uIoc (0 : ℝ) t)) := by
  have : SecondCountableTopologyEither ℝ (BUC (ℝ^2) (ℝ^2 →L[ℝ] H)) := ⟨Or.inl inferInstance⟩
  rw [uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
  have hc : ContinuousOn (fun s : ℝ ↦ h.diffusionGradient (t - s) (J s)) (Ioo 0 t) :=
    (h.continuousOn_duhamelGradientIntegrand hJ t).mono (fun _ hs ↦ hs.2)
  exact hc.aestronglyMeasurable measurableSet_Ioo

theorem IsSmoothParabolic.duhamelGradient_integrand_bound (h : IsSmoothParabolic f D)
    (J : ℝ → BUC (ℝ^2) H) {t M : ℝ} (hM : ∀ s ∈ Icc 0 t, ‖J s‖ ≤ M)
    {s : ℝ} (hs : s ∈ Ioo 0 t) :
    ‖h.diffusionGradient (t - s) (J s)‖ ≤
      (h.diffusionGradientBound * M) * (1 / Real.sqrt (t - s)) := by
  apply (h.norm_diffusionGradient_le (sub_pos.mpr hs.2) (J s)).trans
  calc
    (h.diffusionGradientBound / Real.sqrt (t - s)) * ‖J s‖ ≤
        (h.diffusionGradientBound / Real.sqrt (t - s)) * M :=
      mul_le_mul_of_nonneg_left (hM s ⟨hs.1.le, hs.2.le⟩)
        (div_nonneg h.diffusionGradientBound_nonneg (Real.sqrt_nonneg _))
    _ = _ := by ring

theorem IsSmoothParabolic.intervalIntegrable_duhamelGradientIntegrand
    (h : IsSmoothParabolic f D) {J : ℝ → BUC (ℝ^2) H} (hJ : Continuous J)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ ↦ h.diffusionGradient (t - s) (J s)) volume 0 t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hJ.continuousOn : ContinuousOn J (Icc 0 t))
  apply ((intervalIntegrable_inv_sqrt_sub ht).const_mul (h.diffusionGradientBound * M)).mono_fun'
    (h.aestronglyMeasurable_duhamelGradientIntegrand hJ ht)
  filter_upwards [ae_mem_duhamelInterval ht] with s hs
  exact h.duhamelGradient_integrand_bound J hM hs

theorem IsSmoothParabolic.continuous_duhamelIntegrand_apply (h : IsSmoothParabolic f D)
    {J : ℝ → BUC (ℝ^2) H} (hJ : Continuous J) (t : ℝ) (x : ℝ^2) :
    Continuous (fun s : ℝ ↦ h.diffusionHeat (t - s) (J s) x) := by
  simpa only [Function.comp_def] using!
    (BUC.evaluation x).continuous.comp (h.continuous_duhamelIntegrand hJ t)

theorem IsSmoothParabolic.duhamel_apply (h : IsSmoothParabolic f D)
    {J : ℝ → BUC (ℝ^2) H} (hJ : Continuous J) (t : ℝ) (x : ℝ^2) :
    h.duhamel J t x = ∫ s in (0 : ℝ)..t, h.diffusionHeat (t - s) (J s) x := by
  change BUC.evaluation x (∫ s in (0 : ℝ)..t, h.diffusionHeat (t - s) (J s)) = _
  exact ((BUC.evaluation x).intervalIntegral_comp_comm
    ((h.continuous_duhamelIntegrand hJ t).intervalIntegrable (μ := volume) 0 t)).symm

theorem IsSmoothParabolic.duhamelGradient_apply (h : IsSmoothParabolic f D)
    {J : ℝ → BUC (ℝ^2) H} (hJ : Continuous J) {t : ℝ} (ht : 0 ≤ t) (x : ℝ^2) :
    h.duhamelGradient J t x = ∫ s in (0 : ℝ)..t, h.diffusionGradient (t - s) (J s) x := by
  have : CompleteSpace H := inferInstance
  have : CompleteSpace (ℝ^2 →L[ℝ] H) :=
    (SeparatingDual.completeSpace_continuousLinearMap_iff ℝ (ℝ^2) H).mpr inferInstance
  change BUC.evaluation x (∫ s in (0 : ℝ)..t, h.diffusionGradient (t - s) (J s)) = _
  simpa only using! ((BUC.evaluation (E := ℝ^2 →L[ℝ] H) x).intervalIntegral_comp_comm
    (h.intervalIntegrable_duhamelGradientIntegrand hJ ht)).symm

/-- No spatial derivative of the forcing is needed for the first derivative
of its Duhamel integral. -/
theorem IsSmoothParabolic.hasFDerivAt_duhamel (h : IsSmoothParabolic f D)
    {J : ℝ → BUC (ℝ^2) H} (hJ : Continuous J) {t : ℝ} (ht : 0 ≤ t) (x₀ : ℝ^2) :
    HasFDerivAt (h.duhamel J t) (h.duhamelGradient J t x₀) x₀ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hJ.continuousOn : ContinuousOn J (Icc 0 t))
  have he : (h.duhamel J t : ℝ^2 → H) =
      fun x ↦ ∫ s in (0 : ℝ)..t, h.diffusionHeat (t - s) (J s) x := funext (h.duhamel_apply hJ t)
  rw [he, h.duhamelGradient_apply hJ ht]
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (s := univ) (Filter.univ_mem)
    (F' := fun x s ↦ h.diffusionGradient (t - s) (J s) x)
    (bound := fun s ↦ (h.diffusionGradientBound * M) * (1 / Real.sqrt (t - s)))
  · exact Eventually.of_forall fun x ↦
      (h.continuous_duhamelIntegrand_apply hJ t x).aestronglyMeasurable
  · exact (h.continuous_duhamelIntegrand_apply hJ t x₀).intervalIntegrable 0 t
  · simpa only [Function.comp_def] using!
      (BUC.evaluation (E := ℝ^2 →L[ℝ] H) x₀).continuous.comp_aestronglyMeasurable
        (h.aestronglyMeasurable_duhamelGradientIntegrand hJ ht)
  · filter_upwards [ae_mem_duhamelInterval ht] with s hs
    intro x _
    exact (BUC.norm_apply_le _ _).trans (h.duhamelGradient_integrand_bound J hM hs)
  · exact (intervalIntegrable_inv_sqrt_sub ht).const_mul _
  · filter_upwards [ae_mem_duhamelInterval ht] with s hs
    exact fun x _ ↦ h.hasFDerivAt_diffusionHeat (sub_pos.mpr hs.2) (J s) x

theorem IsSmoothParabolic.duhamel_contDiff_one (h : IsSmoothParabolic f D)
    {J : ℝ → BUC (ℝ^2) H} (hJ : Continuous J) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ 1 (h.duhamel J t) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  exact ⟨h.duhamelGradient J t, (h.duhamelGradient J t).continuous, h.hasFDerivAt_duhamel hJ ht⟩

/-! Positive-time BUC continuity of the spatial derivative of a Duhamel term. -/
theorem IsSmoothParabolic.continuousAt_duhamelGradient (h : IsSmoothParabolic f D)
    {J : ℝ → BUC (ℝ^2) H} (hJ : Continuous J) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (h.duhamelGradient J) t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hJ.continuousOn : ContinuousOn J (Icc 0 (2 * t)))
  have hM₀ : 0 ≤ M := (norm_nonneg (J 0)).trans (hM 0 ⟨le_rfl, by positivity⟩)
  let F (s r : ℝ) := h.diffusionGradient (s - s * r) (J (s * r))
  have he : h.duhamelGradient J = fun s : ℝ ↦ s • ∫ r in Ioo (0 : ℝ) 1, F s r := by
    funext s
    rw [duhamelGradient, ← BoundedSemigroup.integral_rescale_unit, integral_Icc_eq_integral_Ioc,
      restrict_Ioo_eq_restrict_Ioc]
  rw [he]
  have hae := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  apply continuousAt_id.smul
  apply continuousAt_of_dominated (bound := fun r : ℝ ↦
    (h.diffusionGradientBound * M / Real.sqrt (t / 2)) * (1 / Real.sqrt (1 - r)))
  · filter_upwards [lt_mem_nhds ht] with s hs
    have : SecondCountableTopologyEither ℝ (BUC (ℝ^2) (ℝ^2 →L[ℝ] H)) := ⟨Or.inl inferInstance⟩
    have hc : ContinuousOn (F s) (Ioo 0 1) :=
      (h.continuousOn_duhamelGradientIntegrand hJ s).comp
        (continuous_const.mul continuous_id).continuousOn
        (fun _ hr ↦ mul_lt_of_lt_one_right hs hr.2)
    exact hc.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [Ioo_mem_nhds (half_lt_self ht) (show t < 2 * t by linarith)] with s hs
    have hs₀ := (half_pos ht).trans hs.1
    filter_upwards [hae] with r hr
    apply (h.duhamelGradient_integrand_bound J (t := s) (M := M)
      (fun x hx ↦ hM x ⟨hx.1, hx.2.trans hs.2.le⟩)
      ⟨mul_pos hs₀ hr.1, mul_lt_of_lt_one_right hs₀ hr.2⟩).trans
    rw [← mul_one_sub, Real.sqrt_mul hs₀.le, ← mul_div_assoc, mul_one, ← div_div]
    have := h.diffusionGradientBound_nonneg
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr (half_pos ht)) (Real.sqrt_le_sqrt hs.1.le)) (Real.sqrt_nonneg _)
  · rw [restrict_Ioo_eq_restrict_Ioc]
    exact ((intervalIntegrable_inv_sqrt_sub zero_le_one).const_mul _).1
  · filter_upwards [hae] with r hr
    exact (h.continuousAt_diffusionGradient (sub_pos.mpr (mul_lt_of_lt_one_right ht hr.2))
      (J (t * r))).comp (f := fun s : ℝ ↦ (s - s * r, J (s * r))) (x := t) (by fun_prop)

/-! Commutation with derivatives of the forcing gives a second spatial derivative. -/
theorem IsSmoothParabolic.duhamelGradient_apply_direction (h : IsSmoothParabolic f D)
    {J : ℝ → BUC (ℝ^2) H} (hJ : Continuous J)
    (J' : ℝ → BUC (ℝ^2) (ℝ^2 →L[ℝ] H)) {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ s ∈ Ioo 0 t, ∀ x, HasFDerivAt (J s) (J' s x) x) (v : ℝ^2) :
    BUC.postcomp (ContinuousLinearMap.apply ℝ H v) (h.duhamelGradient J t) =
      h.duhamel (fun s ↦ BUC.postcomp (ContinuousLinearMap.apply ℝ H v) (J' s)) t := by
  have : CompleteSpace H := inferInstance
  have : CompleteSpace (ℝ^2 →L[ℝ] H) :=
    (SeparatingDual.completeSpace_continuousLinearMap_iff ℝ (ℝ^2) H).mpr inferInstance
  let L := BUC.postcomp (α := ℝ^2) (ContinuousLinearMap.apply ℝ H v)
  change L (∫ s in (0 : ℝ)..t, h.diffusionGradient (t - s) (J s)) =
    ∫ s in (0 : ℝ)..t, h.diffusionHeat (t - s) (L (J' s))
  rw [← L.intervalIntegral_comp_comm (h.intervalIntegrable_duhamelGradientIntegrand hJ ht)]
  apply intervalIntegral.integral_congr_ae
  have he : ∀ᵐ s ∂volume.restrict (uIoc (0 : ℝ) t),
      L (h.diffusionGradient (t - s) (J s)) = h.diffusionHeat (t - s) (L (J' s)) := by
    filter_upwards [ae_mem_duhamelInterval ht] with s hs
    exact h.diffusionGradient_apply_direction (J s) (J' s) (hd s hs) (sub_pos.mpr hs.2) v
  exact (ae_restrict_iff' measurableSet_uIoc).mp he

/-! The Duhamel operator gains one spatial order in BUC at every finite order. -/
theorem IsSmoothParabolic.duhamel_hasBUCRegularity (h : IsSmoothParabolic f D)
    (k : ℕ) {J : ℝ → BUC (ℝ^2) H} (hJ : Continuous J)
    (hreg : SpatialRegularity .buc k univ (fun t x ↦ J t x)) :
    SpatialRegularity .buc (k + 1) (Ioi 0) (fun t x ↦ h.duhamel J t x) := by
  induction k generalizing J with
  | zero =>
      have hzero : SpatialRegularity .buc 0 (Ioi 0) (fun t x ↦ h.duhamel J t x) :=
        SpatialRegularity.zero_of_continuousOn (h.diffusionSemigroup.continuous_duhamel hJ).continuousOn
      refine ⟨hzero, fun t ht ↦ (h.duhamel_contDiff_one hJ ht.le).differentiable one_ne_zero, ?_⟩
      exact ⟨h.duhamelGradient J,
        fun _ ht ↦ (h.continuousAt_duhamelGradient hJ ht).continuousWithinAt,
        fun t ht x ↦ (h.hasFDerivAt_duhamel hJ ht.le x).fderiv.symm⟩
  | succ k ih =>
      have hzero : SpatialRegularity .buc 0 (Ioi 0) (fun t x ↦ h.duhamel J t x) :=
        SpatialRegularity.zero_of_continuousOn (h.diffusionSemigroup.continuous_duhamel hJ).continuousOn
      obtain ⟨J', hJ'On, heJ'⟩ := hreg.derivative.zero
      have hJ' : Continuous J' := continuousOn_univ.mp hJ'On
      have hd (t : ℝ) (x : ℝ^2) : HasFDerivAt (J t) (J' t x) x := by
        rw [heJ' t (mem_univ t) x]
        exact (hreg.differentiable (mem_univ t) x).hasFDerivAt
      apply SpatialRegularity.of_fderiv_apply_basis (EuclideanSpace.basisFun (Fin 2) ℝ) hzero
        (fun t ht ↦ (h.duhamel_contDiff_one hJ ht.le).differentiable one_ne_zero)
      intro i
      let v := EuclideanSpace.basisFun (Fin 2) ℝ i
      let A := BUC.postcomp (α := ℝ^2) (ContinuousLinearMap.apply ℝ H v)
      let Jv (t : ℝ) := A (J' t)
      have hJv : Continuous Jv := A.continuous.comp hJ'
      have hJvreg : SpatialRegularity .buc k univ (fun t x ↦ Jv t x) := by
        apply (hreg.derivative.postcomp (ContinuousLinearMap.apply ℝ H v)).congr
        intro t _ x
        change J' t x v = _
        rw [heJ' t (mem_univ t) x]
        rfl
      apply (ih hJv hJvreg).congr
      intro t ht x
      rw [(h.hasFDerivAt_duhamel hJ ht.le x).fderiv]
      exact congrArg (fun w : BUC (ℝ^2) H ↦ w x)
        (h.duhamelGradient_apply_direction hJ J' ht.le (fun r _ ↦ hd r) v)

variable {hp : IsSmoothParabolic f D}

/-! One positive-time restart gains a spatial derivative. Both the linear
and the nonlinear equations use this with their respective forcing terms. -/

section
variable {u₀ : BUC (ℝ^2) H} {u J : ℝ → BUC (ℝ^2) H}
variable (hu : Continuous u) (hJ : Continuous J)
variable (he : ∀ t ≥ 0, u t = hp.diffusionSemigroup.op t u₀ +
  ∫ s in (0 : ℝ)..t, hp.diffusionSemigroup.op (t - s) (J s))

include hJ he in
theorem IsSmoothParabolic.spatial_step {k : ℕ}
    (hreg : SpatialRegularity .buc k (Ioi 0) (fun t x ↦ J t x)) :
    SpatialRegularity .buc (k + 1) (Ioi 0) (fun t x ↦ u t x) := by
  apply SpatialRegularity.of_locally
  intro t ht
  let a := t / 2
  have ha : 0 < a := half_pos ht
  let q (r : ℝ) := a + max r 0
  have hq : Continuous q := continuous_const.add (continuous_id.max continuous_const)
  have hqpos (r : ℝ) : 0 < q r := add_pos_of_pos_of_nonneg ha (le_max_right r 0)
  have hd := hp.duhamel_hasBUCRegularity k (hJ.comp hq)
    (hreg.precomp_param hq.continuousOn (fun r _ ↦ hqpos r))
  have hδ : ContinuousOn (fun r : ℝ ↦ r - a) (Ioi a) := (continuous_id.sub continuous_const).continuousOn
  have hδpos : MapsTo (fun r : ℝ ↦ r - a) (Ioi a) (Ioi 0) := fun r hr ↦ sub_pos.mpr hr
  have hl := hp.diffusionHeat_hasBUCRegularity (k + 1) hδ hδpos
    (fun _ ↦ u a) continuous_const.continuousOn
  refine ⟨Ioi a, Ioi_mem_nhds (half_lt_self ht), ?_⟩
  apply ((hl.add (hd.precomp_param hδ hδpos)).mono (inter_subset_right (s := Ioi 0))).congr
  intro r hr x
  have hr' := (sub_pos.mpr (show a < r from hr.2)).le
  have hh := hp.diffusionSemigroup.restart_forcing hJ he ha.le hr'
  rw [add_sub_cancel] at hh
  rw [hh, ← BUC.add_apply]
  apply congrArg (fun w : BUC (ℝ^2) H ↦ w x)
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hr'] at hs
  simp only [Function.comp_apply, q, max_eq_left hs.1]
  rfl

include hu hJ he in
theorem IsSmoothParabolic.classical_derivative
    (hreg : SpatialRegularity .buc 2 (Ioi 0) (fun t x ↦ u t x))
    {t : ℝ} (ht : 0 < t) (x : ℝ^2) :
    HasDerivAt (fun s ↦ u s x) (D (Δ (u t : ℝ^2 → H) x) + J t x) t := by
  obtain ⟨G, H₀, _, hH, hd, hd', heH⟩ := hreg.exists_derivative_hessian
  let L : BUC (ℝ^2) (ℝ^2 →L[ℝ] ℝ^2 →L[ℝ] H) →L[ℝ] BUC (ℝ^2) H :=
    BUC.postcomp (D.toContinuousLinearMap.comp BUC.hessianTrace)
  let F (t : ℝ) := L (H₀ t) + J t
  have hF : ContinuousOn F (Ioi 0) := (L.continuous.comp_continuousOn hH).add hJ.continuousOn
  have hright (s : ℝ) (hs : 0 < s) : HasDerivWithinAt u (F s) (Ici s) s :=
    BoundedSemigroup.hasDerivWithinAt_forcing hJ he hs.le
      (hp.hasDerivWithinAt_diffusionHeat_zero (u s) (G s) (H₀ s) (hd s hs) (hd' s hs))
  have hh := (BUC.evaluation x).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_of_continuous_rightDerivative hu hF hright ht)
  have hFx : F t x = D (Δ (u t : ℝ^2 → H) x) + J t x := by
    change D (BUC.hessianTrace (H₀ t x)) + J t x = _
    rw [heH t ht x, BUC.hessianTrace_fderiv]
  simpa only [Function.comp_def, BUC.evaluation_apply, hFx] using! hh
end

/-! Spatial smoothing for time-dependent linear equations with spatially smooth BUC coefficients. -/
theorem BoundedSemigroup.IsTimeDependentMild.spatial_hasBUCRegularity
    {A : ℝ → BUC (ℝ^2) (H →L[ℝ] H)} {u₀ : BUC (ℝ^2) H} {u : ℝ → BUC (ℝ^2) H}
    (hu : hp.diffusionSemigroup.IsTimeDependentMild
      (fun t ↦ BUC.actionL (A t)) u₀ u) (hA : Continuous A)
    (hreg : ∀ k : ℕ, SpatialRegularity .buc k (Ioi 0) (fun t x ↦ A t x))
    (k : ℕ) : SpatialRegularity .buc k (Ioi 0) (fun t x ↦ u t x) := by
  induction k with
  | zero => exact SpatialRegularity.zero_of_continuousOn hu.1.continuousOn
  | succ k ih =>
      exact hp.spatial_step ((BUC.actionL.continuous.comp hA).clm_apply hu.1) hu.2.2
        ((hreg k).clm_apply ih)

theorem BoundedSemigroup.IsTimeDependentMild.hasDerivAt_reactionDiffusion_apply
    {A : ℝ → BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H} {u₀ : BUC (ℝ^2) H} {u : ℝ → BUC (ℝ^2) H}
    (hu : hp.diffusionSemigroup.IsTimeDependentMild A u₀ u) (hA : Continuous A)
    (hreg : SpatialRegularity .buc 2 (Ioi 0) (fun t x ↦ u t x))
    {t : ℝ} (ht : 0 < t) (x : ℝ^2) :
    HasDerivAt (fun s ↦ u s x) (D (Δ (u t : ℝ^2 → H) x) + A t (u t) x) t :=
  hp.classical_derivative hu.1 (hA.clm_apply hu.1) hu.2.2 hreg ht x

/-- The evolution equation gives a joint derivative whenever the reaction
term preserves the mixed regularity already proved for the solution. -/
theorem spaceTime_smooth_of_evolution {u J : ℝ → ℝ^2 → H}
    (hu : ∀ k, SpatialRegularity .buc k (Ioi 0) u)
    (htime : ∀ t > 0, ∀ x, HasDerivAt (fun s ↦ u s x) (D (Δ (u t) x) + J t x) t)
    (hJ : ∀ m k, SpatialRegularity (.joint m) k (Ioi 0) u → SpatialRegularity (.joint m) k (Ioi 0) J) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ^2 ↦ u p.1 p.2) (Ioi 0 ×ˢ univ) := by
  suffices ∀ m k, SpatialRegularity (.joint m) k (Ioi 0) u from
    contDiffOn_infty.mpr fun m ↦ (this m 0).joint
  intro m
  induction m with
  | zero => exact fun k ↦ SpatialRegularity.of_buc (hu k)
  | succ m ih =>
      refine SpatialRegularity.bootstrap ih ?_ htime
      intro k
      have hlin := (ih (k + 2)).derivative.derivative.postcomp
        (D.toContinuousLinearMap.comp BUC.hessianTrace)
      apply (hlin.add (hJ m k (ih k))).congr
      intro t _ x
      simp only [ContinuousLinearMap.comp_apply, BUC.hessianTrace_fderiv]
      rfl
end SpiralWave
