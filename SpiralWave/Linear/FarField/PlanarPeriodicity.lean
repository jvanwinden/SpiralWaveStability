/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Stationary.FarField.FrameComparison
public import SpiralWave.General.Dynamics.ReturnRigidity
public import SpiralWave.General.PDE.WeightedNonlinearReturn

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff Laplacian Topology

section
section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {K Ω : ℝ} {w : ℝ → H}

namespace IsStableOutgoingWaveTrain
/-! The periodic wave's reaction derivative as a bounded multiplication operator on the plane. -/

section
variable (h : IsStableOutgoingWaveTrain f D K Ω w)

def planarReactionOperator (hf : ContDiff ℝ ∞ f) : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H :=
  BUC.actionL (h.planarReactionCoefficient hf)

def planarLaboratoryReactionOperator (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H :=
  BUC.actionL (h.planarLaboratoryReactionCoefficient hf t)

theorem continuous_planarLaboratoryReactionOperator (hf : ContDiff ℝ ∞ f) :
    Continuous (h.planarLaboratoryReactionOperator hf) :=
  BUC.actionL.continuous.comp (h.continuous_planarLaboratoryReactionCoefficient hf)

@[simp] theorem planarLaboratoryReactionOperator_apply (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (u : BUC (ℝ^2) H) (x : ℝ^2) :
    h.planarLaboratoryReactionOperator hf t u x = fderiv ℝ f (w (K * x 0 - Ω * t)) (u x) := by
  change fderiv ℝ f (w (wavePhaseCoordinate K (x + (-t) • waveTransportVelocity K Ω))) (u x) = _
  rw [wavePhaseCoordinate_translate h.wavenumber]

theorem planarLaboratoryReactionOperator_translate (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (u : BUC (ℝ^2) H) :
    h.planarLaboratoryReactionOperator hf t (BUC.translate ((-t) • waveTransportVelocity K Ω) u) =
      BUC.translate ((-t) • waveTransportVelocity K Ω) (h.planarReactionOperator hf u) := rfl
end

variable [FiniteDimensional ℝ H]

/-! Construction of the planar wave's full linear mild evolution in moving and laboratory coordinates. -/
variable (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)

def planarMovingEvolution (t : ℝ) : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H :=
  (hp.transportDiffusionSemigroup (waveTransportVelocity K Ω)).linearPerturbation
    (h.planarReactionOperator hp.smooth) t

theorem planarMovingEvolution_mild (u₀ : BUC (ℝ^2) H) :
    (hp.transportDiffusionSemigroup (waveTransportVelocity K Ω)).IsGlobalMild
      (h.planarReactionOperator hp.smooth) u₀ (fun t ↦ h.planarMovingEvolution hp t u₀) :=
  (hp.transportDiffusionSemigroup (waveTransportVelocity K Ω)).linearPerturbation_mild _ u₀

theorem continuous_planarMovingEvolution (u₀ : BUC (ℝ^2) H) :
    Continuous (fun t ↦ h.planarMovingEvolution hp t u₀) := (h.planarMovingEvolution_mild hp u₀).1

@[simp] theorem planarMovingEvolution_zero (u₀ : BUC (ℝ^2) H) :
    h.planarMovingEvolution hp 0 u₀ = u₀ :=
  (hp.transportDiffusionSemigroup (waveTransportVelocity K Ω)).linearPerturbation_zero _ u₀

theorem planarMovingEvolution_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u₀ : BUC (ℝ^2) H) :
    h.planarMovingEvolution hp (s + t) u₀ =
      h.planarMovingEvolution hp s (h.planarMovingEvolution hp t u₀) :=
  (hp.transportDiffusionSemigroup (waveTransportVelocity K Ω)).linearPerturbation_add _ hs ht u₀

def planarLaboratoryEvolution (t r : ℝ) : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H :=
  (BUC.translate ((-t) • waveTransportVelocity K Ω)).comp
    ((h.planarMovingEvolution hp (t - r)).comp (BUC.translate (r • waveTransportVelocity K Ω)))

theorem planarLaboratoryEvolution_apply (t r : ℝ) (u₀ : BUC (ℝ^2) H) :
    h.planarLaboratoryEvolution hp t r u₀ =
      BUC.translate ((-t) • waveTransportVelocity K Ω)
        (h.planarMovingEvolution hp (t - r)
    (BUC.translate (r • waveTransportVelocity K Ω) u₀)) := rfl

@[simp] theorem planarLaboratoryEvolution_initial (r : ℝ) (u₀ : BUC (ℝ^2) H) :
    h.planarLaboratoryEvolution hp r r u₀ = u₀ := by
  rw [h.planarLaboratoryEvolution_apply, sub_self, h.planarMovingEvolution_zero,
    BUC.translate_add, ← add_smul, neg_add_cancel, zero_smul, BUC.translate_zero]

theorem continuous_planarLaboratoryEvolution (r : ℝ) (u₀ : BUC (ℝ^2) H) :
    Continuous (fun t ↦ h.planarLaboratoryEvolution hp t r u₀) := by
  exact BUC.continuous_translate_comp (continuous_id.neg.smul continuous_const)
    ((h.continuous_planarMovingEvolution hp _).comp (continuous_id.sub continuous_const))

end IsStableOutgoingWaveTrain

variable [FiniteDimensional ℝ H]

/-! The constructed laboratory evolution satisfies the heat Duhamel equation with the travelling coefficient. -/
theorem IsSmoothParabolic.translate_transportDiffusion (hp : IsSmoothParabolic f D)
    (c : ℝ^2) (t r s : ℝ) (u : BUC (ℝ^2) H) :
    BUC.translate ((-(r + t)) • c) (hp.transportDiffusion c (t - s) u) =
      hp.diffusionHeat (t - s) (BUC.translate (-(r + s) • c) u) := by
  change BUC.translate ((-(r + t)) • c)
    (BUC.translate ((t - s) • c) (hp.diffusionHeat (t - s) u)) = _
  rw [BUC.translate_add, ← add_smul, show -(r + t) + (t - s) = -(r + s) by ring,
    hp.translate_diffusionHeat]

namespace IsStableOutgoingWaveTrain
variable (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)

theorem planarLaboratoryEvolution_duhamel {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (u₀ : BUC (ℝ^2) H) :
    h.planarLaboratoryEvolution hp (r + t) r u₀ = hp.diffusionHeat t u₀ +
      ∫ s in (0 : ℝ)..t, hp.diffusionHeat (t - s)
        (h.planarLaboratoryReactionOperator hp.smooth (r + s)
          (h.planarLaboratoryEvolution hp (r + s) r u₀)) := by
  let c := waveTransportVelocity K Ω
  let v := BUC.translate (r • c) u₀
  let Q := fun s ↦ h.planarMovingEvolution hp s v
  have hQ : Continuous Q := h.continuous_planarMovingEvolution hp v
  have hi : IntervalIntegrable (fun s ↦ hp.transportDiffusion c (t - s)
      (h.planarReactionOperator hp.smooth (Q s))) volume 0 t :=
    ((hp.transportDiffusionSemigroup c).jointContinuous.comp
      ((continuous_const.sub continuous_id).prodMk
        ((h.planarReactionOperator hp.smooth).continuous.comp hQ))).intervalIntegrable _ _
  have hm := (h.planarMovingEvolution_mild hp v).2.2 t ht
  change Q t = hp.transportDiffusion c t v + ∫ s in (0 : ℝ)..t,
    hp.transportDiffusion c (t - s) (h.planarReactionOperator hp.smooth (Q s)) at hm
  rw [h.planarLaboratoryEvolution_apply, add_sub_cancel_left]
  change BUC.translate (-(r + t) • c) (Q t) = _
  rw [hm, map_add, ← (BUC.translate (-(r + t) • c)).intervalIntegral_comp_comm hi]
  have hbase := hp.translate_transportDiffusion c t r 0 v
  simp only [sub_zero, add_zero, v, BUC.translate_add, ← add_smul, neg_add_cancel, zero_smul,
    BUC.translate_zero] at hbase
  rw [hbase]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [hp.translate_transportDiffusion, h.planarLaboratoryEvolution_apply, add_sub_cancel_left,
    h.planarLaboratoryReactionOperator_translate]
end IsStableOutgoingWaveTrain
end

namespace IsStableOutgoingWaveTrain
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {K Ω : ℝ} {w : ℝ → H}
variable (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)

/-! The planar evolution as a time-dependent heat mild solution, constant before its initial time. -/
theorem planarLaboratoryEvolution_mild (r : ℝ) (u : BUC (ℝ^2) H) :
    hp.diffusionSemigroup.IsTimeDependentMild
      (fun τ ↦ h.planarLaboratoryReactionOperator hp.smooth (r + τ)) u
      (fun τ ↦ h.planarLaboratoryEvolution hp (r + max τ 0) r u) := by
  refine ⟨(h.continuous_planarLaboratoryEvolution hp r u).comp
    (continuous_const.add (continuous_id.max continuous_const)), ?_, ?_⟩
  · intro τ hτ
    simp only [max_eq_right hτ, add_zero, planarLaboratoryEvolution_initial]
  · intro τ hτ
    dsimp only
    rw [max_eq_left hτ]
    rw [h.planarLaboratoryEvolution_duhamel hp hτ]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hτ] at hs
    dsimp only
    rw [max_eq_left hs.1]
    rfl

/-! Weighted estimates in the standard laboratory coordinates of a planar wave. -/
omit [FiniteDimensional ℝ H] in
theorem norm_planarLaboratoryReactionOperator_le (t : ℝ) :
    ‖h.planarLaboratoryReactionOperator hp.smooth t‖ ≤ ‖h.planarReactionCoefficient hp.smooth‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simpa only [planarLaboratoryReactionCoefficient, BUC.norm_translate] using!
    BUC.norm_action_le (h.planarLaboratoryReactionCoefficient hp.smooth t) x

theorem norm_weighted_planarLaboratoryEvolution_le (a : BUC (ℝ^2) ℝ) {η : ℝ}
    (ha : ∀ x y, ‖a x‖ ≤ Real.exp (η * ‖y - x‖) * ‖a y‖)
    (r : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : BUC (ℝ^2) H) :
    ‖BUC.scalarAction a (h.planarLaboratoryEvolution hp (t + r) r u)‖ ≤
      (hp.heatBound : ℝ) * ‖BUC.scalarAction a u‖ *
        Real.exp ((2 * η ^ 2 * ↑hp.heatSpread +
          ↑hp.heatBound * ‖h.planarReactionCoefficient hp.smooth‖) * t) := by
  have hm := h.planarLaboratoryEvolution_mild hp r u
  have hh := hp.norm_weighted_linear_evolution_le a ha
    (BUC.actionL.continuous.comp ((h.continuous_planarLaboratoryReactionCoefficient hp.smooth).comp
      (continuous_const.add continuous_id)))
    (norm_nonneg _) (fun s _ ↦ h.norm_planarLaboratoryReactionOperator_le hp (r + s)) hm ht
  simpa only [max_eq_left ht, add_comm r t] using hh

/-- Observe at time zero so the final wave phase does not depend on elapsed time. -/
def planarReturn (t : ℝ) := h.planarLaboratoryEvolution hp 0 (-t)

theorem planarReturn_eq (t : ℝ) :
    h.planarReturn hp t = h.planarLaboratoryEvolution hp (t + -t) (-t) := by
  rw [add_neg_cancel]
  rfl

theorem planarReturn_localization : HasExponentialLocalization (h.planarReturn hp) := by
  intro t ht
  let ν := 2 * (2 : ℝ) ^ 2 * ↑hp.heatSpread +
    ↑hp.heatBound * ‖h.planarReactionCoefficient hp.smooth‖
  refine ⟨↑hp.heatBound * Real.exp (ν * t), by positivity, fun u ↦ ?_⟩
  rw [planarReturn_eq]
  dsimp only
  rw [mul_right_comm (hp.heatBound : ℝ)]
  exact h.norm_weighted_planarLaboratoryEvolution_le hp _
    (BUC.radialWeight_ratio (by norm_num : (0 : ℝ) ≤ 2) 0) (-t) (zero_le_one.trans ht) u

/-! The planar evolution commutes with shifts by a wavelength. -/
omit [FiniteDimensional ℝ H] in
theorem planarLaboratoryReactionCoefficient_apply (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : ℝ^2) :
    h.planarLaboratoryReactionCoefficient hf t x = fderiv ℝ f (h.planarProfile t x) := by
  change fderiv ℝ f (w (wavePhaseCoordinate K (x + (-t) • waveTransportVelocity K Ω))) = _
  rw [wavePhaseCoordinate_translate h.wavenumber, planarProfile_apply]

/-- Uniqueness of the mild solution preserves every translation that fixes the wave. -/
theorem planarLaboratoryEvolution_translate {d : ℝ^2} (hd : Function.Periodic w (K * d 0))
    {r t : ℝ} (ht : r ≤ t) (u : BUC (ℝ^2) H) :
    h.planarLaboratoryEvolution hp t r (BUC.translate d u) =
      BUC.translate d (h.planarLaboratoryEvolution hp t r u) := by
  let e := LinearIsometryEquiv.refl ℝ (ℝ^2)
  let A := fun s ↦ h.planarLaboratoryReactionCoefficient hp.smooth (r + s)
  have hA : Continuous A := (h.continuous_planarLaboratoryReactionCoefficient hp.smooth).comp
    (continuous_const.add continuous_id)
  have hcomm (s : ℝ) : BUC.affinePullback e d (A s) = A s := by
    apply BUC.ext
    intro x
    change A s (x + d) = A s x
    simp only [A, planarLaboratoryReactionCoefficient_apply, planarProfile_apply,
      PiLp.add_apply, mul_add, add_sub_right_comm (K * x 0), hd _]
  have hm := hp.affinePullback_mild A hA e d (h.planarLaboratoryEvolution_mild hp r u)
  simp only [hcomm] at hm
  have he := (h.planarLaboratoryEvolution_mild hp r (BUC.affinePullback e d u)).unique
    hm (BUC.actionL.continuous.comp hA)
    (fun s ↦ h.norm_planarLaboratoryReactionOperator_le hp (r + s))
  simpa only [max_eq_left (sub_nonneg.mpr ht), add_sub_cancel] using! congrFun he (t - r)

theorem planarReturn_translate_period {t : ℝ} (ht : 0 ≤ t) (u : BUC (ℝ^2) H) :
    h.planarReturn hp t (BUC.translate !₂[2 * Real.pi / |K|, 0] u) =
      BUC.translate !₂[2 * Real.pi / |K|, 0] (h.planarReturn hp t u) :=
  h.planarLaboratoryEvolution_translate hp (d := !₂[2 * Real.pi / |K|, 0])
    h.periodic_waveLength (neg_nonpos.mpr ht) u
end IsStableOutgoingWaveTrain

variable {K Ω : ℝ}

theorem waveTransportVelocity_phase_shift (hK : K ≠ 0) (r : ℝ) :
    K * (r • waveTransportVelocity K Ω) 0 = Ω * r := by
  simp only [PiLp.smul_apply, smul_eq_mul, waveTransportVelocity_zero]
  field_simp
end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {K Ω : ℝ} {w : ℝ → H}

namespace IsStableOutgoingWaveTrain
variable (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)

/-! The planar solution is bounded by the norm of one periodic cell.
Parabolic smoothing therefore gives the spatial regularity of its coefficient. -/
theorem planarLaboratoryEvolution_regularity (r : ℝ) (u : BUC (ℝ^2) H) (k : ℕ) :
    SpatialRegularity .buc k (Ioi 0) (fun t x ↦ h.planarLaboratoryEvolution hp (r + max t 0) r u x) := by
  let v := h.waveProfile
  have hc := (h.continuous_planarLaboratoryReactionCoefficient hp.smooth).comp
    (continuous_const.add continuous_id : Continuous (fun t : ℝ ↦ r + t))
  apply (h.planarLaboratoryEvolution_mild hp r u).spatial_hasBUCRegularity hc _ k
  intro j
  have hv := (h.planarProfile_isRDESolution r).bounded_spatial_regularity
    (u := fun t ↦ h.planarProfile (r + t)) hp (B := ‖v‖)
    (fun t _ x ↦ v.norm_apply_le (K * x 0 - Ω * (r + t))) j
  exact (hv.comp (fderiv ℝ f) (hp.smooth.fderiv_right (by simp))).congr fun t _ x ↦
    h.planarLaboratoryReactionCoefficient_apply _ _ _

theorem contDiff_two_planarLaboratoryEvolution {r t : ℝ} (hrt : r < t)
    (u : BUC (ℝ^2) H) : ContDiff ℝ 2 (h.planarLaboratoryEvolution hp t r u) := by
  have ht := sub_pos.mpr hrt
  simpa only [max_eq_left ht.le, add_sub_cancel, Nat.cast_ofNat] using!
    (h.planarLaboratoryEvolution_regularity hp r u 2).contDiff (t := t - r) ht

theorem hasDerivAt_planarLaboratoryEvolution_pde {r t : ℝ} (hrt : r < t)
    (u₀ : BUC (ℝ^2) H) (x : ℝ^2) :
    HasDerivAt (fun s ↦ h.planarLaboratoryEvolution hp s r u₀ x)
      (D (Δ (h.planarLaboratoryEvolution hp t r u₀ : ℝ^2 → H) x) +
        fderiv ℝ f (w (K * x 0 - Ω * t)) (h.planarLaboratoryEvolution hp t r u₀ x)) t := by
  have ht := sub_pos.mpr hrt
  have hd := (h.planarLaboratoryEvolution_mild hp r u₀).hasDerivAt_reactionDiffusion_apply
    ((h.continuous_planarLaboratoryReactionOperator hp.smooth).comp (continuous_const.add continuous_id))
    (h.planarLaboratoryEvolution_regularity hp r u₀ 2) ht x
  have hh := hd.scomp t ((hasDerivAt_id' t).sub_const r)
  simp only [Function.comp_def, one_smul, max_eq_left ht.le, add_sub_cancel,
    planarLaboratoryReactionOperator_apply] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hrt] with s hs
  rw [max_eq_left (sub_pos.mpr hs).le, add_sub_cancel]

/-! The full planar evolution on complex-valued BUC data, with classical PDE and finite-time bounds. -/
def complexPlanarLaboratoryEvolution
    (t r : ℝ) : BUC (ℝ^2) (ComplexState H) →L[ℂ] BUC (ℝ^2) (ComplexState H) :=
  BUC.complexifyOperatorC (h.planarLaboratoryEvolution hp t r)

theorem complexPlanarLaboratoryEvolution_apply (t r : ℝ) (u₀ : BUC (ℝ^2) (ComplexState H)) :
    h.complexPlanarLaboratoryEvolution hp t r u₀ =
      BUC.complexOfParts
        (h.planarLaboratoryEvolution hp t r (BUC.postcomp vectorRe u₀))
        (h.planarLaboratoryEvolution hp t r (BUC.postcomp vectorIm u₀)) := rfl

@[simp] theorem complexPlanarLaboratoryEvolution_initial (r : ℝ) (u₀ : BUC (ℝ^2) (ComplexState H)) :
    h.complexPlanarLaboratoryEvolution hp r r u₀ = u₀ := by
  rw [h.complexPlanarLaboratoryEvolution_apply, h.planarLaboratoryEvolution_initial,
    h.planarLaboratoryEvolution_initial, BUC.complexOfParts_parts]

theorem continuous_complexPlanarLaboratoryEvolution (r : ℝ) (u₀ : BUC (ℝ^2) (ComplexState H)) :
    Continuous (fun t ↦ h.complexPlanarLaboratoryEvolution hp t r u₀) := by
  have hh := BUC.continuous_complexOfParts.comp
    ((h.continuous_planarLaboratoryEvolution hp r (BUC.postcomp vectorRe u₀)).prodMk
      (h.continuous_planarLaboratoryEvolution hp r (BUC.postcomp vectorIm u₀)))
  simpa only [Function.comp_def] using! hh

theorem contDiffOn_planarLaboratoryEvolution (u₀ : BUC (ℝ^2) H) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ^2 ↦ h.planarLaboratoryEvolution hp p.1 0 u₀ p.2)
      (Ioi 0 ×ˢ univ) := by
  let u (t : ℝ) (x : ℝ^2) := h.planarLaboratoryEvolution hp t 0 u₀ x
  have hu : SpatialRegularity (.joint 0) 2 (Ioi 0) u := by
    refine (h.planarLaboratoryEvolution_regularity hp 0 u₀ 2).of_buc.congr ?_
    intro t ht x
    rw [max_eq_left (le_of_lt ht), zero_add]
  let F (t : ℝ) (x : ℝ^2) := D (Δ (u t) x) + fderiv ℝ f (w (K * x 0 - Ω * t)) (u t x)
  have hF : ContinuousOn (uncurry F) (Ioi 0 ×ˢ univ) := by
    have hc : Continuous (fun p : ℝ × ℝ^2 ↦ fderiv ℝ f (w (K * p.2 0 - Ω * p.1))) :=
      (hp.smooth.continuous_fderiv (by simp)).comp (h.smooth.continuous.comp
        (f := fun p : ℝ × ℝ^2 ↦ K * p.2 0 - Ω * p.1) (by fun_prop))
    simp only [F, ← BUC.hessianTrace_fderiv]
    exact (D.toContinuousLinearMap.continuous.comp_continuousOn
      (BUC.hessianTrace.continuous.comp_continuousOn
        hu.derivative.derivative.joint.continuousOn)).add
      (hc.continuousOn.clm_apply hu.joint.continuousOn)
  exact contDiffOn_uncurry_succ (m := 0) (u := u) (F := F)
    (by simpa only [Nat.cast_zero, contDiffOn_zero] using! hF)
    hu.derivative.joint (fun _ ht ↦ hu.differentiable ht)
    (fun _ ht ↦ h.hasDerivAt_planarLaboratoryEvolution_pde hp ht u₀)

theorem contDiffOn_complexPlanarLaboratoryEvolution (u₀ : BUC (ℝ^2) (ComplexState H)) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ^2 ↦ h.complexPlanarLaboratoryEvolution hp p.1 0 u₀ p.2)
      (Ioi 0 ×ˢ univ) :=
  (realToComplex.contDiff.comp_contDiffOn
    (h.contDiffOn_planarLaboratoryEvolution hp (BUC.postcomp vectorRe u₀))).add
  (imaginaryToComplexCLM.contDiff.comp_contDiffOn
    (h.contDiffOn_planarLaboratoryEvolution hp (BUC.postcomp vectorIm u₀)))

theorem contDiff_two_complexPlanarLaboratoryEvolution {r t : ℝ} (hrt : r < t)
    (u₀ : BUC (ℝ^2) (ComplexState H)) : ContDiff ℝ 2 (h.complexPlanarLaboratoryEvolution hp t r u₀) :=
  BUC.contDiff_complexOfParts (h.contDiff_two_planarLaboratoryEvolution hp hrt _)
    (h.contDiff_two_planarLaboratoryEvolution hp hrt _)

theorem hasDerivAt_complexPlanarLaboratoryEvolution_pde {r t : ℝ} (hrt : r < t)
    (u₀ : BUC (ℝ^2) (ComplexState H)) (x : ℝ^2) :
    HasDerivAt (fun s ↦ h.complexPlanarLaboratoryEvolution hp s r u₀ x)
      (complexify D.toContinuousLinearMap (Δ (h.complexPlanarLaboratoryEvolution hp t r u₀ : ℝ^2 → ComplexState H) x) +
        complexify (fderiv ℝ f (w (K * x 0 - Ω * t)))
          (h.complexPlanarLaboratoryEvolution hp t r u₀ x)) t := by
  exact BUC.hasDerivAt_complexOfParts
    (u := fun s ↦ h.planarLaboratoryEvolution hp s r (BUC.postcomp vectorRe u₀))
    (v := fun s ↦ h.planarLaboratoryEvolution hp s r (BUC.postcomp vectorIm u₀))
    D.toContinuousLinearMap _ (h.contDiff_two_planarLaboratoryEvolution hp hrt _)
    (h.contDiff_two_planarLaboratoryEvolution hp hrt _)
    (h.hasDerivAt_planarLaboratoryEvolution_pde hp hrt _ x)
    (h.hasDerivAt_planarLaboratoryEvolution_pde hp hrt _ x)
end IsStableOutgoingWaveTrain
end SpiralWave
