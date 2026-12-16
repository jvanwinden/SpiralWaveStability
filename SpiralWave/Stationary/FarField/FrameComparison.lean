/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Stationary.Core.ProfileRegularity

@[expose] public noncomputable section

namespace SpiralWave
open Complex Filter Function InnerProductSpace Set
open scoped ContDiff Laplacian Topology

section
/-! The differentiated stationary wave equation. -/
theorem IsStableOutgoingWaveTrain.phase_equation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → H}
    {D : H →ₗ[ℝ] H} {K Ω : ℝ} {w : ℝ → H}
    (h : IsStableOutgoingWaveTrain f D K Ω w) (hf : ContDiff ℝ ∞ f)
    (θ : ℝ) : K ^ 2 • D (iteratedDeriv 2 (deriv w) θ) + Ω • deriv (deriv w) θ + fderiv ℝ f (w θ)
    (deriv w θ) = 0 := by
  have hw := (h.smooth.differentiable (by simp) θ).hasDerivAt
  have hw' := ((contDiff_infty_iff_deriv.mp h.smooth).2.differentiable (by simp) θ).hasDerivAt
  have hw'' := (h.smooth.differentiable_iteratedDeriv 2 (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)) θ).hasDerivAt
  have hD := (D.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ hw'').const_smul (K ^ 2)
  have hF := (hf.differentiable (by simp) (w θ)).hasFDerivAt.comp_hasDerivAt θ hw
  have hz : deriv (fun s ↦ K ^ 2 • D (iteratedDeriv 2 w s) + Ω • deriv w s +
      f (w s)) θ = 0 := by simp only [h.ode, deriv_const]
  have hzero := ((hD.add (hw'.const_smul Ω)).add hF).deriv.symm.trans hz
  simpa only [← iteratedDeriv_succ, iteratedDeriv_succ'] using! hzero

/-! Vanishing of the phase mode forces the stationary wave profile to be constant. -/

namespace IsStableOutgoingWaveTrain
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {K Ω : ℝ} {w : ℝ → H}

theorem exists_constant_profile_of_zero_phase (h : IsStableOutgoingWaveTrain f D K Ω w)
    (hz : (fun θ ↦ realToComplex (deriv w θ)) = 0) : ∃ a : H, w = fun _ ↦ a := by
  have hd (θ : ℝ) : deriv w θ = 0 := by
    apply realToComplex_injective
    have he := congrFun hz θ
    simpa [realToComplex] using! he
  refine ⟨w 0, funext fun θ ↦ ?_⟩
  exact is_const_of_deriv_eq_zero (h.smooth.differentiable (by simp)) hd θ 0
end IsStableOutgoingWaveTrain

/-! The periodic wave reaction coefficient as a bounded uniformly continuous profile. -/
def wavePhaseCoordinate (K : ℝ) : ℝ^2 →L[ℝ] ℝ := K • EuclideanSpace.proj 0

@[simp] theorem wavePhaseCoordinate_apply (K : ℝ) (x : ℝ^2) :
    wavePhaseCoordinate K x = K * x 0 := rfl

def waveTransportVelocity (K Ω : ℝ) : ℝ^2 := (Ω / K) • EuclideanSpace.basisFun (Fin 2) ℝ 0

@[simp] theorem waveTransportVelocity_zero (K Ω : ℝ) : waveTransportVelocity K Ω 0 = Ω / K := by
  simp [waveTransportVelocity, EuclideanSpace.basisFun_apply]

theorem wavePhaseCoordinate_translate {K : ℝ} (hK : K ≠ 0) (Ω t : ℝ) (x : ℝ^2) :
    wavePhaseCoordinate K (x + (-t) • waveTransportVelocity K Ω) = K * x 0 - Ω * t := by
  simp only [wavePhaseCoordinate_apply, PiLp.add_apply, PiLp.smul_apply,
    waveTransportVelocity_zero, smul_eq_mul]
  field_simp
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {K Ω : ℝ} {w : ℝ → H}

namespace IsStableOutgoingWaveTrain
variable (h : IsStableOutgoingWaveTrain f D K Ω w)

def realReactionCoefficient (hf : ContDiff ℝ ∞ f) : PeriodicMap ℝ (2 * Real.pi) (H →L[ℝ] H) :=
  PeriodicMap.ofContinuous (by positivity : 2 * Real.pi ≠ 0) (fun θ ↦ fderiv ℝ f (w θ))
    ((hf.continuous_fderiv (by simp)).comp h.smooth.continuous)
    (fun θ ↦ by dsimp only; rw [h.periodic θ])

def planarReactionCoefficient (hf : ContDiff ℝ ∞ f) : BUC (ℝ^2) (H →L[ℝ] H) :=
  (h.realReactionCoefficient hf).pullback Real.two_pi_pos (wavePhaseCoordinate K).uniformContinuous

def planarLaboratoryReactionCoefficient (hf : ContDiff ℝ ∞ f) (t : ℝ) : BUC (ℝ^2) (H →L[ℝ] H) :=
  BUC.translate ((-t) • waveTransportVelocity K Ω) (h.planarReactionCoefficient hf)

theorem continuous_planarLaboratoryReactionCoefficient (hf : ContDiff ℝ ∞ f) :
    Continuous (h.planarLaboratoryReactionCoefficient hf) :=
  (BUC.continuous_translate (h.planarReactionCoefficient hf)).comp
    (continuous_id.neg.smul continuous_const)

variable (hp : IsSmoothParabolic f D)

/-! BUC profiles of the planar wave and its phase mode in laboratory coordinates. -/
def waveProfile : PeriodicMap ℝ (2 * Real.pi) H :=
  PeriodicMap.ofContinuous Real.two_pi_pos.ne' w h.smooth.continuous h.periodic

def planarProfile (t : ℝ) : BUC (ℝ^2) H :=
  h.waveProfile.pullback Real.two_pi_pos ((wavePhaseCoordinate K).uniformContinuous.sub
    (uniformContinuous_const (b := Ω * t)))

@[simp] theorem planarProfile_apply (t : ℝ) (x : ℝ^2) :
    h.planarProfile t x = w (K * x 0 - Ω * t) := rfl

def planarPhaseBUC : BUC (ℝ^2) H :=
  let v := PeriodicMap.ofContinuous (𝕜 := ℝ) (by positivity : 2 * Real.pi ≠ 0)
    (deriv w) (h.smooth.continuous_deriv (by simp)) (periodic_deriv h.periodic)
  v.pullback Real.two_pi_pos (wavePhaseCoordinate K).uniformContinuous

@[simp] theorem planarPhaseBUC_apply (x : ℝ^2) : h.planarPhaseBUC x = deriv w (K * x 0) := rfl

include h in
theorem periodic_waveLength : Function.Periodic w (K * (2 * Real.pi / |K|)) := by
  simpa only [rotationPeriod, ite_eq_right h.wavenumber] using periodic_rotationPeriod h.periodic K

theorem planarPhaseBUC_periodic (x : ℝ^2) :
    h.planarPhaseBUC (x + !₂[2 * Real.pi / |K|, 0]) = h.planarPhaseBUC x := by
  simp only [planarPhaseBUC_apply, PiLp.add_apply, mul_add]
  exact periodic_deriv h.periodic_waveLength _

theorem exists_deriv_ne_zero_of_phase [FiniteDimensional ℝ H]
    (hne : (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) :
    ∃ θ, deriv w θ ≠ 0 := by
  by_contra! hz
  exact hne (funext fun θ ↦ by simp [hz θ])

theorem exists_planarPhaseBUC_coordinate [FiniteDimensional ℝ H]
    (hne : (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) :
    ∃ x : ℝ^2, ∃ q : H →L[ℝ] ℝ, q (h.planarPhaseBUC x) = 1 := by
  obtain ⟨θ, hθ⟩ := exists_deriv_ne_zero_of_phase hne
  obtain ⟨q, hq⟩ := SeparatingDual.exists_eq_one (R := ℝ) hθ
  refine ⟨!₂[θ / K, 0], q, ?_⟩
  change q (deriv w (K * (θ / K))) = 1
  rwa [mul_div_cancel₀ _ h.wavenumber]

/-! The derivative of the planar profile with respect to a phase shift. -/

def shiftedPlanarProfile (d : ℝ) : BUC (ℝ^2) H :=
  BUC.affinePullback (LinearIsometryEquiv.refl ℝ _) !₂[d / K, 0] (h.planarProfile 0)

@[simp] theorem shiftedPlanarProfile_apply (d : ℝ) (x : ℝ^2) :
    h.shiftedPlanarProfile d x = w (K * x 0 + d) := by
  change w (K * (x 0 + d / K) - Ω * 0) = _
  rw [mul_add, mul_div_cancel₀ _ h.wavenumber, mul_zero, sub_zero]

theorem exists_shiftedPlanarProfile_bound :
    ∃ C ≥ 0, ∀ d : ℝ, ‖h.shiftedPlanarProfile d - h.planarProfile 0 -
      d • h.planarPhaseBUC‖ ≤ C * d ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_periodic_taylor_bound Real.two_pi_pos.ne' h.smooth h.periodic
  refine ⟨C, hC, fun d ↦ (BUC.norm_le (by positivity)).mpr fun x ↦ ?_⟩
  simp only [BUC.sub_apply, BUC.smul_apply, shiftedPlanarProfile_apply,
    planarProfile_apply, planarPhaseBUC_apply, mul_zero, sub_zero]
  exact hb _ _

/-! Classical planar solutions and their recurrence after a rotation. -/
private theorem planarProfile_laplacian (t : ℝ) (x : ℝ^2) :
    Δ (fun y ↦ h.planarProfile t y) x = K ^ 2 • iteratedDeriv 2 w (K * x 0 - Ω * t) := by
  have he : travelingProfile w K Ω 0 t = fun y ↦ h.planarProfile t y := by
    funext y
    rw [travelingProfile, add_zero, planarProfile_apply]
  simpa only [he, add_zero, iteratedDeriv_succ, iteratedDeriv_zero] using!
    travelingProfile.laplacian h.smooth K Ω 0 t x

theorem planarProfile_isRDESolution (r : ℝ) :
    IsRDESolution f D (fun s x ↦ h.planarProfile (r + s) x) := by
  let v := h.waveProfile
  let q := fun y : ℝ × ℝ^2 ↦ wavePhaseCoordinate K y.2 - Ω * (r + y.1)
  have hq : UniformContinuous q :=
    ((wavePhaseCoordinate K).uniformContinuous.comp uniformContinuous_snd).sub
      ((uniformContinuous_const.add uniformContinuous_fst).const_smul Ω)
  have hqs : ContDiff ℝ ∞ q :=
    ((wavePhaseCoordinate K).contDiff.comp contDiff_snd).sub
      (contDiff_const.mul (contDiff_const.add contDiff_fst))
  refine ⟨fun _ _ ↦ ((v.uniformContinuous Real.two_pi_pos).comp hq).uniformContinuousOn,
    fun _ _ ↦ isBounded_iff_forall_norm_le.mpr
      ⟨‖v‖, forall_mem_image.mpr fun _ _ ↦ v.norm_apply_le _⟩, (h.smooth.comp hqs).contDiffOn, ?_⟩
  intro t _ x
  have hw := (h.smooth.differentiable (by simp) (K * x 0 - Ω * (r + t))).hasDerivAt
  have hd : deriv (fun s ↦ h.planarProfile (r + s) x) t = -Ω • deriv w (K * x 0 - Ω * (r + t)) := by
    simpa only [planarProfile_apply, Function.comp_def, id_eq, mul_one] using
      (hw.scomp t ((((hasDerivAt_id t).const_add r).const_mul Ω).const_sub (K * x 0))).deriv
  rw [hd, h.planarProfile_laplacian, map_smul, planarProfile_apply, neg_smul]
  linear_combination (norm := module) -h.ode (K * x 0 - Ω * (r + t))

variable {ω₀ : ℝ} {m : ℤ} (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)

include hw in
theorem rotationPeriod_phase (j : ℕ) :
    Function.Periodic w (m * ω₀ * (j * rotationPeriod ω₀)) := by
  simpa only [nsmul_eq_mul, zsmul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
    ((periodic_rotationPeriod hw.periodic ω₀).zsmul m).nsmul j

include hw in
theorem planarPhase_time_periodic (φ : ℝ) :
    Function.Periodic (fun t ↦ w (φ - m * ω₀ * t)) (rotationPeriod ω₀) := by
  have hp : Function.Periodic w (m * ω₀ * rotationPeriod ω₀) := by
    simpa using hw.rotationPeriod_phase 1
  intro t
  dsimp only
  rw [mul_add, ← sub_sub, sub_eq_add_neg, hp.neg]

theorem planarProfile_time_periodic : Function.Periodic hw.planarProfile (rotationPeriod ω₀) :=
  fun t ↦ BUC.ext fun x ↦ hw.planarPhase_time_periodic (K * x 0) t

theorem planarProfile_neg_period (j : ℕ) :
    hw.planarProfile (-(j * rotationPeriod ω₀)) = hw.planarProfile 0 := by
  simpa only [nsmul_eq_mul, zero_add] using (hw.planarProfile_time_periodic.nsmul j).neg 0
end IsStableOutgoingWaveTrain
end

/-! Best phase fits to the restriction of the spiral to a radial window. -/

section
open Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

def radialFitError (U : ℝ^2 → H) (w : ℝ → H) (K r θ : ℝ) : ℝ :=
  phaseFitError w (fun s ↦ U (polarPoint (r + s) θ)) (fun s ↦ K * s)
    {s : ℝ | |s| ≤ 2 * (2 * Real.pi / |K|)}

omit [InnerProductSpace ℝ H] in
theorem radialFitError_le {r θ B : ℝ} (hB : 0 ≤ B) (α : ℝ)
    (hb : ∀ s, |s| ≤ 2 * (2 * Real.pi / |K|) →
      ‖U (polarPoint (r + s) θ) - w (K * s + α)‖ ≤ B) :
    radialFitError U w K r θ ≤ B := phaseFitError_le hB α hb

namespace IsSmoothSpiral
variable (h : IsSmoothSpiral f D ω₀ m U K w) (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)
include h hw

theorem exists_profile_discrepancy_bound : ∃ B ≥ 0, ∀ x t, ‖U x - w t‖ ≤ B := by
  refine ⟨‖h.profileBUC hw.smooth‖ + ‖hw.waveProfile‖, by positivity, fun x t ↦ ?_⟩
  exact (norm_sub_le _ _).trans
    (add_le_add ((h.profileBUC hw.smooth).norm_apply_le x) (hw.waveProfile.norm_apply_le t))

theorem exists_radialFit (r θ : ℝ) :
    0 ≤ radialFitError U w K r θ ∧ ∃ a : ℝ, |a| ≤ 2 * Real.pi / |K| ∧
      ∀ s, |s| ≤ 2 * (2 * Real.pi / |K|) →
        ‖U (polarPoint (r + s) θ) - w (K * (s - a))‖ ≤ radialFitError U w K r θ := by
  obtain ⟨B, hB, hb⟩ := h.exists_profile_discrepancy_bound hw
  obtain ⟨hd, β, hβ, hfit⟩ := exists_best_phase
    (g := fun s ↦ U (polarPoint (r + s) θ)) (φ := fun s ↦ K * s)
    (S := {s : ℝ | |s| ≤ 2 * (2 * Real.pi / |K|)})
    Real.two_pi_pos hw.smooth.continuous h.periodic hB (fun _ _ ↦ hb _ _)
  refine ⟨hd, -β / K, ?_, fun s hs ↦ ?_⟩
  · rw [abs_div, abs_neg]
    exact div_le_div_of_nonneg_right hβ (abs_nonneg _)
  · rw [mul_sub, mul_div_cancel₀ _ hw.wavenumber, sub_neg_eq_add]
    exact hfit s hs

theorem bounded_radialFitError : ∃ B : ℝ, ∀ r θ, radialFitError U w K r θ ≤ B := by
  obtain ⟨B, hB, hb⟩ := h.exists_profile_discrepancy_bound hw
  exact ⟨B, fun _ _ ↦ radialFitError_le hB 0 (fun _ _ ↦ hb _ _)⟩

theorem tendsto_radialFitError {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l atTop) (θ : ι → ℝ) :
    Tendsto (fun i ↦ radialFitError U w K (r i) (θ i)) l (𝓝 0) := by
  obtain ⟨_, _, _, Φ, hlocal⟩ := h.uniform_local_planar_approximation hw.smooth
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R, _, hR⟩ := hlocal (2 * (2 * Real.pi / |K|)) (by positivity)
    (ε / 2) (half_pos hε)
  filter_upwards [hr.eventually (eventually_ge_atTop R)] with i hi
  rw [dist_zero_right, Real.norm_of_nonneg (h.exists_radialFit hw _ _).1]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply radialFitError_le (half_pos hε).le (Φ (r i) + m * θ i)
  intro s hs
  have hn : ‖s • polarPoint 1 (θ i)‖ ≤ 2 * (2 * Real.pi / |K|) := by
    rwa [norm_smul, norm_polarPoint, abs_one, mul_one, Real.norm_eq_abs]
  have hh := hR _ hi (θ i) 0 _ hn
  rw [rotate_zero, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_polarPoint, abs_one, one_pow, mul_one, add_zero, smul_polarPoint,
    mul_one, ← polarPoint_add_radius, add_comm _ (K * s), Prod.norm_def, max_lt_iff] at hh
  exact hh.1.le

theorem norm_radial_period_increment (r θ : ℝ) :
    ‖U (polarPoint (r + 2 * Real.pi / |K|) θ) - U (polarPoint r θ)‖ ≤
      2 * radialFitError U w K r θ := by
  have hL : 0 < 2 * Real.pi / |K| := div_pos Real.two_pi_pos (abs_pos.mpr hw.wavenumber)
  obtain ⟨_, a, _, hb⟩ := h.exists_radialFit hw r θ
  have hz := hb 0 (by rw [abs_zero]; positivity)
  have hp := hb (2 * Real.pi / |K|) (by rw [abs_of_pos hL]; linarith)
  rw [add_zero, zero_sub] at hz
  rw [sub_eq_add_neg _ a, add_comm _ (-a), mul_add, hw.periodic_waveLength] at hp
  rw [two_mul (radialFitError _ _ _ _ _)]
  rw [norm_sub_rev] at hz
  exact (norm_sub_le_norm_sub_add_norm_sub _ (w (K * -a)) _).trans (add_le_add hp hz)
end IsSmoothSpiral
end

namespace IsSmoothSpiral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}
variable (h : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)
variable (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)
open Topology

/-! Local Cartesian coordinates at a polar point and comparison to a planar wave. -/
def radialFrame (r θ : ℝ) : BUC (ℝ^2) H :=
  BUC.affinePullback (rotationIsometry θ) (polarPoint r θ) (h.profileBUC hw.smooth)

@[simp] theorem radialFrame_apply (r θ : ℝ) (x : ℝ^2) :
    h.radialFrame hw r θ x = U (rotate θ x + polarPoint r θ) := rfl

theorem radialFrame_axis (r θ s : ℝ) :
    h.radialFrame hw r θ !₂[s, 0] = U (polarPoint (r + s) θ) := by
  rw [radialFrame_apply, rotate_axis_eq_polarPoint, add_comm, ← polarPoint_add_radius]

def normalizedFrame (r θ d : ℝ) : BUC (ℝ^2) H :=
  d⁻¹ • (h.radialFrame hw r θ - hw.planarProfile 0)

theorem smul_normalizedFrame (r θ : ℝ) {d : ℝ} (hd : 0 < d) :
    d • h.normalizedFrame hw r θ d = h.radialFrame hw r θ - hw.planarProfile 0 :=
  smul_inv_smul₀ hd.ne' _

include h hw in
/-- The periodic wave cancels in radial increments, independently of the fitted phase. -/
theorem radial_discrepancy_increment (r θ β s : ℝ) :
    let g := fun t ↦ U (polarPoint (r + t) θ) - w (K * t + β)
    ‖g (s + 2 * Real.pi / |K|) - g s‖ ≤ 2 * radialFitError U w K (r + s) θ := by
  dsimp only
  rw [mul_add, add_right_comm (K * s), hw.periodic_waveLength, sub_sub_sub_cancel_right,
    ← add_assoc]
  exact h.norm_radial_period_increment hw _ _

variable [FiniteDimensional ℝ H]

theorem radialFrame_transverse {r : ℝ} (hr : 0 < r) (θ : ℝ) (x : ℝ^2) :
    r * ‖h.radialFrame hw r θ x - U (polarPoint (r + x 0) θ)‖ ≤
      ‖x‖ * (‖h.angularBUC hw.smooth‖ + ‖h.gradientBUC hw.smooth hp‖ * ‖x‖) := by
  simpa only [abs_of_pos hr, radialFrame_apply] using polar_transverse_variation (h.smooth.differentiable (by simp))
    (norm_nonneg (h.angularBUC hw.smooth)) (norm_nonneg (h.gradientBUC hw.smooth hp))
    (h.angularBUC hw.smooth).norm_apply_le (h.norm_fderiv_le hw.smooth hp) r θ x

/-! Propagation of the inverse-radius radial estimate across the plane.
The weight is centered at the observation point in the local frame. -/
include hp

theorem weighted_radialFrame_rate_of_fit {C : ℝ} (hC : 0 ≤ C)
    (hfit : ∀ r ≥ 0, ∀ θ, r * radialFitError U w K r θ ≤ C) :
    ∃ B ≥ 0, ∀ r > 0, ∀ θ, ∃ β : ℝ, |β| ≤ 2 * Real.pi ∧
      ‖BUC.scalarAction (BUC.radialWeight zero_le_one 0)
        (h.radialFrame hw r θ - hw.shiftedPlanarProfile β)‖ ≤ B / r := by
  obtain ⟨N, hN, hbound⟩ := h.exists_profile_discrepancy_bound hw
  let L := 2 * Real.pi / |K|
  let A := ‖h.angularBUC hw.smooth‖
  let G := ‖h.gradientBUC hw.smooth hp‖
  have hL : 0 < L := div_pos Real.two_pi_pos (abs_pos.mpr hw.wavenumber)
  have hA : 0 ≤ A := norm_nonneg _
  have hG : 0 ≤ G := norm_nonneg _
  refine ⟨4 * C + (4 * C / L + 2 * N + A) + 2 * G, by positivity, fun r hr θ ↦ ?_⟩
  obtain ⟨_, a, ha, hbest⟩ := h.exists_radialFit hw r θ
  let β := -(K * a)
  have hβ : |β| ≤ 2 * Real.pi := by
    rw [abs_neg, abs_mul, mul_comm]
    exact (le_div_iff₀ (abs_pos.mpr hw.wavenumber)).mp ha
  let g := fun s ↦ r • (U (polarPoint (r + s) θ) - w (K * s + β))
  let u := fun x ↦ r • (h.radialFrame hw r θ x - hw.shiftedPlanarProfile β x)
  have hgb (s : ℝ) : ‖g s‖ ≤ 2 * N * (r / 2) := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (hbound _ _) hr.le).trans_eq (by ring)
  have hb (s : ℝ) (hs : |s| ≤ L) : ‖g s‖ ≤ 4 * C := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, ← sub_eq_add_neg, ← mul_sub]
    have he := hbest s (hs.trans (show L ≤ 2 * L by linarith))
    exact ((mul_le_mul_of_nonneg_left he hr.le).trans (hfit r hr.le θ)).trans (by linarith)
  have hd (s : ℝ) (hs : |s| ≤ r / 2) : ‖g (s + L) - g s‖ ≤ 4 * C := by
    have hrs : r / 2 ≤ r + s := by linarith [(abs_le.mp hs).1]
    have he : r / 2 * radialFitError U w K (r + s) θ ≤ C :=
      (mul_le_mul_of_nonneg_right hrs (h.exists_radialFit hw _ _).1).trans
        (hfit _ ((half_pos hr).le.trans hrs) _)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    apply (mul_le_mul_of_nonneg_left (h.radial_discrepancy_increment hw r θ β s) hr.le).trans
    linarith
  have hv (x : ℝ^2) : ‖u x - g (x 0)‖ ≤ ‖x‖ * (A + G * ‖x‖) := by
    unfold u g
    rw [hw.shiftedPlanarProfile_apply, ← smul_sub, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_of_nonneg hr.le]
    exact h.radialFrame_transverse hp hw hr θ x
  refine ⟨β, hβ, (BUC.norm_le (by positivity)).mpr fun x ↦ ?_⟩
  rw [BUC.scalarAction_apply, norm_smul, BUC.radialWeight_apply, dist_zero_right, one_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _),
    ← mul_div_assoc, le_div_iff₀ hr, mul_comm]
  have he := planar_growth_of_axis_bounds hL (by positivity) hA hG (by positivity) hgb hb hd hv x
  rwa [show ‖u x‖ = _ from norm_smul r _, Real.norm_of_nonneg hr.le] at he
end IsSmoothSpiral

/-! Selection and alignment of windows where a putative inverse-radius
estimate fails. -/

section
open Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

structure RadialFitSequence (U : ℝ^2 → H) (w : ℝ → H) (K : ℝ) where
  r : ℕ → ℝ
  θ : ℕ → ℝ
  a : ℕ → ℝ
  d : ℕ → ℝ
  error_eq : ∀ i, d i = radialFitError U w K (r i) (θ i)
  radius_tendsto : Tendsto r atTop atTop
  error_tendsto : Tendsto d atTop (𝓝 0)
  product_tendsto : Tendsto (fun i ↦ r i * d i) atTop atTop
  error_pos : ∀ i, 0 < d i
  shift_bound : ∀ i, |a i| ≤ 2 * Real.pi / |K|
  fit : ∀ i s, |s| ≤ 2 * (2 * Real.pi / |K|) →
    ‖U (polarPoint (r i + s) (θ i)) - w (K * (s - a i))‖ ≤ d i
  control : ∀ i, ∀ s ≥ r i / 2, ∀ φ, radialFitError U w K s φ ≤ 4 * d i

theorem IsSmoothSpiral.exists_radialFitSequence
    (h : IsSmoothSpiral f D ω₀ m U K w) (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)
    (hbad : ¬∃ C ≥ 0, ∀ r ≥ 0, ∀ θ, r * radialFitError U w K r θ ≤ C) :
    Nonempty (RadialFitSequence U w K) := by
  obtain ⟨B, hb⟩ := h.bounded_radialFitError hw
  obtain ⟨r, θ, hr, hprod, _, hd, hctrl⟩ := exists_radial_selection
    (fun s φ ↦ (h.exists_radialFit hw s φ).1) hb hbad
  choose a ha hfit using fun i ↦ (h.exists_radialFit hw (r i) (θ i)).2
  exact ⟨⟨r, θ, a, _, fun _ ↦ rfl, hr, h.tendsto_radialFitError hw hr θ,
    hprod, hd, ha, hfit, hctrl⟩⟩

namespace RadialFitSequence
variable (p : RadialFitSequence U w K)

/-- Center the coordinates where the fitted phase is zero. -/
def center (i : ℕ) := p.r i + p.a i

omit [InnerProductSpace ℝ H] in
theorem eventually_center_bound : ∀ᶠ i in atTop, 0 < p.center i ∧ 3 * p.r i / 4 ≤ p.center i := by
  filter_upwards [p.radius_tendsto.eventually
    (eventually_gt_atTop (4 * (2 * Real.pi / |K|)))] with i hi
  have hh := (abs_le.mp (p.shift_bound i)).1
  have hL : 0 ≤ 2 * Real.pi / |K| := by positivity
  unfold center
  constructor <;> linarith

omit [InnerProductSpace ℝ H] in
theorem center_product_tendsto : Tendsto (fun i ↦ p.center i * p.d i) atTop atTop := by
  apply tendsto_atTop_mono' _ _
    (show Tendsto (fun i ↦ (3 / 4 : ℝ) * (p.r i * p.d i)) atTop atTop from
      p.product_tendsto.const_mul_atTop (by norm_num))
  filter_upwards [p.eventually_center_bound] with i hi
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [hi.2]) (p.error_pos _).le

omit [InnerProductSpace ℝ H] in
theorem axis_fit (i : ℕ) (s : ℝ) (hs : |s| ≤ 2 * Real.pi / |K|) :
    ‖U (polarPoint (p.center i + s) (p.θ i)) - w (K * s)‖ ≤ p.d i := by
  have ha := p.shift_bound i
  have hh := p.fit i (p.a i + s) ((abs_add_le _ _).trans
    ((add_le_add ha hs).trans_eq (two_mul _).symm))
  rwa [add_sub_cancel_left, ← add_assoc] at hh
end RadialFitSequence
end

namespace IsSmoothSpiral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}
variable (h : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)
variable (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)
open Topology

/-! Compact-window bounds after normalization by the error of the best phase fit. -/
include hp in
theorem normalizedFrame_bounds (p : RadialFitSequence U w K) :
    let u := fun i ↦ h.normalizedFrame hw (p.center i) (p.θ i) (p.d i)
    BUC.HasExponentialBound atTop u ∧
    (∀ S : ℝ, ∀ᶠ i in atTop, ∀ x : ℝ^2, ‖x‖ ≤ S → |x 0| ≤ 2 * Real.pi / |K| →
      ‖u i x‖ ≤ 8 + 2) ∧
    BUC.LocallyBoundedBy atTop (fun i ↦ BUC.translate !₂[2 * Real.pi / |K|, 0] (u i) - u i)
      (8 + 2) := by
  let g := fun (i : ℕ) (s : ℝ) ↦ (p.d i)⁻¹ • (U (polarPoint (p.center i + s) (p.θ i)) - w (K * s))
  have hL : 0 < 2 * Real.pi / |K| := div_pos Real.two_pi_pos (abs_pos.mpr hw.wavenumber)
  obtain ⟨B, hB, hbound⟩ := h.exists_profile_discrepancy_bound hw
  have hR : Tendsto (fun i ↦ p.r i / 4) atTop atTop :=
    p.radius_tendsto.atTop_div_const (by norm_num)
  apply planar_bounds_of_axis_bounds (g := g) hL (by norm_num)
    (norm_nonneg (h.angularBUC hw.smooth)) (norm_nonneg (h.gradientBUC hw.smooth hp))
    (show 0 ≤ 4 * B by positivity) hR p.center_product_tendsto.inv_tendsto_atTop
  · filter_upwards [p.product_tendsto.eventually (eventually_ge_atTop 1)] with i hi
    intro s
    unfold g
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (p.error_pos i).le]
    have hi' : (p.d i)⁻¹ ≤ p.r i := (inv_le_iff_one_le_mul₀ (p.error_pos i)).mpr hi
    exact (mul_le_mul hi' (hbound _ _) (norm_nonneg _) ((inv_nonneg.mpr (p.error_pos i).le).trans hi')).trans_eq
      (by ring)
  · refine Eventually.of_forall fun i s hs ↦ ?_
    unfold g
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (p.error_pos i).le, inv_mul_le_iff₀ (p.error_pos i)]
    exact (p.axis_fit i _ hs).trans (by linarith [p.error_pos i])
  · filter_upwards [p.eventually_center_bound] with i hi
    intro s hs
    have hh := h.radial_discrepancy_increment hw (p.center i) (p.θ i) 0 s
    simp only [add_zero] at hh
    unfold g
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg (p.error_pos i).le,
      inv_mul_le_iff₀ (p.error_pos i)]
    apply hh.trans
    have hs' : p.r i / 2 ≤ p.center i + s := by linarith [hi.2, (abs_le.mp hs).1]
    linarith [p.control i _ hs' (p.θ i)]
  · filter_upwards [p.eventually_center_bound] with i hi
    intro x
    have hd := p.error_pos i
    unfold g
    rw [normalizedFrame, BUC.smul_apply, BUC.sub_apply, hw.planarProfile_apply, mul_zero,
      sub_zero, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv, Real.norm_of_nonneg hd.le]
    apply (le_inv_mul_iff₀ (mul_pos hi.1 hd)).mpr
    rw [mul_assoc, mul_inv_cancel_left₀ hd.ne']
    exact h.radialFrame_transverse hp hw hi.1 _ x

omit [FiniteDimensional ℝ H]

/-! A sequence of best uniform fits cannot have a pure phase as its
normalized error. The phase may vary along the sequence. -/
theorem radialFitError_le_of_shift {r θ a b B : ℝ} (hB : 0 ≤ B) (ha : |a| ≤ 2 * Real.pi / |K|)
    (hb : ∀ x : ℝ^2, ‖x‖ ≤ 3 * (2 * Real.pi / |K|) →
      ‖h.radialFrame hw (r + a) θ x - hw.shiftedPlanarProfile b x‖ ≤ B) :
    radialFitError U w K r θ ≤ B := by
  apply radialFitError_le hB (b - K * a)
  intro s hs
  have hx : ‖(!₂[s - a, 0] : ℝ^2)‖ ≤ 3 * (2 * Real.pi / |K|) := by
    rw [← norm_rotate θ, rotate_axis_eq_polarPoint, norm_polarPoint]
    exact (abs_sub _ _).trans (by linarith)
  have he := hb _ hx
  rw [h.radialFrame_axis, hw.shiftedPlanarProfile_apply] at he
  change ‖U (polarPoint (r + a + (s - a)) θ) - w (K * (s - a) + b)‖ ≤ B at he
  rwa [show r + a + (s - a) = r + s by ring, show K * (s - a) + b = K * s + (b - K * a) by ring] at he

theorem norm_radialFrame_sub_shift_le {r θ d b : ℝ} (hd : 0 < d) {x : ℝ^2}
    (hu : ‖(h.normalizedFrame hw r θ d - b • hw.planarPhaseBUC) x‖ ≤ 1 / 4)
    (ht : ‖hw.shiftedPlanarProfile (d * b) - hw.planarProfile 0 -
      (d * b) • hw.planarPhaseBUC‖ ≤ d / 4) :
    ‖h.radialFrame hw r θ x - hw.shiftedPlanarProfile (d * b) x‖ ≤ d / 2 := by
  have he : h.radialFrame hw r θ - hw.shiftedPlanarProfile (d * b) =
      d • (h.normalizedFrame hw r θ d - b • hw.planarPhaseBUC) -
        (hw.shiftedPlanarProfile (d * b) - hw.planarProfile 0 - (d * b) • hw.planarPhaseBUC) := by
    rw [smul_sub, h.smul_normalizedFrame hw r θ hd, smul_smul]
    abel
  rw [← BUC.sub_apply, he, BUC.sub_apply, BUC.smul_apply]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_of_nonneg hd.le]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu hd.le)
    ((BUC.norm_apply_le _ x).trans ht)).trans_eq (by ring)

theorem normalizedFrame_not_phase (p : RadialFitSequence U w K) (b : ℕ → ℝ)
    (hb : ∃ B ≥ 0, ∀ᶠ i in atTop, |b i| ≤ B) :
    ¬ BUC.LocallyVanishes atTop (fun i ↦
      h.normalizedFrame hw (p.center i) (p.θ i) (p.d i) - b i • hw.planarPhaseBUC) := by
  intro hv
  obtain ⟨B, hB, hbound⟩ := hb
  obtain ⟨C, hC, hshift⟩ := hw.exists_shiftedPlanarProfile_bound
  have hsmall : Tendsto (fun i ↦ p.d i * (C * B ^ 2)) atTop (𝓝 0) := by
    simpa using p.error_tendsto.mul_const (C * B ^ 2)
  obtain ⟨i, ⟨hi, hi'⟩, hlocal⟩ := ((hbound.and
    (hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).and
    (hv _ (by norm_num : (0 : ℝ) < 1 / 4) (3 * (2 * Real.pi / |K|)))).exists
  have hd := p.error_pos i
  have ht : ‖hw.shiftedPlanarProfile (p.d i * b i) - hw.planarProfile 0 -
      (p.d i * b i) • hw.planarPhaseBUC‖ ≤ p.d i / 4 := by
    apply (hshift _).trans
    calc
      _ = p.d i * (p.d i * (C * |b i| ^ 2)) := by rw [sq_abs]; ring
      _ ≤ p.d i * (p.d i * (C * B ^ 2)) := by gcongr
      _ ≤ p.d i * (1 / 4) := mul_le_mul_of_nonneg_left hi'.le hd.le
      _ = _ := by ring
  have herr : p.d i ≤ p.d i / 2 := by
    apply (p.error_eq i).trans_le
    exact h.radialFitError_le_of_shift hw (half_pos hd).le (p.shift_bound i)
      (fun x hx ↦ h.norm_radialFrame_sub_shift_le hw hd (hlocal x hx) ht)
  exact (half_lt_self hd).not_ge herr
end IsSmoothSpiral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

/-! Spatial derivative comparisons on a fixed polar window. No derivative
of the chosen fitting phase with respect to the window center occurs. -/
def planarDiscrepancy (U : ℝ^2 → H) (w : ℝ → H) (ω₀ : ℝ) (m : ℤ) (K r θ β t : ℝ) (y : ℝ^2) :=
  U (rotate (-ω₀ * t) (rotate θ y + polarPoint r θ)) -
    w (K * y 0 - (m * ω₀) * t + β)

/-! A choice of local phases and the two quantitative comparison estimates
used in the nonlinear far field. -/
theorem norm_planePhaseShift (K a : ℝ) : ‖planePhaseShift K a‖ = ‖a‖ / |K| := by
  rw [planePhaseShift, norm_smul, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one,
    norm_div, Real.norm_eq_abs K]

theorem planePhaseShift_sub (K a b : ℝ) :
    planePhaseShift K (a - b) = planePhaseShift K a - planePhaseShift K b := by
  unfold planePhaseShift
  rw [sub_div, sub_smul]

structure PlanarComparison (U : ℝ^2 → H) (w : ℝ → H) (ω₀ : ℝ) (m : ℤ) (K : ℝ) where
  phase : ℝ → ℝ → ℝ
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  phase_bound : ∀ r θ, |phase r θ| ≤ 2 * Real.pi
  profile : ∀ r ≥ 1, ∀ θ t x,
    ‖planarDiscrepancy U w ω₀ m K r θ (phase r θ) t x‖ ≤ Real.exp ‖x‖ * (bound / r)
  gradient : ∀ r ≥ 1, ∀ θ x,
    ‖fderiv ℝ (planarDiscrepancy U w ω₀ m K r θ (phase r θ) 0) x‖ ≤
      Real.exp ‖x‖ * (bound / r)

namespace PlanarComparison
variable (q : PlanarComparison U w ω₀ m K) (hs : IsSmoothSpiral f D ω₀ m U K w)
variable (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)

omit [FiniteDimensional ℝ H]

theorem shifted_frame (r θ a : ℝ) (x : ℝ^2) :
    planarDiscrepancy U w ω₀ m K r θ (q.phase r θ) 0 (x + planePhaseShift K a) =
      hs.radialFrame hw r θ (x + planePhaseShift K a) - w (K * x 0 + q.phase r θ + a) := by
  rw [planarDiscrepancy, mul_zero, rotate_zero, mul_zero, sub_zero, hs.radialFrame_apply,
    PiLp.add_apply, planePhaseShift_zero, mul_add, mul_div_cancel₀ _ hw.wavenumber, add_right_comm]

theorem frame (r θ : ℝ) (x : ℝ^2) :
    planarDiscrepancy U w ω₀ m K r θ (q.phase r θ) 0 x =
      hs.radialFrame hw r θ x - w (K * x 0 + q.phase r θ) := by
  rw [planarDiscrepancy, mul_zero, rotate_zero, mul_zero, sub_zero, hs.radialFrame_apply]

theorem shifted_comparison {r : ℝ} (hr : 1 ≤ r) (θ R : ℝ) (x : ℝ^2) (hx : ‖x‖ ≤ R)
    (a b : ℝ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖(hs.radialFrame hw r θ (x + planePhaseShift K a) - w (K * x 0 + q.phase r θ + a)) -
      (hs.radialFrame hw r θ (x + planePhaseShift K b) - w (K * x 0 + q.phase r θ + b))‖ ≤
      (Real.exp (R + 1 / |K|) * (q.bound / r) / |K|) * ‖a - b‖ := by
  let S := R + 1 / |K|
  let F := planarDiscrepancy U w ω₀ m K r θ (q.phase r θ) 0
  have hd : Differentiable ℝ F := by
    have hu := hs.smooth.differentiable (by simp)
    have hw' := hw.smooth.differentiable (by simp)
    unfold F planarDiscrepancy
    simp only [mul_zero, rotate_zero, sub_zero]
    exact (hu.comp ((rotate θ).toContinuousLinearMap.differentiable.add
      (differentiable_const (polarPoint r θ)))).sub
        (hw'.comp (show Differentiable ℝ (fun y : ℝ^2 ↦ K * y 0 + q.phase r θ) by fun_prop))
  have he (y : ℝ^2) (hy : y ∈ Metric.closedBall 0 S) :
      ‖fderiv ℝ F y‖ ≤ Real.exp S * (q.bound / r) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    exact (q.gradient r hr θ y).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy)
        (div_nonneg q.bound_nonneg (zero_le_one.trans hr)))
  have hmem (u : ℝ) (hu : ‖u‖ ≤ 1) :
      x + planePhaseShift K u ∈ Metric.closedBall 0 S := by
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (norm_add_le _ _).trans
    rw [norm_planePhaseShift]
    exact add_le_add hx (div_le_div_of_nonneg_right hu (abs_nonneg _))
  have hh := (convex_closedBall 0 S).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hd y) he (hmem b hb) (hmem a ha)
  rw [add_sub_add_left_eq_sub, ← planePhaseShift_sub,
    norm_planePhaseShift] at hh
  rw [← q.shifted_frame hs hw, ← q.shifted_frame hs hw]
  exact hh.trans_eq (by unfold S; ring)

variable (q : PlanarComparison U w ω₀ m K)

/-! First-order comparison for the difference between two nearby exact
translations in a radial frame. -/

section
variable (hs : IsSmoothSpiral f D ω₀ m U K w) (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)

theorem exists_frame_translation_bound (R : ℝ) :
    ∃ C ≥ 0, ∀ r ≥ 1, ∀ θ a, 0 ≤ a → r⁻¹ ≤ a ^ 2 → ∀ x : ℝ^2, ‖x‖ ≤ R →
    ∀ v u β : ℝ, ‖v‖ ≤ 1 → ‖v + u‖ ≤ 1 →
      let γ := K * x 0 + q.phase r θ + v
      ‖hs.radialFrame hw r θ (x + planePhaseShift K (v + u)) -
       hs.radialFrame hw r θ (x + planePhaseShift K v) - u • deriv w β‖ ≤
        C * (a + ‖u‖ + |γ - β|) * ‖u‖ := by
  obtain ⟨B, hB, hb⟩ := exists_periodic_taylor_bound Real.two_pi_pos.ne' hw.smooth hw.periodic
  obtain ⟨L, hL, hl⟩ := exists_periodic_lipschitz_bound Real.two_pi_pos.ne'
    hw.smooth.deriv' (periodic_deriv hw.periodic)
  let A := Real.exp (R + 1 / |K|) * q.bound / |K|
  have hq := q.bound_nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  let C := A + B + L
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, fun r hr θ a ha hra x hx v u β hv hu ↦ ?_⟩
  let γ := K * x 0 + q.phase r θ + v
  have h₁ := q.shifted_comparison hs hw hr θ R x hx (v + u) v hu hv
  rw [add_sub_cancel_left, ← add_assoc (K * x 0 + q.phase r θ)] at h₁
  have h₁' : Real.exp (R + 1 / |K|) * (q.bound / r) / |K| ≤ C * a := by
    calc
      _ = A * r⁻¹ := by unfold A; ring
      _ ≤ C * a := by
        have hi := inv_le_one_of_one_le₀ hr
        exact mul_le_mul (by unfold C; linarith) (by nlinarith) (by positivity) hC
  have h₂ : ‖w (γ + u) - w γ - u • deriv w γ‖ ≤ C * ‖u‖ * ‖u‖ := by
    apply (hb _ _).trans
    rw [mul_assoc, ← sq, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (sq_nonneg _)
  have h₃ : ‖u • (deriv w γ - deriv w β)‖ ≤ C * |γ - β| * ‖u‖ := by
    rw [norm_smul, mul_comm ‖u‖]
    exact mul_le_mul_of_nonneg_right ((hl _ _).trans
      (mul_le_mul_of_nonneg_right (by unfold C; linarith) (abs_nonneg _))) (norm_nonneg _)
  have hh := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      (h₁.trans (mul_le_mul_of_nonneg_right h₁' (norm_nonneg _))) h₂)) h₃)
  dsimp only
  refine le_trans ?_ (hh.trans_eq (by unfold γ; ring))
  exact le_of_eq (congrArg norm (by unfold γ; rw [smul_sub]; abel))
end

/-! Local Cartesian frames in which the approximating planar phase
has zero offset at the origin. -/
def offset (r θ : ℝ) := planePhaseShift K (q.phase r θ)

theorem norm_offset_le (r θ : ℝ) : ‖q.offset r θ‖ ≤ 2 * Real.pi / |K| := by
  rw [offset, norm_planePhaseShift, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (q.phase_bound r θ) (abs_nonneg _)

def alignedFrame (r θ : ℝ) : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H :=
  BUC.affinePullback (rotationIsometry θ) (polarPoint r θ - rotate θ (q.offset r θ))

@[simp] theorem norm_alignedFrame (r θ : ℝ) (u : BUC (ℝ^2) H) :
    ‖q.alignedFrame r θ u‖ = ‖u‖ := BUC.norm_affinePullback _ _ _

theorem alignedFrame_apply (r θ : ℝ) (u : BUC (ℝ^2) H) (x : ℝ^2) :
    q.alignedFrame r θ u x = u (rotate θ (x - q.offset r θ) + polarPoint r θ) := by
  rw [alignedFrame, BUC.affinePullback_apply, rotationIsometry_apply, map_sub,
    ← add_sub_assoc, sub_add_eq_add_sub]

theorem alignedFrame_add (r θ : ℝ) (u : BUC (ℝ^2) H) (x : ℝ^2) :
    q.alignedFrame r θ u (x + q.offset r θ) = u (rotate θ x + polarPoint r θ) := by
  rw [q.alignedFrame_apply, add_sub_cancel_right]

variable (hs : IsSmoothSpiral f D ω₀ m U K w) (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)

theorem alignedFrame_discrepancy (r θ : ℝ) (x : ℝ^2) :
    (q.alignedFrame r θ (hs.profileBUC hw.smooth) - hw.planarProfile 0) x =
      planarDiscrepancy U w ω₀ m K r θ (q.phase r θ) 0 (x - q.offset r θ) := by
  rw [q.frame hs hw, BUC.sub_apply, q.alignedFrame_apply, hw.planarProfile_apply, PiLp.sub_apply,
    offset, planePhaseShift_zero, mul_sub, mul_div_cancel₀ _ hw.wavenumber, sub_add_cancel,
    mul_zero, sub_zero, hs.radialFrame_apply]
  rfl

theorem norm_weighted_alignedFrame_sub {r : ℝ} (hr : 1 ≤ r) (θ : ℝ) :
    ‖BUC.scalarAction (BUC.radialWeight zero_le_one 0)
      (q.alignedFrame r θ (hs.profileBUC hw.smooth) - hw.planarProfile 0)‖ ≤
      Real.exp (2 * Real.pi / |K|) * (q.bound / r) := by
  have hc := q.bound_nonneg
  apply (BUC.norm_le (by positivity)).mpr
  intro x
  rw [BUC.scalarAction_apply, norm_smul, BUC.radialWeight_apply, dist_zero_right, one_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le, q.alignedFrame_discrepancy]
  apply (mul_le_mul_of_nonneg_left (q.profile r hr θ 0 _) (Real.exp_pos _).le).trans
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith [norm_sub_le x (q.offset r θ), q.norm_offset_le r θ])
end PlanarComparison

/-! Exact translations of the spiral along the preferred axes of
two different windows. -/
theorem rotate_planePhaseShift (θ K v : ℝ) :
    rotate θ (planePhaseShift K v) = (v / K) • polarPoint 1 θ := by
  rw [planePhaseShift, map_smul]
  congr 1
  ext i
  fin_cases i <;> simp [polarPoint, EuclideanSpace.basisFun_apply]

namespace IsSmoothSpiral
variable (hs : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)
variable (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)

omit [FiniteDimensional ℝ H] in
theorem radialFrame_displaced {r θ ρ α : ℝ} {y : ℝ^2} (h : PolarDisplacement r θ ρ α y) (x : ℝ^2) :
    hs.radialFrame hw r θ (y + rotate (-θ) (rotate α x)) = hs.radialFrame hw ρ α x := by
  rw [radialFrame_apply, h.frame, radialFrame_apply]

include hp in
theorem exists_frame_translation_difference :
    ∃ C ≥ 0, ∀ {r θ ρ α : ℝ} {y : ℝ^2}, PolarDisplacement r θ ρ α y →
    ∀ S ≥ 1, 4 * S ≤ r → ‖y‖ ≤ S → ∀ x : ℝ^2, ‖x‖ + 1 / |K| ≤ S → ∀ v : ℝ, ‖v‖ ≤ 1 →
      ‖hs.radialFrame hw r θ (y + rotate (-θ) (rotate α x) + planePhaseShift K v) -
        hs.radialFrame hw ρ α (x + planePhaseShift K v)‖ ≤ C * (‖v‖ * S ^ 2 / r ^ 2) := by
  obtain ⟨A, hA⟩ := (hs.bounded_profile_and_aderiv hw.smooth).2
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  let G := ‖hs.gradientBUC hw.smooth hp‖
  have hG : ∀ x, ‖fderiv ℝ U x‖ ≤ G := fun x ↦ hs.norm_fderiv_le hw.smooth hp x
  have hG₀ : 0 ≤ G := norm_nonneg _
  refine ⟨Real.pi * (A + G * (2 + Real.pi)) / |K|, by positivity, fun {r θ ρ α y} h S hS hr hy x hx v hv ↦ ?_⟩
  have hw' : ‖rotate α x‖ + ‖v / K‖ ≤ S := by
    rw [norm_rotate, norm_div, Real.norm_eq_abs K]
    exact (add_le_add le_rfl (div_le_div_of_nonneg_right hv (abs_nonneg _))).trans hx
  have hd := radial_translation_displacement (hs.smooth.differentiable (by simp)) hA hG
    hS (by linarith) h.nonneg (h.norm_sub.le.trans hy) hw'
  rw [radialFrame_apply, radialFrame_apply, map_add, map_add (rotate α),
    rotate_planePhaseShift, rotate_planePhaseShift,
    add_right_comm _ _ (polarPoint r θ), h.frame, add_right_comm _ _ (polarPoint ρ α),
    add_comm (rotate α x) (polarPoint ρ α), norm_sub_rev]
  apply hd.trans_eq
  rw [norm_div, Real.norm_eq_abs K]
  ring
end IsSmoothSpiral

/-! Comparing local phases along a ray after removing the leading radial
term. A common sampling radius suffices for two adjacent windows. -/

namespace PlanarComparison
variable (q : PlanarComparison U w ω₀ m K) (hs : IsSmoothSpiral f D ω₀ m U K w)
variable (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)

def radialPhase (r θ : ℝ) := q.phase r θ - K * r

omit [FiniteDimensional ℝ H]

include hw in
theorem exists_sampling_radius (r y : ℝ) :
    ∃ z, |z - r| ≤ 2 * Real.pi / |K| ∧ ∀ b : ℝ, w (y + b) = w (K * z + b) := by
  have hp : Periodic (fun a b ↦ w (a + b)) (2 * Real.pi) := by
    intro a
    funext b
    dsimp only
    rw [add_right_comm, hw.periodic]
  obtain ⟨d, hd, he⟩ := hp.exists_mem_Ico Real.two_pi_pos y (K * r)
  refine ⟨d / K, ?_, ?_⟩
  · rw [div_sub' hw.wavenumber, abs_div]
    exact div_le_div_of_nonneg_right (by
      rw [abs_of_nonneg (sub_nonneg.mpr hd.1)]
      linarith [hd.2]) (abs_nonneg _)
  · intro b
    rw [mul_div_cancel₀ _ hw.wavenumber]
    exact congrFun he b

theorem norm_sample_sub_le {r : ℝ} (hr : 1 ≤ r) (θ z y : ℝ) (he : ∀ b, w (y + b) = w (K * z + b)) :
    ‖w (y + q.radialPhase r θ) - U (polarPoint z θ)‖ ≤ Real.exp |z - r| * (q.bound / r) := by
  have hh := q.profile r hr θ 0 !₂[z - r, 0]
  have hn : ‖!₂[z - r, 0]‖ = |z - r| := by
    rw [← norm_rotate θ, rotate_axis_eq_polarPoint, norm_polarPoint]
  rw [hn, planarDiscrepancy, mul_zero, rotate_zero, rotate_axis_eq_polarPoint,
    ← polarPoint_add_radius, sub_add_cancel, mul_zero, sub_zero] at hh
  change ‖U _ - w (K * (z - r) + q.phase r θ)‖ ≤ _ at hh
  rw [show K * (z - r) + q.phase r θ = K * z + q.radialPhase r θ by
    unfold radialPhase; ring] at hh
  rw [he, norm_sub_rev]
  exact hh

def sampleBound := Real.exp (2 * Real.pi / |K| + 1) * q.bound

theorem sampleBound_nonneg : 0 ≤ q.sampleBound := mul_nonneg (Real.exp_pos _).le q.bound_nonneg

theorem norm_sample_sub_le_of_le {R r : ℝ} (hR : 1 ≤ R) (hr : R ≤ r)
    (θ z y : ℝ) (he : ∀ b, w (y + b) = w (K * z + b)) (hz : |z - r| ≤ 2 * Real.pi / |K| + 1) :
    ‖w (y + q.radialPhase r θ) - U (polarPoint z θ)‖ ≤ q.sampleBound / R := by
  apply (q.norm_sample_sub_le (hR.trans hr) θ z y he).trans
  rw [sampleBound, mul_div_assoc]
  have hq := q.bound_nonneg
  have hr₀ := hR.trans hr
  exact mul_le_mul (Real.exp_le_exp.mpr hz) (div_le_div_of_nonneg_left hq
    (zero_lt_one.trans_le hR) hr) (by positivity) (Real.exp_pos _).le

include hw in
theorem radialPhase_difference {R r ρ : ℝ} (hR : 1 ≤ R) (hr : R ≤ r) (hρ : R ≤ ρ) (θ y : ℝ) :
    ‖w (y + q.radialPhase r θ) - w (y + q.radialPhase ρ θ)‖ ≤
      (q.sampleBound / R + q.sampleBound / R) * (1 + |r - ρ|) := by
  have hc := q.sampleBound_nonneg
  apply norm_sub_le_of_unit_increment (u := fun x ↦ w (y + q.radialPhase x θ))
    (convex_Ici R) (by positivity) _ hr hρ
  intro a ha b hb hab
  obtain ⟨z, hz, he⟩ := exists_sampling_radius hw a y
  have hz' : |z - b| ≤ 2 * Real.pi / |K| + 1 := (abs_sub_le z a b).trans (add_le_add hz hab)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (U (polarPoint z θ)) _).trans
  rw [norm_sub_rev (U (polarPoint z θ))]
  exact add_le_add (q.norm_sample_sub_le_of_le hR ha θ z y he (by linarith))
    (q.norm_sample_sub_le_of_le hR hb θ z y he hz')
end PlanarComparison

/-! Displacement of the phase after removing the leading radial term,
modulo the full group of wave periods. -/

namespace PlanarComparison
variable (q : PlanarComparison U w ω₀ m K) (hs : IsSmoothSpiral f D ω₀ m U K w)
variable (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)
include hs hw in
omit [FiniteDimensional ℝ H] in
theorem exists_radialPhase_difference :
    ∃ C ≥ 0, ∀ R ≥ 1, ∀ r ≥ R, ∀ ρ ≥ R, ∀ θ α y,
      ‖w (y + q.radialPhase ρ α) - w (y + q.radialPhase r θ)‖ ≤
        C * (1 + ‖polarPoint r θ - polarPoint ρ α‖) / R := by
  obtain ⟨A, hA⟩ := (hs.bounded_profile_and_aderiv hw.smooth).2
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hc := q.sampleBound_nonneg
  let L := A * (Real.pi / 2)
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨4 * q.sampleBound + 2 * L, by positivity, fun R hR r hr ρ hρ θ α y ↦ ?_⟩
  have hp := zero_lt_one.trans_le hR
  have hr₀ := hp.trans_le hr
  have hρ₀ := hp.trans_le hρ
  let d := ‖polarPoint r θ - polarPoint ρ α‖
  have hd : 0 ≤ d := norm_nonneg _
  have hn : |ρ - r| ≤ d := by
    rw [abs_sub_comm]
    simpa only [norm_polarPoint, abs_of_pos hr₀, abs_of_pos hρ₀] using
      abs_norm_sub_norm_le (polarPoint r θ) (polarPoint ρ α)
  obtain ⟨z, hz, he⟩ := exists_sampling_radius hw r y
  have h₁ := q.radialPhase_difference hw hR hρ hr α y
  have h₂ := q.norm_sample_sub_le_of_le hR hr α z y he (by linarith)
  have h₃ := q.norm_sample_sub_le_of_le hR hr θ z y he (by linarith)
  rw [norm_sub_rev] at h₃
  have h₄ : ‖U (polarPoint z α) - U (polarPoint z θ)‖ ≤ L * (2 * d / R) := by
    rw [norm_sub_rev]
    apply (norm_angular_displacement_le (hs.smooth.differentiable (by simp)) hA z θ α).trans
    exact mul_le_mul_of_nonneg_left ((norm_direction_sub_le hr₀ hρ₀.le θ α).trans
      (div_le_div_of_nonneg_left (by positivity) hp hr)) hL
  apply (norm_sub_le_norm_sub_add_norm_sub _ (w (y + q.radialPhase r α)) _).trans
  apply (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ (U (polarPoint z α)) _).trans
    (add_le_add h₂ ((norm_sub_le_norm_sub_add_norm_sub _ (U (polarPoint z θ)) _).trans
      (add_le_add h₄ h₃))))).trans
  change _ ≤ _ * (1 + d) / R
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hn hc, mul_nonneg hc hd]

include hs hw in
theorem exists_radialPhase_alignment (hne : (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) :
    ∃ C ≥ 0, ∀ R ≥ 1, ∀ r ≥ R, ∀ ρ ≥ R, ∀ θ α,
      ∃ d : ℝ, Periodic w d ∧
        |q.phase ρ α - (q.phase r θ + K * (ρ - r) + d)| ≤
          C * (1 + ‖polarPoint r θ - polarPoint ρ α‖) / R := by
  obtain ⟨_, hn⟩ := IsStableOutgoingWaveTrain.exists_deriv_ne_zero_of_phase hne
  obtain ⟨A, hA, ha⟩ := exists_period_bound Real.two_pi_pos hw.smooth hw.periodic hn
  obtain ⟨B, hB, hb⟩ := q.exists_radialPhase_difference hs hw
  refine ⟨A * B, by positivity, fun R hR r hr ρ hρ θ α ↦ ?_⟩
  obtain ⟨d, hd, he⟩ := ha _ _ _ (hb R hR r hr ρ hρ θ α)
  refine ⟨d, hd, ?_⟩
  rw [show q.phase ρ α - (q.phase r θ + K * (ρ - r) + d) =
    q.radialPhase ρ α - (q.radialPhase r θ + d) by unfold radialPhase; ring]
  exact he.trans_eq (by ring)
end PlanarComparison

/-! Plane phases at the same observation point expressed in the
coordinates of two different spiral windows. -/

namespace PlanarComparison
variable (q : PlanarComparison U w ω₀ m K) (hs : IsSmoothSpiral f D ω₀ m U K w)
variable (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)
include hs hw in
theorem exists_frame_phase_bound (hne : (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) :
    ∃ C ≥ 0, ∀ {r θ ρ α : ℝ} {y : ℝ^2}, PolarDisplacement r θ ρ α y →
    ∀ S ≥ 1, 4 * S ≤ r → ∀ x : ℝ^2, ‖y‖ + ‖x‖ ≤ S →
      ∃ d : ℝ, Periodic w d ∧
        |K * (y + rotate (-θ) (rotate α x)) 0 + q.phase r θ + d -
          (K * x 0 + q.phase ρ α)| ≤ C * (S ^ 2 / r) := by
  obtain ⟨A, hA, ha⟩ := q.exists_radialPhase_alignment hs hw hne
  refine ⟨|K| + 4 * A, by positivity, fun {r θ ρ α y} h S hS hr x hx ↦ ?_⟩
  have hr₀ : 0 < r := by linarith
  have hy : 2 * ‖y‖ ≤ r := by linarith [norm_nonneg x]
  have hρ := h.radius_lower hy
  obtain ⟨d, hd, he⟩ := ha (r / 2) (by linarith) r (by linarith) ρ hρ θ α
  rw [h.norm_sub] at he
  refine ⟨d, hd, ?_⟩
  have he' : |q.phase ρ α - (q.phase r θ + K * (ρ - r) + d)| ≤ 4 * A * (S ^ 2 / r) := by
    apply he.trans
    have hh : 1 + ‖y‖ ≤ 2 * S ^ 2 := by nlinarith [norm_nonneg x]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hA)
      (by positivity : 0 ≤ r / 2)).trans_eq (by ring)
  let u := rotate (-θ) (rotate α x)
  have h₁ : |u 0 - x 0| ≤ 2 * ‖y‖ / r * ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (u - x) 0).trans (h.axis_difference hr₀ x)
  have h₂ : |(u 0 - x 0) - (ρ - r - y 0)| ≤ S ^ 2 / r := by
    apply (abs_sub _ _).trans ((add_le_add h₁ (h.radius_expansion hr₀)).trans ?_)
    rw [div_mul_eq_mul_div, ← add_div]
    exact div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg ‖x‖, pow_le_pow_left₀ (by positivity) hx 2]) hr₀.le
  rw [PiLp.add_apply, show K * (y 0 + u 0) + q.phase r θ + d - (K * x 0 + q.phase ρ α) =
    K * ((u 0 - x 0) - (ρ - r - y 0)) - (q.phase ρ α - (q.phase r θ + K * (ρ - r) + d))
    by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)) he').trans_eq (by ring)
end PlanarComparison
end SpiralWave
