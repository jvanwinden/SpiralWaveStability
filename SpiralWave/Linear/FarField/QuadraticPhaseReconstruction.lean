/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Linear.FarField.BlochLongitudinalCorrector

@[expose] public noncomputable section

namespace SpiralWave
open Complex Filter Function MeasureTheory Set
open scoped ContDiff Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {K Ω : ℝ} {w : ℝ → H}

/-! Smooth spatial regularity for classical periodic Bloch equations. -/
/-- Smooth forcing upgrades the challenge's classical `C²` solution to `C∞`. -/
theorem IsBlochResolventSolution.contDiff
    (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)
    {ξ ζ : ℝ} {μ : ℂ} {v b : ℝ → ComplexState H}
    (hv : IsBlochResolventSolution f D K Ω w ξ ζ μ v b)
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ v := by
  let T : (ComplexState H →L[ℂ] ComplexState H) →L[ℝ] (ComplexState H →L[ℝ] ComplexState H) :=
    ContinuousLinearMap.restrictScalarsL ℂ (ComplexState H) (ComplexState H) ℝ ℝ
  have hc : ContDiff ℝ ∞ (fun t ↦ complexify (fderiv ℝ f (w t))) := by
    exact complexify.contDiff.comp ((hp.smooth.fderiv_right (by simp)).comp h.smooth)
  let A := complexify D.toContinuousLinearMap
  have hB := (hc.sub (contDiff_const (c := (ξ ^ 2 + ζ ^ 2) • A))).sub
    (contDiff_const (c := μ • (1 : ComplexState H →L[ℂ] ComplexState H)))
  apply contDiff_secondOrder_solution
    ((hp.blochLeadingEquiv h.wavenumber).restrictScalars ℝ)
    (fun _ ↦ T (Ω • 1 + (2 * K * ξ * I) • complexify D.toContinuousLinearMap))
    _ b v contDiff_const (T.contDiff.comp hB) hb hv.smooth
  intro t
  change K ^ 2 • D.baseChange ℂ (deriv (deriv v) t) +
    (Ω • deriv v t + (2 * K * ξ * I) • D.baseChange ℂ (deriv v t)) +
    ((fderiv ℝ f (w t)).toLinearMap.baseChange ℂ (v t) -
      (ξ ^ 2 + ζ ^ 2) • D.baseChange ℂ (v t) - μ • v t) = b t
  rw [← hv.equation t, show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  abel

theorem IsBlochResolventSolution.contDiff_eigenfunction
    (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)
    {ξ ζ : ℝ} {μ : ℂ} {v : ℝ → ComplexState H}
    (hv : IsBlochResolventSolution f D K Ω w ξ ζ μ v 0) : ContDiff ℝ ∞ v := hv.contDiff h hp contDiff_const

variable {h : IsStableOutgoingWaveTrain f D K Ω w} {hp : IsSmoothParabolic f D}

/-! Smoothness of the normalized phase correctors and nearby Bloch eigenprofiles. -/
theorem IsStableOutgoingWaveTrain.phaseVector_contDiff
    (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D) :
    ContDiff ℝ ∞ (h.phaseVector hp) := (h.phaseVector_solution hp).contDiff_eigenfunction h hp

theorem periodicDiffusion_contDiff (v : WaveCell H)
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (periodicDiffusion D v) :=
  (complexify D.toContinuousLinearMap |>.restrictScalars ℝ).contDiff.comp hv

namespace BlochPhaseSplit
variable (s : BlochPhaseSplit h hp)

theorem inverse_contDiff (b : WaveCell H) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (s.inverse b) := by
  apply (s.solve b).contDiff h hp
  exact hb.sub ((h.phaseVector_contDiff hp).const_smul (s.functional b))

theorem longitudinalCorrector_contDiff : ContDiff ℝ ∞ s.longitudinalCorrector := by
  apply s.longitudinalCorrector_outgoing_equation.contDiff h hp
  have hw₁ : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp h.smooth).2
  have hw₂ : ContDiff ℝ ∞ (iteratedDeriv 2 w) := by
    rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (contDiff_infty_iff_deriv.mp hw₁).2
  exact ((realToComplex.contDiff.comp (D.toContinuousLinearMap.contDiff.comp hw₂)).const_smul (-(2 * K))).sub
    ((realToComplex.contDiff.comp hw₁).const_smul s.phaseSpeed)

theorem longitudinalCorrectorDerivative_contDiff : ContDiff ℝ ∞ s.longitudinalCorrectorDerivative :=
  (contDiff_infty_iff_deriv.mp s.longitudinalCorrector_contDiff).2

theorem longitudinalDiffusionSource_contDiff : ContDiff ℝ ∞ s.longitudinalDiffusionSource :=
  (periodicDiffusion_contDiff _ (h.phaseVector_contDiff hp)).add
    ((periodicDiffusion_contDiff _ s.longitudinalCorrectorDerivative_contDiff).const_smul (2 * K : ℂ))

theorem longitudinalSecondCorrector_contDiff : ContDiff ℝ ∞ s.longitudinalSecondCorrector :=
  s.inverse_contDiff _ (s.longitudinalDiffusionSource_contDiff.add
    (s.longitudinalCorrector_contDiff.const_smul (s.phaseSpeed : ℂ)))

theorem transverseCorrector_contDiff : ContDiff ℝ ∞ s.transverseCorrector :=
  s.inverse_contDiff _ (periodicDiffusion_contDiff _ (h.phaseVector_contDiff hp))
end BlochPhaseSplit

/-! The real profile equation at zero frequency, including the scalar
solvability condition for an arbitrary real periodic source. -/
def profileOperator (f : H → H) (D : H →ₗ[ℝ] H) (K Ω : ℝ) (w v : ℝ → H) (θ : ℝ) : H :=
  K ^ 2 • D (deriv (deriv v) θ) + Ω • deriv v θ + fderiv ℝ f (w θ) (v θ)

theorem deriv_vectorRe {v : ℝ → ComplexState H} (hv : Differentiable ℝ v) :
    deriv (fun θ ↦ vectorRe (v θ)) = fun θ ↦ vectorRe (deriv v θ) := by
  funext θ
  exact (vectorRe.hasFDerivAt.comp_hasDerivAt θ (hv θ).hasDerivAt).deriv

theorem IsBlochResolventSolution.real_equation {v b : ℝ → ComplexState H}
    (hv : IsBlochResolventSolution f D K Ω w 0 0 0 v b) (θ : ℝ) :
    profileOperator f D K Ω w (fun z ↦ vectorRe (v z)) θ = vectorRe (b θ) := by
  have hRe (A : H →ₗ[ℝ] H) (z : ComplexState H) :
      vectorRe (A.baseChange ℂ z) = A (vectorRe z) :=
    vectorRe_complexify A.toContinuousLinearMap z
  have he := congrArg vectorRe (hv.equation θ)
  have hd := hv.smooth.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv v) :=
    (show ContDiff ℝ 1 (deriv v) from
      (hv.smooth.of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).deriv').differentiable one_ne_zero
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
    zero_smul, add_zero, sub_zero, map_add, map_smul, hRe,
    show 2 = 1 + 1 from rfl, iteratedDeriv_succ] at he
  rw [profileOperator, deriv_vectorRe hd, deriv_vectorRe hd']
  exact he

theorem IsStableOutgoingWaveTrain.profileOperator_deriv
    (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D) (θ : ℝ) :
    profileOperator f D K Ω w (deriv w) θ = 0 := by
  simpa only [phaseVector_apply, vectorRe_realToComplex, Pi.zero_apply, map_zero,
    show vectorRe (0 : ComplexState H) = 0 from map_zero vectorRe] using
    (h.phaseVector_solution hp).real_equation θ

namespace BlochPhaseSplit
variable (s : BlochPhaseSplit h hp)
include h hp s in
theorem exists_real_profile_solution {b : ℝ → H} (hb : ContDiff ℝ ∞ b)
    (hper : Periodic b (2 * Real.pi)) :
    ∃ c : ℝ, ∃ v : ℝ → H, ContDiff ℝ ∞ v ∧ Periodic v (2 * Real.pi) ∧
      ∀ θ, profileOperator f D K Ω w v θ = b θ - c • deriv w θ := by
  let B : WaveCell H :=
    PeriodicMap.ofContinuous wavePeriod_pos.ne' (fun θ ↦ realToComplex (b θ))
      (realToComplex.continuous.comp hb.continuous) (fun θ ↦ congrArg realToComplex (hper θ))
  have hB : ContDiff ℝ ∞ B := realToComplex.contDiff.comp hb
  refine ⟨(s.functional B).re, fun θ ↦ vectorRe (s.inverse B θ),
    vectorRe.contDiff.comp (s.inverse_contDiff _ hB), fun θ ↦ ?_, fun θ ↦ ?_⟩
  · exact congrArg vectorRe ((s.inverse B).periodic θ)
  · rw [(s.solve B).real_equation]
    change vectorRe (B θ - s.functional B • h.phaseVector hp θ) = _
    rw [map_sub, h.phaseVector_apply,
      vectorRe_smul_of_conjugate _ (vectorConj_realToComplex _), vectorRe_realToComplex]
    exact congrArg (· - (s.functional B).re • deriv w θ) (vectorRe_realToComplex (b θ))

/-! Real first and second corrector equations for scalar phase modulation. -/
def firstProfile (θ : ℝ) : H := vectorRe (s.longitudinalCorrector θ)

theorem firstProfile_contDiff : ContDiff ℝ ∞ s.firstProfile :=
  vectorRe.contDiff.comp s.longitudinalCorrector_contDiff

theorem firstProfile_periodic : Periodic s.firstProfile (2 * Real.pi) :=
  fun θ ↦ congrArg vectorRe (s.longitudinalCorrector.periodic θ)

def longitudinalProfile (θ : ℝ) : H := vectorRe (s.longitudinalSecondCorrector θ)

theorem longitudinalProfile_contDiff : ContDiff ℝ ∞ s.longitudinalProfile :=
  vectorRe.contDiff.comp s.longitudinalSecondCorrector_contDiff

theorem longitudinalProfile_periodic : Periodic s.longitudinalProfile (2 * Real.pi) :=
  fun θ ↦ congrArg vectorRe (s.longitudinalSecondCorrector.periodic θ)

def transverseProfile (θ : ℝ) : H := vectorRe (s.transverseCorrector θ)

theorem transverseProfile_contDiff : ContDiff ℝ ∞ s.transverseProfile :=
  vectorRe.contDiff.comp s.transverseCorrector_contDiff

theorem transverseProfile_periodic : Periodic s.transverseProfile (2 * Real.pi) :=
  fun θ ↦ congrArg vectorRe (s.transverseCorrector.periodic θ)

theorem firstProfile_equation (θ : ℝ) :
    profileOperator f D K Ω w s.firstProfile θ =
      -(2 * K) • D (deriv (deriv w) θ) - s.phaseSpeed • deriv w θ := by
  unfold firstProfile
  rw [s.longitudinalCorrector_outgoing_equation.real_equation]
  rw [map_sub, map_smul, map_smul,
    vectorRe_realToComplex, vectorRe_realToComplex, show 2 = 1 + 1 from rfl,
    iteratedDeriv_succ, iteratedDeriv_one]

theorem longitudinalProfile_equation (θ : ℝ) :
    profileOperator f D K Ω w s.longitudinalProfile θ =
      D (deriv w θ) + (2 * K) • D (deriv s.firstProfile θ) +
        s.phaseSpeed • s.firstProfile θ - s.longitudinalDiffusion • deriv w θ := by
  unfold longitudinalProfile firstProfile
  rw [s.longitudinalSecondCorrector_solution.real_equation,
    deriv_vectorRe (s.longitudinalCorrector_contDiff.differentiable (by simp))]
  change vectorRe (complexify D.toContinuousLinearMap (realToComplex (deriv w θ)) +
    (2 * K : ℂ) • complexify D.toContinuousLinearMap (deriv s.longitudinalCorrector θ) +
    (s.phaseSpeed : ℂ) • s.longitudinalCorrector θ -
    (s.longitudinalDiffusion : ℂ) • realToComplex (deriv w θ)) = _
  rw [show (2 * K : ℂ) = ((2 * K : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.coe_smul, map_sub, map_add]
  rw [map_smul, map_smul, map_smul]
  simp only [vectorRe_complexify, vectorRe_realToComplex]
  rfl

theorem transverseProfile_equation (θ : ℝ) :
    profileOperator f D K Ω w s.transverseProfile θ =
      D (deriv w θ) - s.transverseDiffusion • deriv w θ := by
  unfold transverseProfile
  rw [s.transverseCorrector_solution.real_equation]
  change vectorRe (complexify D.toContinuousLinearMap (realToComplex (deriv w θ)) -
    (s.transverseDiffusion : ℂ) • realToComplex (deriv w θ)) = _
  simp only [Complex.coe_smul, map_sub]
  rw [map_smul]
  simp only [vectorRe_complexify, vectorRe_realToComplex]
  rfl
end BlochPhaseSplit

/-! A zero-frequency solution inherits every common period of the source
and the background wave. A period shift changes the solution by a phase
mode, and boundedness excludes a nonzero increment. -/
theorem IsBlochResolventSolution.period_of_source
    (h : IsStableOutgoingWaveTrain f D K Ω w) {v b : ℝ → ComplexState H}
    (hv : IsBlochResolventSolution f D K Ω w 0 0 0 v b)
    {d : ℝ} (hd : Periodic w d) (hb : Periodic b d) : Periodic v d := by
  have hs : IsBlochResolventSolution f D K Ω w 0 0 0 (fun θ ↦ v (θ + d)) b := by
    refine ⟨hv.smooth.comp (contDiff_id.add contDiff_const), hv.periodic.add_const d, fun θ ↦ ?_⟩
    simpa only [iteratedDeriv_comp_add_const, deriv_comp_add_const, hd θ, hb θ]
      using hv.equation (θ + d)
  have he := hs.sub hv
  rw [sub_self] at he
  obtain ⟨c, hc⟩ := (h.origin_spectrum he).1
  apply periodic_of_periodic_increment Real.two_pi_pos.ne' hv.smooth.continuous hv.periodic
  change Periodic ((fun θ ↦ v (θ + d)) - v) d
  rw [← hc]
  exact fun θ ↦ congrArg (fun z ↦ c • realToComplex z) (periodic_deriv hd θ)

theorem IsStableOutgoingWaveTrain.period_of_profileOperator
    (h : IsStableOutgoingWaveTrain f D K Ω w) {v : ℝ → H} (hv : ContDiff ℝ ∞ v)
    (hp : Periodic v (2 * Real.pi)) {d : ℝ} (hd : Periodic w d)
    (hb : Periodic (profileOperator f D K Ω w v) d) : Periodic v d := by
  have hs : IsBlochResolventSolution f D K Ω w 0 0 0 (fun θ ↦ realToComplex (v θ))
      (fun θ ↦ realToComplex (profileOperator f D K Ω w v θ)) := by
    refine ⟨(realToComplex.contDiff.comp hv).of_le (by simp),
      fun θ ↦ congrArg realToComplex (hp θ), fun θ ↦ ?_⟩
    simp [profileOperator, iteratedDeriv_realToComplex hv,
      deriv_realToComplex (hv.differentiable (by simp) θ), iteratedDeriv_succ, iteratedDeriv_zero]
  have he := hs.period_of_source h hd (fun θ ↦ congrArg realToComplex (hb θ))
  exact fun θ ↦ realToComplex_injective (he θ)

namespace BlochPhaseSplit
variable (s : BlochPhaseSplit h hp) {d : ℝ}

theorem firstProfile_period (hd : Periodic w d) : Periodic s.firstProfile d := by
  apply h.period_of_profileOperator s.firstProfile_contDiff s.firstProfile_periodic hd
  intro θ
  rw [s.firstProfile_equation, s.firstProfile_equation, periodic_deriv (periodic_deriv hd),
    periodic_deriv hd]

theorem longitudinalProfile_period (hd : Periodic w d) : Periodic s.longitudinalProfile d := by
  apply h.period_of_profileOperator s.longitudinalProfile_contDiff s.longitudinalProfile_periodic hd
  intro θ
  rw [s.longitudinalProfile_equation, s.longitudinalProfile_equation, periodic_deriv hd,
    periodic_deriv (s.firstProfile_period hd), s.firstProfile_period hd]

theorem transverseProfile_period (hd : Periodic w d) : Periodic s.transverseProfile d := by
  apply h.period_of_profileOperator s.transverseProfile_contDiff s.transverseProfile_periodic hd
  intro θ
  rw [s.transverseProfile_equation, s.transverseProfile_equation, periodic_deriv hd]
end BlochPhaseSplit

/-! Reconstruction of local quadratic phase polynomials with the first and
second spatial correctors of a planar outgoing wave. -/

namespace BlochPhaseSplit
variable (s : BlochPhaseSplit h hp)

def phaseJet (θ a b c d : ℝ) : H :=
  a • deriv w θ + b • vectorRe (s.longitudinalCorrector θ) -
    c • vectorRe (s.longitudinalSecondCorrector θ) - d • vectorRe (s.transverseCorrector θ)

def quadraticPhase (β : ℝ) (P : PlanarQuadratic) (x : ℝ^2) : H :=
  let z := euclideanPlaneCoordinates x
  s.phaseJet (K * x 0 + β) (P.eval z) (P.first z) P.dxx P.dyy

theorem phaseJet_sub (θ a b c d a' b' c' d' : ℝ) :
    s.phaseJet θ a b c d - s.phaseJet θ a' b' c' d' =
      s.phaseJet θ (a - a') (b - b') (c - c') (d - d') := by
  unfold phaseJet
  simp only [sub_smul]
  abel

theorem exists_phaseJet_bound :
    ∃ B ≥ 0, ∀ θ (P : PlanarQuadratic), ‖s.phaseJet θ P.value P.dx P.dxx P.dyy‖ ≤ B * ‖P‖ := by
  refine ⟨‖h.phaseVector hp‖ + ‖s.longitudinalCorrector‖ +
    ‖s.longitudinalSecondCorrector‖ + ‖s.transverseCorrector‖, by positivity, fun θ P ↦ ?_⟩
  have hh : ‖deriv w θ‖ ≤ ‖h.phaseVector hp‖ := by
    simpa only [h.phaseVector_apply, norm_realToComplex] using (h.phaseVector hp).norm_apply_le θ
  unfold phaseJet
  grw [norm_sub_le, norm_sub_le, norm_add_le]
  simp only [norm_smul, add_mul]
  grw [P.norm_value_le, P.norm_dx_le, P.norm_dxx_le, P.norm_dyy_le, hh]
  simp only [mul_comm ‖P‖]
  gcongr <;> exact (norm_vectorRe_le _).trans (PeriodicMap.norm_apply_le _ _)
end BlochPhaseSplit

/-! Exact linear transport and diffusion of a corrected quadratic phase. -/
omit [FiniteDimensional ℝ H] in
theorem convectedProfile.profile_residual {v : ℝ → H} (hv : ContDiff ℝ ∞ v)
    (c K Ω β : ℝ) (P : PlanarQuadratic) (a t : ℝ) (x : ℝ^2)
    (f : H → H) (D : H →ₗ[ℝ] H) (w : ℝ → H) :
    let θ := K * x 0 - Ω * t + β
    HasParabolicResidual D (fderiv ℝ f (w θ)) t x (convectedProfile c K Ω β P a v)
      (P.convected c a t x • profileOperator f D K Ω w v θ +
       (P.dxx + P.dyy) • D (v θ) +
       P.first (movingCoordinates c t x) • ((2 * K) • D (deriv v θ) + c • v θ) -
       a • v θ) := residual hv c K Ω β P a t x D _

omit [FiniteDimensional ℝ H] in
theorem travelingProfile.profile_residual {v : ℝ → H} (hv : ContDiff ℝ ∞ v)
    (K Ω β t : ℝ) (x : ℝ^2) (f : H → H) (D : H →ₗ[ℝ] H) (w : ℝ → H) :
    let θ := K * x 0 - Ω * t + β
    HasParabolicResidual D (fderiv ℝ f (w θ)) t x (travelingProfile v K Ω β)
      (profileOperator f D K Ω w v θ) := residual hv K Ω β t x D _

namespace BlochPhaseSplit
variable (s : BlochPhaseSplit h hp)

def linearPhaseRate (P : PlanarQuadratic) : ℝ :=
  s.longitudinalDiffusion * P.dxx + s.transverseDiffusion * P.dyy

def linearPhaseEvolution (β : ℝ) (P : PlanarQuadratic) (t : ℝ) (x : ℝ^2) : H :=
  s.phaseJet (K * x 0 - Ω * t + β) (P.convected s.phaseSpeed (s.linearPhaseRate P) t x)
    (P.first (movingCoordinates s.phaseSpeed t x)) P.dxx P.dyy

theorem linearPhaseEvolution_eq (β : ℝ) (P : PlanarQuadratic) :
    s.linearPhaseEvolution β P = fun t x ↦
      convectedProfile s.phaseSpeed K Ω β P (s.linearPhaseRate P) (deriv w) t x +
      convectedProfile s.phaseSpeed K Ω β P.xDerivative 0 s.firstProfile t x -
      P.dxx • travelingProfile s.longitudinalProfile K Ω β t x -
      P.dyy • travelingProfile s.transverseProfile K Ω β t x := by
  funext t x
  simp only [linearPhaseEvolution, phaseJet, convectedProfile, travelingProfile,
    PlanarQuadratic.xDerivative_convected, firstProfile, longitudinalProfile, transverseProfile]

theorem linearPhaseEvolution_contDiff (β : ℝ) (P : PlanarQuadratic) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ^2 ↦ s.linearPhaseEvolution β P z.1 z.2) := by
  rw [s.linearPhaseEvolution_eq]
  exact (((convectedProfile.contDiff (v := deriv w) h.smooth.deriv' _ _ _ _ _ _).add
    (convectedProfile.contDiff s.firstProfile_contDiff _ _ _ _ _ _)).sub
    ((travelingProfile.contDiff s.longitudinalProfile_contDiff _ _ _).const_smul _)).sub
    ((travelingProfile.contDiff s.transverseProfile_contDiff _ _ _).const_smul _)

theorem linearPhaseEvolution_residual (β : ℝ) (P : PlanarQuadratic) (t : ℝ) (x : ℝ^2) :
    HasParabolicResidual D (fderiv ℝ f (w (K * x 0 - Ω * t + β))) t x
      (s.linearPhaseEvolution β P) 0 := by
  have ha := convectedProfile.profile_residual (v := deriv w) h.smooth.deriv'
    s.phaseSpeed K Ω β P (s.linearPhaseRate P) t x f D w
  have hb := convectedProfile.profile_residual s.firstProfile_contDiff
    s.phaseSpeed K Ω β P.xDerivative 0 t x f D w
  have hc := travelingProfile.profile_residual s.longitudinalProfile_contDiff K Ω β t x f D w
  have hd := travelingProfile.profile_residual s.transverseProfile_contDiff K Ω β t x f D w
  rw [s.linearPhaseEvolution_eq]
  apply (((ha.add hb).sub (hc.smul P.dxx)).sub (hd.smul P.dyy)).congr
  simp only [h.profileOperator_deriv hp, s.firstProfile_equation, s.longitudinalProfile_equation,
    s.transverseProfile_equation, PlanarQuadratic.xDerivative_convected,
    PlanarQuadratic.first_xDerivative, linearPhaseRate]
  simp only [PlanarQuadratic.xDerivative]
  module

/-! Local recovery of all coefficients of a corrected quadratic phase.
A translated grid samples the same point of the wave in every column. -/
theorem phaseJet_period {d : ℝ} (hd : Periodic w d) : Periodic s.phaseJet d := by
  intro θ
  funext a b c e
  change a • deriv w (θ + d) + b • s.firstProfile (θ + d) -
    c • s.longitudinalProfile (θ + d) - e • s.transverseProfile (θ + d) = _
  rw [periodic_deriv hd, s.firstProfile_period hd, s.longitudinalProfile_period hd,
    s.transverseProfile_period hd]
  rfl

theorem exists_phaseJet_grid (β θ : ℝ) :
    ∃ z : ℝ × ℝ, ‖z‖ ≤ 2 * Real.pi / |K| ∧
      ∀ i : Fin 3 × Fin 3,
        s.phaseJet (K * (z + PlanarQuadratic.grid (2 * Real.pi / K) i).1 + β) = s.phaseJet θ := by
  obtain ⟨b, hb, he⟩ := (s.phaseJet_period h.periodic).exists_mem_Ico Real.two_pi_pos θ β
  refine ⟨((b - β) / K, 0), ?_, fun i ↦ ?_⟩
  · rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (sub_nonneg.mpr hb.1)]
    exact max_le (div_le_div_of_nonneg_right (by linarith [hb.2]) (abs_nonneg _))
      (by positivity)
  · simp only [PlanarQuadratic.grid, Prod.fst_add, mul_add, mul_div_cancel₀ _ h.wavenumber]
    rw [mul_left_comm K, mul_div_cancel₀ _ h.wavenumber, add_right_comm, sub_add_cancel,
      (s.phaseJet_period h.periodic).nat_mul, ← he]

theorem exists_quadraticPhase_sampling (hne : (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) :
    ∃ R ≥ 0, ∃ C ≥ 0, ∀ β : ℝ, ∃ X : Fin 3 × Fin 3 → ℝ^2,
      ∃ T : (Fin 3 × Fin 3 → H) →L[ℝ] PlanarQuadratic,
        (∀ i, ‖X i‖ ≤ R) ∧ ‖T‖ ≤ C ∧
          ∀ P : PlanarQuadratic, T (fun i ↦ s.quadraticPhase β P (X i)) = P := by
  obtain ⟨x, q, hq⟩ := h.exists_planarPhaseBUC_coordinate hne
  let θ := K * x 0
  let L := 2 * Real.pi / K
  let M := 2 * Real.pi / |K|
  have hM : 0 ≤ M := by unfold M; positivity
  let a := q (vectorRe (s.longitudinalCorrector θ))
  let b := -q (vectorRe (s.longitudinalSecondCorrector θ))
  let c := -q (vectorRe (s.transverseCorrector θ))
  have he (v w₁ w₂ w₃ : ℝ) : q (s.phaseJet θ v w₁ w₂ w₃) = v + a * w₁ + b * w₂ + c * w₃ := by
    change q (deriv w θ) = 1 at hq
    simp only [phaseJet, map_sub, map_add, map_smul, smul_eq_mul, hq, a, b, c]
    ring
  have hL : L ≠ 0 := div_ne_zero Real.two_pi_pos.ne' h.wavenumber
  obtain ⟨S, hS⟩ := PlanarQuadratic.exists_reconstruction hL a b c
  let V : (Fin 3 × Fin 3 → H) →L[ℝ] (Fin 3 × Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ q.comp (ContinuousLinearMap.proj i)
  let F := S.comp V
  let J := euclideanPlaneEquiv.symm.toContinuousLinearMap
  refine ⟨‖J‖ * (M + ‖PlanarQuadratic.grid L‖), by positivity,
    (1 + 2 * M + 2 * M ^ 2) * ‖F‖, by positivity, fun β ↦ ?_⟩
  obtain ⟨z, hz, hgrid⟩ := s.exists_phaseJet_grid β θ
  let X := fun i ↦ J (z + PlanarQuadratic.grid L i)
  refine ⟨X, (PlanarQuadratic.shiftL (-z)).comp F, fun i ↦ ?_, ?_, fun P ↦ ?_⟩
  · exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add hz (norm_le_pi_norm _ i))) (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    exact ((F v).norm_shift_le (-z) (by rwa [norm_neg] : ‖-z‖ ≤ M)).trans
      ((mul_le_mul_of_nonneg_left (F.le_opNorm v) (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  · have hs : F (fun i ↦ s.quadraticPhase β P (X i)) = P.shift z := by
      refine Eq.trans ?_ (hS (P.shift z))
      apply congrArg S
      funext i
      change q (s.quadraticPhase β P (X i)) = _
      have hx : euclideanPlaneCoordinates (X i) = z + PlanarQuadratic.grid L i :=
        euclideanPlaneEquiv.apply_symm_apply _
      have hj := congrArg Prod.fst hx
      change X i 0 = (z + PlanarQuadratic.grid L i).1 at hj
      dsimp only [quadraticPhase]
      rw [hx, hj, hgrid i, he, PlanarQuadratic.corrected_shift]
      rfl
    rw [ContinuousLinearMap.comp_apply, hs, PlanarQuadratic.shiftL_apply,
      PlanarQuadratic.shift_add, add_neg_cancel, PlanarQuadratic.shift_zero]

/-! Reconstruction and re-centering of the corrected quadratic phase. -/
theorem quadraticPhase_sub (β : ℝ) (P Q : PlanarQuadratic) (x : ℝ^2) :
    s.quadraticPhase β (P - Q) x = s.quadraticPhase β P x - s.quadraticPhase β Q x := by
  dsimp only [quadraticPhase]
  rw [phaseJet_sub]
  congr 1 <;> simp [PlanarQuadratic.first, PlanarQuadratic.eval, PlanarQuadratic.sub_def] <;> ring

theorem quadraticPhase_add (β : ℝ) (P Q : PlanarQuadratic) (x : ℝ^2) :
    s.quadraticPhase β (P + Q) x = s.quadraticPhase β P x + s.quadraticPhase β Q x := by
  apply sub_eq_iff_eq_add.mp
  rw [← s.quadraticPhase_sub, add_sub_cancel_right]

theorem quadraticPhase_translate (β : ℝ) (P : PlanarQuadratic) (x y : ℝ^2) :
    s.quadraticPhase β P (x + y) =
      s.quadraticPhase (K * y 0 + β) (P.shift (euclideanPlaneCoordinates y)) x := by
  dsimp only [quadraticPhase]
  rw [PiLp.add_apply, mul_add, add_assoc, map_add, add_comm (euclideanPlaneCoordinates x),
    PlanarQuadratic.shift_eval]
  congr 1
  simp only [PlanarQuadratic.first, PlanarQuadratic.shift, Prod.fst_add, Prod.snd_add]
  ring

theorem exists_norm_quadraticPhase_le {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ β (P : PlanarQuadratic) (x : ℝ^2), ‖x‖ ≤ R → ‖s.quadraticPhase β P x‖ ≤ C * ‖P‖ := by
  obtain ⟨B, hB, hb⟩ := s.exists_phaseJet_bound
  refine ⟨B * (1 + 2 * R + 2 * R ^ 2), by positivity, fun β P x hx ↦ ?_⟩
  have hz : ‖euclideanPlaneCoordinates x‖ ≤ R := by
    rw [Prod.norm_def]
    exact max_le ((PiLp.norm_apply_le x 0).trans hx) ((PiLp.norm_apply_le x 1).trans hx)
  rw [mul_assoc]
  exact (hb (K * x 0 + β) (P.shift (euclideanPlaneCoordinates x))).trans
    (mul_le_mul_of_nonneg_left (P.norm_shift_le _ hz) hB)

theorem exists_quadraticPhase_reconstruction (hne : (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) :
    Nonempty (LocalReconstruction s.quadraticPhase) := by
  obtain ⟨R, hR, C, hC, hT⟩ := s.exists_quadraticPhase_sampling hne
  choose X T hX hnorm hid using hT
  let S (β : ℝ) : (ℝ^2 → H) →ₗ[ℝ] (Fin 3 × Fin 3 → H) := {
    toFun := fun u i ↦ u (X β i)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  exact ⟨{
    read := fun β ↦ (T β).toLinearMap.comp (S β)
    radius := R
    radius_nonneg := hR
    bound := C
    bound_nonneg := hC
    read_le := fun β u M hu ↦ ((T β).le_opNorm (S β u)).trans
      (mul_le_mul (hnorm β) ((pi_norm_le_iff_of_nonempty _).mpr fun i ↦ hu _ (hX β i))
        (norm_nonneg _) hC)
    read_model := hid
    model_sub := s.quadraticPhase_sub
    model_le := fun _ hR' ↦ s.exists_norm_quadraticPhase_le hR' }⟩
end BlochPhaseSplit
end SpiralWave
