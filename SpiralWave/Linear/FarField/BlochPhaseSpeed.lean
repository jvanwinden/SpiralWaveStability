/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Spectral.AnalyticEigenbranch
public import SpiralWave.Stationary.FarField.FrameComparison

@[expose] public noncomputable section

namespace SpiralWave
open Complex Filter Function Set
open scoped ContDiff Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Continuous complex profiles on one period of the wave train. -/
abbrev WaveCell
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] := PeriodicMap ℂ (2 * Real.pi) (ComplexState H)

section
variable {f : H → H} {D : H →ₗ[ℝ] H}

@[simp] theorem baseChange_realToComplex (A : H →ₗ[ℝ] H) (x : H) :
    A.baseChange ℂ (realToComplex x) = realToComplex (A x) := rfl

/-! Differentiating the wave ODE yields the neutral Bloch phase mode. -/

variable {K Ω : ℝ} {w : ℝ → H}

/-- The derivative of the wave is a classical periodic zero-frequency Bloch
eigenfunction. It is allowed to be zero for constant waves. -/
theorem IsStableOutgoingWaveTrain.phase_bloch_solution
    (h : IsStableOutgoingWaveTrain f D K Ω w) (hf : ContDiff ℝ ∞ f) :
    IsBlochResolventSolution f D K Ω w 0 0 0
      (fun θ ↦ realToComplex (deriv w θ)) 0 := by
  have hp : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp h.smooth).2
  refine ⟨?_, ?_, fun θ ↦ ?_⟩
  · exact (realToComplex.contDiff.comp hp).of_le (by simp)
  · intro θ
    apply congrArg realToComplex
    rw [← deriv_comp_add_const]
    exact congrArg (fun g ↦ deriv g θ) (funext h.periodic)
  · have heq := congrArg realToComplex (h.phase_equation hf θ)
    simpa [iteratedDeriv_realToComplex hp,
      deriv_realToComplex (hp.differentiable (by simp) θ)] using! heq

/-! Strict diffusive bounds for classical Bloch eigenfunctions. -/

section
variable {K Ω ξ ζ : ℝ} {w : ℝ → H} {μ : ℂ} {v b : ℝ → ComplexState H}

omit [FiniteDimensional ℝ H] in
theorem IsBlochResolventSolution.sub
    {v' b' : ℝ → ComplexState H} (h : IsBlochResolventSolution f D K Ω w ξ ζ μ v b)
    (h' : IsBlochResolventSolution f D K Ω w ξ ζ μ v' b') :
    IsBlochResolventSolution f D K Ω w ξ ζ μ (v - v') (b - b') := by
  refine ⟨h.smooth.sub h'.smooth,
    fun θ ↦ congrArg₂ (· - ·) (h.periodic θ) (h'.periodic θ), fun θ ↦ ?_⟩
  rw [iteratedDeriv_sub h.smooth.contDiffAt h'.smooth.contDiffAt,
    deriv_sub (h.smooth.differentiable (by norm_num) θ)
      (h'.smooth.differentiable (by norm_num) θ)]
  simp only [Pi.sub_apply, map_sub, smul_sub]
  have he := h.equation θ
  have he' := h'.equation θ
  rw [← he, ← he']
  abel

omit [FiniteDimensional ℝ H] in
theorem IsBlochResolventSolution.smul (h : IsBlochResolventSolution f D K Ω w ξ ζ μ v b) (c : ℂ) :
    IsBlochResolventSolution f D K Ω w ξ ζ μ (c • v) (c • b) := by
  refine ⟨h.smooth.const_smul c, fun θ ↦ congrArg (c • ·) (h.periodic θ), fun θ ↦ ?_⟩
  have hd : deriv (c • v) θ = c • deriv v θ :=
    ((h.smooth.differentiable (by norm_num) θ).hasDerivAt.const_smul c).deriv
  simp only [iteratedDeriv_const_smul_field, hd, Pi.smul_apply, map_smul]
  rw [smul_comm (K ^ 2 : ℝ) c, smul_comm Ω c,
    smul_comm (2 * K * ξ * I) c, smul_comm (ξ ^ 2 + ζ ^ 2 : ℝ) c,
    smul_comm μ c]
  simpa only [smul_add, smul_sub] using congrArg (c • ·) (h.equation θ)

/-- A nonzero multiple of the phase can only solve a homogeneous Bloch
equation if the phase itself solves that equation. -/
theorem IsBlochResolventSolution.phase_of_mem_span
    (h : IsBlochResolventSolution f D K Ω w ξ ζ μ v 0) (hv : v ≠ 0)
    (hspan : v ∈ Submodule.span ℂ {fun θ ↦ realToComplex (deriv w θ)}) :
    IsBlochResolventSolution f D K Ω w ξ ζ μ
      (fun θ ↦ realToComplex (deriv w θ)) 0 ∧ (fun θ ↦ realToComplex (deriv w θ)) ≠ 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
  have hc0 : c ≠ 0 := by
    intro he
    apply hv
    simpa [he] using hc.symm
  constructor
  · have hh := h.smul c⁻¹
    rw [← hc] at hh
    simpa [smul_smul, hc0] using hh
  · intro he
    apply hv
    simpa [he] using hc.symm

/-- Taking real parts of a phase-mode Bloch equation eliminates its imaginary
first-derivative term. -/
theorem IsStableOutgoingWaveTrain.phase_real_equation
    (h : IsStableOutgoingWaveTrain f D K Ω w) (hf : ContDiff ℝ ∞ f)
    (hv : IsBlochResolventSolution f D K Ω w ξ ζ μ
      (fun θ ↦ realToComplex (deriv w θ)) 0) (θ : ℝ) :
    -(ξ ^ 2 + ζ ^ 2) • D (deriv w θ) = μ.re • deriv w θ := by
  have hp := (h.phase_bloch_solution hf).equation θ
  have he := hv.equation θ
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
    zero_smul, add_zero, sub_zero, Pi.zero_apply] at hp
  rw [hp, zero_add] at he
  have hp' : DifferentiableAt ℝ (deriv w) θ :=
    (contDiff_infty_iff_deriv.mp h.smooth).2.differentiable (by simp) θ
  rw [deriv_realToComplex hp'] at he
  have hi := congrArg vectorRe (sub_eq_zero.mp he)
  simp [Complex.mul_re, Complex.mul_im] at hi
  rwa [neg_smul]

/-- Away from zero spatial frequency, every nonzero classical Bloch
eigenfunction lies strictly left of a fixed diffusive parabola. -/
theorem IsStableOutgoingWaveTrain.diffusive_bloch_bound
    (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D) :
    ∃ d₀ > 0, ∀ ξ ζ μ v, |ξ| ≤ |K| / 2 →
      (ξ ≠ 0 ∨ ζ ≠ 0) →
      IsBlochResolventSolution f D K Ω w ξ ζ μ v 0 → v ≠ 0 → μ.re < -d₀ * (ξ ^ 2 + ζ ^ 2) := by
  obtain ⟨d, hd, hs⟩ := h.spectrum
  have hlower : ∃ a > 0, ∀ z ∈ _root_.spectrum ℂ (D.baseChange ℂ), a ≤ z.re := by
    rcases (_root_.spectrum ℂ (D.baseChange ℂ)).eq_empty_or_nonempty with hempty | hne
    · exact ⟨1, zero_lt_one, by simp [hempty]⟩
    have hfin := Module.End.finite_spectrum (D.baseChange ℂ)
    obtain ⟨z, hz, hmin⟩ := hfin.isCompact.exists_isMinOn hne Complex.continuous_re.continuousOn
    exact ⟨z.re, hp.elliptic z hz, fun _ hw ↦ hmin hw⟩
  obtain ⟨a, ha, hmin⟩ := hlower
  let d₀ := min d (a / 2)
  have hd₀ : 0 < d₀ := lt_min hd (by positivity)
  have hd₀d : d₀ ≤ d := min_le_left _ _
  have hd₀a : d₀ < a := (min_le_right d (a / 2)).trans_lt (by linarith)
  refine ⟨d₀, hd₀, fun ξ ζ μ v hξ hfreq hv hne ↦ ?_⟩
  have hq : 0 < ξ ^ 2 + ζ ^ 2 := by
    rcases hfreq with hξ0 | hζ0
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hξ0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hζ0)
  by_contra hlt
  have hμ : -d₀ * (ξ ^ 2 + ζ ^ 2) ≤ μ.re := le_of_not_gt hlt
  have hμd : -d * (ξ ^ 2 + ζ ^ 2) ≤ μ.re :=
    (mul_le_mul_of_nonneg_right (neg_le_neg hd₀d) hq.le).trans hμ
  obtain ⟨hphase, hnonzero⟩ := hv.phase_of_mem_span hne (hs ξ ζ μ v 0 hξ hμd hv).1
  obtain ⟨θ, hθ⟩ := IsStableOutgoingWaveTrain.exists_deriv_ne_zero_of_phase hnonzero
  have he := h.phase_real_equation hp.smooth hphase θ
  let rate := -μ.re / (ξ ^ 2 + ζ ^ 2)
  have heig : Module.End.HasEigenvector (D.baseChange ℂ) (rate : ℂ)
      (realToComplex (deriv w θ)) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun hz ↦ hθ (realToComplex_injective
      (hz.trans (map_zero realToComplex).symm))⟩
    have hd : D (deriv w θ) = rate • deriv w θ := by
      apply smul_right_injective H (neg_ne_zero.mpr hq.ne')
      dsimp only
      rw [he, smul_smul, show -(ξ ^ 2 + ζ ^ 2) * rate = μ.re by unfold rate; field_simp]
    rw [baseChange_realToComplex, hd, map_smul, Complex.coe_smul]
    rfl
  have haμ : a ≤ rate := hmin _ (Module.End.hasEigenvalue_of_hasEigenvector heig).mem_spectrum
  exact (not_lt_of_ge ((le_div_iff₀ hq).mp haμ))
    (by linarith [mul_lt_mul_of_pos_right hd₀a hq])

/-- At the origin the kernel is the phase line and contains no nonzero range vector. -/
theorem IsStableOutgoingWaveTrain.origin_spectrum
    (h : IsStableOutgoingWaveTrain f D K Ω w)
    (hv : IsBlochResolventSolution f D K Ω w 0 0 0 v 0) :
    (∃ c : ℂ, c • (fun θ ↦ realToComplex (deriv w θ)) = v) ∧
      ∀ z, IsBlochResolventSolution f D K Ω w 0 0 0 z v → v = 0 := by
  obtain ⟨d, _, hs⟩ := h.spectrum
  have he := fun z ↦ hs 0 0 0 v z (by rw [abs_zero]; positivity) (by simp) hv
  exact ⟨Submodule.mem_span_singleton.mp (he 0).1, fun z ↦ (he z).2⟩
end

/-! The exact Bloch equation as a periodic second-order operator on a Banach space. -/
theorem wavePeriod_pos : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos

def IsSmoothParabolic.blochLeadingEquiv
    (h : IsSmoothParabolic f D) (hK : K ≠ 0) : ComplexState H ≃L[ℂ] ComplexState H :=
  h.complexDiffusionEquiv.trans
    (LinearEquiv.smulOfNeZero ℂ (ComplexState H) ((K ^ 2 : ℝ) : ℂ)
      (by exact_mod_cast pow_ne_zero 2 hK)).toContinuousLinearEquiv

@[simp] theorem IsSmoothParabolic.blochLeadingEquiv_apply (h : IsSmoothParabolic f D)
    (hK : K ≠ 0) (z : ComplexState H) : h.blochLeadingEquiv hK z = K ^ 2 • complexify D.toContinuousLinearMap z := by
  change ((K ^ 2 : ℝ) : ℂ) • complexify D.toContinuousLinearMap z = K ^ 2 • complexify D.toContinuousLinearMap z
  exact_mod_cast rfl

def IsStableOutgoingWaveTrain.blochReactionCoefficient (h : IsStableOutgoingWaveTrain f D K Ω w)
    (hf : ContDiff ℝ ∞ f) : PeriodicMap ℂ (2 * Real.pi) (ComplexState H →L[ℂ] ComplexState H) :=
  PeriodicMap.ofContinuous wavePeriod_pos.ne' (fun t ↦ complexify (fderiv ℝ f (w t)))
    (complexify.continuous.comp
      ((hf.continuous_fderiv (by simp)).comp h.smooth.continuous))
    (fun t ↦ by dsimp only; rw [h.periodic t])

namespace IsStableOutgoingWaveTrain
variable (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)

/-! The normalized Bloch operator and its exact relation to the classical equation. -/
def blochNormalizer : WaveCell H →L[ℂ] WaveCell H :=
  PeriodicMap.multiplication wavePeriod_pos.ne'
    (PeriodicMap.const _ (hp.blochLeadingEquiv h.wavenumber).symm.toContinuousLinearMap)

@[simp] theorem blochNormalizer_apply (b : WaveCell H) (t : ℝ) :
    h.blochNormalizer hp b t = (hp.blochLeadingEquiv h.wavenumber).symm (b t) := rfl

def blochDenormalizer : WaveCell H →L[ℂ] WaveCell H :=
  PeriodicMap.multiplication wavePeriod_pos.ne'
    (PeriodicMap.const _ (hp.blochLeadingEquiv h.wavenumber).toContinuousLinearMap)

@[simp] theorem blochDenormalizer_apply (b : WaveCell H) (t : ℝ) :
    h.blochDenormalizer hp b t = hp.blochLeadingEquiv h.wavenumber (b t) := rfl

@[simp] theorem blochNormalizer_denormalizer
    (b : WaveCell H) : h.blochNormalizer hp (h.blochDenormalizer hp b) = b :=
  PeriodicMap.ext fun t ↦ (hp.blochLeadingEquiv h.wavenumber).symm_apply_apply (b t)

@[simp] theorem blochDenormalizer_normalizer
    (b : WaveCell H) : h.blochDenormalizer hp (h.blochNormalizer hp b) = b :=
  PeriodicMap.ext fun t ↦ (hp.blochLeadingEquiv h.wavenumber).apply_symm_apply (b t)

def blochCompact : WaveCell H →L[ℂ] WaveCell H :=
  PeriodicMap.secondInverse wavePeriod_pos + (h.blochNormalizer hp).comp
    ((Ω : ℂ) • PeriodicMap.secondInverseDerivative wavePeriod_pos +
      (PeriodicMap.multiplication wavePeriod_pos.ne' (h.blochReactionCoefficient hp.smooth)).comp
        (PeriodicMap.secondInverse wavePeriod_pos))

def blochRegularized : WaveCell H →L[ℂ] WaveCell H := 1 + h.blochCompact hp

theorem isCompactOperator_blochCompact : IsCompactOperator (h.blochCompact hp) :=
  (PeriodicMap.isCompactOperator_secondInverse wavePeriod_pos).add
    ((((PeriodicMap.isCompactOperator_secondInverseDerivative wavePeriod_pos).smul (Ω : ℂ)).add
      ((PeriodicMap.isCompactOperator_secondInverse wavePeriod_pos).clm_comp
        (PeriodicMap.multiplication wavePeriod_pos.ne' (h.blochReactionCoefficient hp.smooth)))).clm_comp
      (h.blochNormalizer hp))

def phaseVector : WaveCell H :=
  let hs := h.phase_bloch_solution hp.smooth
  PeriodicMap.ofContinuous wavePeriod_pos.ne' (fun t ↦ realToComplex (deriv w t))
    hs.smooth.continuous hs.periodic

@[simp] theorem phaseVector_apply (t : ℝ) : h.phaseVector hp t = realToComplex (deriv w t) := rfl

theorem phaseVector_solution : IsBlochResolventSolution f D K Ω w 0 0 0 (h.phaseVector hp) 0 :=
  h.phase_bloch_solution hp.smooth

theorem phaseVector_nonzero (hne : (fun t ↦ realToComplex (deriv w t)) ≠ 0) :
    h.phaseVector hp ≠ 0 := by
  intro he
  apply hne
  funext t
  exact congrArg (fun v : WaveCell H ↦ v t) he

/-! A polynomial extension of the normalized Bloch operator to complex spatial parameters. -/
def blochMass : WaveCell H →L[ℂ] WaveCell H :=
  (h.blochNormalizer hp).comp (PeriodicMap.secondInverse wavePeriod_pos)

def blochQuadratic : WaveCell H →L[ℂ] WaveCell H :=
  (h.blochNormalizer hp).comp
    ((PeriodicMap.multiplication wavePeriod_pos.ne' (PeriodicMap.const _ (complexify D.toContinuousLinearMap))).comp
      (PeriodicMap.secondInverse wavePeriod_pos))

def blochLinear : WaveCell H →L[ℂ] WaveCell H :=
  (2 * K * I) • (h.blochNormalizer hp).comp
    ((PeriodicMap.multiplication wavePeriod_pos.ne' (PeriodicMap.const _ (complexify D.toContinuousLinearMap))).comp
      (PeriodicMap.secondInverseDerivative wavePeriod_pos))

@[simp] theorem blochMass_apply (u : WaveCell H) (t : ℝ) :
    h.blochMass hp u t = (hp.blochLeadingEquiv h.wavenumber).symm
      (PeriodicMap.secondInverse wavePeriod_pos u t) := rfl

@[simp] theorem blochQuadratic_apply (u : WaveCell H) (t : ℝ) :
    h.blochQuadratic hp u t = (hp.blochLeadingEquiv h.wavenumber).symm
      (complexify D.toContinuousLinearMap (PeriodicMap.secondInverse wavePeriod_pos u t)) := rfl

@[simp] theorem blochLinear_apply (u : WaveCell H) (t : ℝ) :
    h.blochLinear hp u t = (2 * K * I) • (hp.blochLeadingEquiv h.wavenumber).symm
      (complexify D.toContinuousLinearMap (PeriodicMap.secondInverseDerivative wavePeriod_pos u t)) := rfl

def blochPolynomial (ξ ζ μ : ℂ) : WaveCell H →L[ℂ] WaveCell H :=
  h.blochRegularized hp + ξ • h.blochLinear hp -
    (ξ ^ 2 + ζ ^ 2) • h.blochQuadratic hp - μ • h.blochMass hp

theorem blochPolynomial_iff (ξ ζ : ℝ) (μ : ℂ) (u b : WaveCell H) :
    IsBlochResolventSolution f D K Ω w ξ ζ μ (PeriodicMap.secondInverse wavePeriod_pos u) b ↔
      h.blochPolynomial hp ξ ζ μ u = h.blochNormalizer hp b := by
  let v := PeriodicMap.secondInverse wavePeriod_pos u
  have he (t : ℝ) : hp.blochLeadingEquiv h.wavenumber (h.blochPolynomial hp ξ ζ μ u t) =
      K ^ 2 • complexify D.toContinuousLinearMap (iteratedDeriv 2 v t) + Ω • deriv v t +
        complexify (fderiv ℝ f (w t)) (v t) + (2 * K * ξ * I) • complexify D.toContinuousLinearMap (deriv v t) -
        (ξ ^ 2 + ζ ^ 2) • complexify D.toContinuousLinearMap (v t) - μ • v t := by
    have hd : iteratedDeriv 2 v = deriv (deriv v) := by
      rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hd,
      eq_add_of_sub_eq (PeriodicMap.secondInverse_equation wavePeriod_pos u t),
      (PeriodicMap.hasDerivAt_secondInverse wavePeriod_pos u t).deriv]
    simp only [v, blochPolynomial, blochRegularized, blochCompact, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, PeriodicMap.add_apply,
      PeriodicMap.sub_apply, PeriodicMap.smul_apply, PeriodicMap.multiplication_apply,
      blochMass_apply, blochQuadratic_apply, blochLinear_apply, blochNormalizer_apply,
      map_add, map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    simp only [hp.blochLeadingEquiv_apply, map_add,
      show h.blochReactionCoefficient hp.smooth t = complexify (fderiv ℝ f (w t)) from rfl,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    module
  constructor
  · intro hu
    apply PeriodicMap.ext
    intro t
    apply (hp.blochLeadingEquiv h.wavenumber).injective
    rw [he, blochNormalizer_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact hu.equation t
  · intro hu
    refine ⟨PeriodicMap.contDiff_secondInverse wavePeriod_pos u, v.periodic, fun t ↦ ?_⟩
    exact (he t).symm.trans (by rw [hu, blochNormalizer_apply, ContinuousLinearEquiv.apply_symm_apply])

theorem blochRegularized_iff (u b : WaveCell H) :
    IsBlochResolventSolution f D K Ω w 0 0 0 (PeriodicMap.secondInverse wavePeriod_pos u) b ↔
      h.blochRegularized hp u = h.blochNormalizer hp b := by
  simpa [blochPolynomial] using h.blochPolynomial_iff hp 0 0 0 u b
end IsStableOutgoingWaveTrain
end

variable {f : H → H} {D : H →ₗ[ℝ] H} {K Ω : ℝ} {w : ℝ → H}

/-! Changing the transverse Bloch frequency is a bounded diffusion perturbation. -/
def periodicDiffusion (D : H →ₗ[ℝ] H) : WaveCell H →L[ℂ] WaveCell H :=
  PeriodicMap.multiplication wavePeriod_pos.ne' (PeriodicMap.const _ (complexify D.toContinuousLinearMap))

@[simp] theorem periodicDiffusion_apply (D : H →ₗ[ℝ] H) (v : WaveCell H) (x : ℝ) :
    periodicDiffusion D v x = complexify D.toContinuousLinearMap (v x) := rfl

/-! Specialize the operator space instances once for Bloch resolvents and
their real frequency derivatives. Open this scope only in the estimates
that need these instances. -/

namespace WaveCell
scoped instance : NormedAddCommGroup (WaveCell H →L[ℂ] WaveCell H) := ContinuousLinearMap.toNormedAddCommGroup

scoped instance : NormedSpace ℂ (WaveCell H →L[ℂ] WaveCell H) := ContinuousLinearMap.toNormedSpace

scoped instance : NormedSpace ℝ (WaveCell H →L[ℂ] WaveCell H) := NormedSpace.complexToReal

scoped instance : Module ℝ (WaveCell H →L[ℂ] WaveCell H) :=
  (inferInstance : NormedSpace ℝ (WaveCell H →L[ℂ] WaveCell H)).toModule
end WaveCell

/-! The normalized phase functional is derived from the exact Bloch semisimplicity assumption. -/

namespace IsStableOutgoingWaveTrain
variable (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)

theorem origin_kernel_scalar (v : WaveCell H) (hv : IsBlochResolventSolution f D K Ω w 0 0 0 v 0) :
    ∃ c : ℂ, v = c • h.phaseVector hp := by
  obtain ⟨c, hc⟩ := (h.origin_spectrum hv).1
  exact ⟨c, PeriodicMap.ext fun t ↦ congrFun hc.symm t⟩

def phaseSource : WaveCell H :=
  PeriodicMap.secondSource wavePeriod_pos.ne' (h.phaseVector hp) (h.phaseVector_solution hp).smooth

theorem secondInverse_phaseSource :
    PeriodicMap.secondInverse wavePeriod_pos (h.phaseSource hp) = h.phaseVector hp :=
  PeriodicMap.secondInverse_secondSource wavePeriod_pos _ _

theorem phaseSource_nonzero (hne : (fun t ↦ realToComplex (deriv w t)) ≠ 0) :
    h.phaseSource hp ≠ 0 := by
  intro he
  apply h.phaseVector_nonzero hp hne
  rw [← h.secondInverse_phaseSource hp, he, map_zero]

theorem blochRegularized_phaseSource : h.blochRegularized hp (h.phaseSource hp) = 0 := by
  have hv : IsBlochResolventSolution f D K Ω w 0 0 0
      (PeriodicMap.secondInverse wavePeriod_pos (h.phaseSource hp))
      (0 : WaveCell H) := by
    rw [h.secondInverse_phaseSource hp]
    exact h.phaseVector_solution hp
  simpa only [map_zero] using (h.blochRegularized_iff hp (h.phaseSource hp) 0).mp hv

theorem blochRegularized_kernel (u : WaveCell H)
    (hu : h.blochRegularized hp u = 0) : ∃ c : ℂ, u = c • h.phaseSource hp := by
  have hv : IsBlochResolventSolution f D K Ω w 0 0 0 (PeriodicMap.secondInverse wavePeriod_pos u)
      (0 : WaveCell H) :=
    (h.blochRegularized_iff hp u 0).mpr (by simpa only [map_zero] using hu)
  obtain ⟨c, hc⟩ := h.origin_kernel_scalar hp _ hv
  refine ⟨c, (PeriodicMap.secondInverse_injective wavePeriod_pos) ?_⟩
  rw [map_smul, h.secondInverse_phaseSource hp]
  exact hc

theorem blochRegularized_phase_range (hne : (fun t ↦ realToComplex (deriv w t)) ≠ 0)
    (u : WaveCell H) (c : ℂ)
    (hu : h.blochRegularized hp u = c • h.blochNormalizer hp (h.phaseVector hp)) : c = 0 := by
  have hv := (h.blochRegularized_iff hp u (c • h.phaseVector hp)).mpr
    (by simpa only [map_smul] using hu)
  by_contra hc
  have hh := hv.smul c⁻¹
  change IsBlochResolventSolution f D K Ω w 0 0 0 _
    (c⁻¹ • c • (fun θ ↦ realToComplex (deriv w θ))) at hh
  rw [inv_smul_smul₀ hc] at hh
  exact hne ((h.origin_spectrum (h.phase_bloch_solution hp.smooth)).2 _ hh)

theorem exists_phaseFunctional_lift (hne : (fun t ↦ realToComplex (deriv w t)) ≠ 0) :
    ∃ ℓ : WaveCell H →L[ℂ] ℂ,
      ∃ V : WaveCell H →L[ℂ] WaveCell H,
        ℓ (h.phaseVector hp) = 1 ∧
        (∀ v b : WaveCell H,
          IsBlochResolventSolution f D K Ω w 0 0 0 v b → ℓ b = 0) ∧
        (∀ b, IsBlochResolventSolution f D K Ω w 0 0 0 (V b) (b - ℓ b • h.phaseVector hp)) := by
  obtain ⟨φ, G, hφ, hφA, hAG⟩ := exists_cokernel_and_generalized_inverse
    (h.blochCompact hp) (h.isCompactOperator_blochCompact hp)
    (h.phaseSource hp) (h.blochNormalizer hp (h.phaseVector hp)) (h.phaseSource_nonzero hp hne)
    (h.blochRegularized_kernel hp)
    (h.blochRegularized_phase_range hp hne)
  let ℓ := φ.comp (h.blochNormalizer hp)
  let V := (PeriodicMap.secondInverse wavePeriod_pos).comp (G.comp (h.blochNormalizer hp))
  refine ⟨ℓ, V, hφ, ?_, ?_⟩
  · intro v b hv
    let u := PeriodicMap.secondSource wavePeriod_pos.ne' v hv.smooth
    have hRu : PeriodicMap.secondInverse wavePeriod_pos u = v :=
      PeriodicMap.secondInverse_secondSource wavePeriod_pos v hv.smooth
    have ha := (h.blochRegularized_iff hp u b).mp (by rwa [hRu])
    change φ (h.blochNormalizer hp b) = 0
    rw [← ha]
    exact hφA u
  · intro b
    change IsBlochResolventSolution f D K Ω w 0 0 0
      (PeriodicMap.secondInverse wavePeriod_pos (G (h.blochNormalizer hp b)))
      (b - ℓ b • h.phaseVector hp)
    apply (h.blochRegularized_iff hp (G (h.blochNormalizer hp b))
      (b - ℓ b • h.phaseVector hp)).mpr
    change (1 + h.blochCompact hp) (G (h.blochNormalizer hp b)) = _
    rw [hAG, map_sub, map_smul]
    rfl
end IsStableOutgoingWaveTrain

/-! A bounded inverse on the normalized phase complement of the zero-frequency Bloch operator. -/
structure BlochPhaseSplit (h : IsStableOutgoingWaveTrain f D K Ω w)
    (hp : IsSmoothParabolic f D) where
  functional : WaveCell H →L[ℂ] ℂ
  inverse : WaveCell H →L[ℂ] WaveCell H
  normalized : functional (h.phaseVector hp) = 1
  annihilates_range : ∀ v b : WaveCell H,
    IsBlochResolventSolution f D K Ω w 0 0 0 v b → functional b = 0
  solve : ∀ b, IsBlochResolventSolution f D K Ω w 0 0 0 (inverse b)
    (b - functional b • h.phaseVector hp)
  complement : ∀ b, functional (inverse b) = 0

theorem IsStableOutgoingWaveTrain.exists_phaseSplit
    (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)
    (hne : (fun t ↦ realToComplex (deriv w t)) ≠ 0) : Nonempty (BlochPhaseSplit h hp) := by
  obtain ⟨ℓ, V, hℓ, hkill, hV⟩ := h.exists_phaseFunctional_lift hp hne
  let S := V - (ℓ.comp V).smulRight (h.phaseVector hp)
  refine ⟨⟨ℓ, S, hℓ, hkill, ?_, ?_⟩⟩
  · intro b
    have hh := (hV b).sub ((h.phaseVector_solution hp).smul (ℓ (V b)))
    simpa only [smul_zero, sub_zero] using! hh
  · intro b
    change ℓ (V b - ℓ (V b) • h.phaseVector hp) = 0
    rw [map_sub, map_smul, hℓ, smul_eq_mul, mul_one, sub_self]

namespace BlochPhaseSplit
variable {h : IsStableOutgoingWaveTrain f D K Ω w} {hp : IsSmoothParabolic f D}
variable (s : BlochPhaseSplit h hp)

theorem solve_of_functional_zero (b : WaveCell H)
    (hb : s.functional b = 0) : IsBlochResolventSolution f D K Ω w 0 0 0 (s.inverse b) b := by
  simpa only [hb, zero_smul, sub_zero] using s.solve b

theorem inverse_unique (v b : WaveCell H)
    (hv : IsBlochResolventSolution f D K Ω w 0 0 0 v b)
    (hcomp : s.functional v = 0) : v = s.inverse b := by
  have hh := hv.sub (s.solve_of_functional_zero b (s.annihilates_range v b hv))
  rw [sub_self] at hh
  obtain ⟨c, hc⟩ := h.origin_kernel_scalar hp (v - s.inverse b) hh
  have hc0 : c = 0 := by
    have he := congrArg s.functional hc
    simpa only [map_sub, hcomp, s.complement, sub_self, map_smul, s.normalized,
      smul_eq_mul, mul_one] using he.symm
  exact sub_eq_zero.mp (hc.trans (by rw [hc0, zero_smul]))

theorem inverse_phase : s.inverse (h.phaseVector hp) = 0 := by
  have hv : IsBlochResolventSolution f D K Ω w 0 0 0 (s.inverse (h.phaseVector hp)) 0 := by
    simpa only [s.normalized, one_smul, sub_self] using s.solve (h.phaseVector hp)
  simpa only [map_zero] using s.inverse_unique _ 0 hv (s.complement _)
end BlochPhaseSplit

variable {h : IsStableOutgoingWaveTrain f D K Ω w} {hp : IsSmoothParabolic f D}

/-! Construction of the local analytic normalized phase eigenpair. -/

namespace BlochPhaseSplit
variable (s : BlochPhaseSplit h hp)
include s in
theorem phaseVector_ne_zero : h.phaseVector hp ≠ 0 := by
  intro he
  have hh := s.normalized
  rw [he, map_zero] at hh
  exact zero_ne_one hh

include s in
theorem phase_function_ne_zero : (fun t ↦ realToComplex (deriv w t)) ≠ 0 := by
  intro he
  apply s.phaseVector_ne_zero
  apply PeriodicMap.ext
  exact congrFun he

def sourceNormalization : WaveCell H →L[ℂ] ℂ :=
  s.functional.comp (PeriodicMap.secondInverse wavePeriod_pos)

theorem sourceNormalization_phaseSource : s.sourceNormalization (h.phaseSource hp) = 1 := by
  change s.functional (PeriodicMap.secondInverse wavePeriod_pos (h.phaseSource hp)) = 1
  rw [h.secondInverse_phaseSource hp, s.normalized]

theorem bordered_isInvertible :
    (borderedMap (h.blochRegularized hp) s.sourceNormalization
      (h.blochMass hp (h.phaseSource hp))).IsInvertible := by
  have hm : h.blochMass hp (h.phaseSource hp) = h.blochNormalizer hp (h.phaseVector hp) := by
    change h.blochNormalizer hp (PeriodicMap.secondInverse wavePeriod_pos (h.phaseSource hp)) = _
    rw [h.secondInverse_phaseSource hp]
  rw [hm]
  have hb := bijective_borderedMap (h.blochCompact hp)
    (h.isCompactOperator_blochCompact hp) s.sourceNormalization
    (h.phaseSource hp) (h.blochNormalizer hp (h.phaseVector hp)) s.sourceNormalization_phaseSource
    (h.blochRegularized_kernel hp)
    (h.blochRegularized_phase_range hp s.phase_function_ne_zero)
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2), rfl⟩

theorem exists_analytic_source_branch :
    ∃ ψ : ℂ × ℂ → WaveCell H × ℂ,
      AnalyticAt ℂ ψ 0 ∧ ψ 0 = (h.phaseSource hp, 0) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ × ℂ),
        h.blochPolynomial hp z.1 z.2 (ψ z).2 (ψ z).1 = 0 ∧ s.sourceNormalization (ψ z).1 = 1 := by
  obtain ⟨ψ, ha, h0, he⟩ := exists_analytic_eigenBranch
    (h.blochRegularized hp) (h.blochLinear hp) (h.blochQuadratic hp) (h.blochMass hp)
    s.sourceNormalization (h.phaseSource hp) (h.blochRegularized_phaseSource hp)
    s.sourceNormalization_phaseSource s.bordered_isInvertible
  exact ⟨ψ, ha, h0, he.mono fun _ hz ↦ Prod.mk.inj hz⟩
end BlochPhaseSplit

/-! The outgoing corrector determines the sign and value of the phase-branch velocity. -/
theorem IsStableOutgoingWaveTrain.denormalized_blochLinear
    (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)
    (u : WaveCell H) :
    h.blochDenormalizer hp (h.blochLinear hp u) =
      (2 * K * I) • periodicDiffusion D (PeriodicMap.secondInverseDerivative wavePeriod_pos u) := by
  change h.blochDenormalizer hp ((2 * K * I) • h.blochNormalizer hp
    (periodicDiffusion D (PeriodicMap.secondInverseDerivative wavePeriod_pos u))) = _
  rw [map_smul, h.blochDenormalizer_normalizer hp]

namespace IsStableOutgoingWaveTrain
variable (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)

/-- The real forcing obtained by differentiating in the longitudinal frequency. -/
def longitudinalSource : WaveCell H :=
  I • h.blochDenormalizer hp (h.blochLinear hp (h.phaseSource hp))

theorem longitudinalSource_apply (t : ℝ) :
    h.longitudinalSource hp t = -(2 * K) • realToComplex (D (iteratedDeriv 2 w t)) := by
  have hfun : (fun t ↦ PeriodicMap.secondInverse wavePeriod_pos (h.phaseSource hp) t) =
      (fun t ↦ realToComplex (deriv w t)) := by
    funext t
    rw [h.secondInverse_phaseSource hp, h.phaseVector_apply hp]
  have hd : PeriodicMap.secondInverseDerivative wavePeriod_pos (h.phaseSource hp) t =
      realToComplex (iteratedDeriv 2 w t) := by
    rw [← (PeriodicMap.hasDerivAt_secondInverse wavePeriod_pos (h.phaseSource hp) t).deriv]
    change deriv (fun t ↦ PeriodicMap.secondInverse wavePeriod_pos (h.phaseSource hp) t) t = _
    rw [hfun]
    rw [deriv_realToComplex ((contDiff_infty_iff_deriv.mp h.smooth).2.differentiable (by simp) t)]
    rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [longitudinalSource, h.denormalized_blochLinear hp, smul_smul, mul_left_comm, I_mul_I,
    mul_neg_one, PeriodicMap.smul_apply, periodicDiffusion_apply, hd, complexify_realToComplex,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  push_cast
  rfl
end IsStableOutgoingWaveTrain

namespace BlochPhaseSplit
variable (s : BlochPhaseSplit h hp)

def phaseSpeed : ℝ := (s.functional (h.longitudinalSource hp)).re

theorem phaseSpeed_spec :
    0 < s.phaseSpeed ∧ (s.phaseSpeed : ℂ) = s.functional (h.longitudinalSource hp) := by
  obtain ⟨c, hc, χ, hχ⟩ := h.outgoing
  let v : WaveCell H :=
    PeriodicMap.ofContinuous wavePeriod_pos.ne' χ hχ.smooth.continuous hχ.periodic
  let b := (c : ℂ) • h.phaseVector hp - h.longitudinalSource hp
  have hv : IsBlochResolventSolution f D K Ω w 0 0 0 v b := by
    refine ⟨hχ.smooth, hχ.periodic, fun t ↦ (hχ.equation t).trans ?_⟩
    change realToComplex (_ + _) = b t
    rw [show b t = (c : ℂ) • realToComplex (deriv w t) - h.longitudinalSource hp t from rfl,
      h.longitudinalSource_apply hp, map_add, map_smul, map_smul, neg_smul, sub_neg_eq_add, add_comm]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hz := s.annihilates_range v b hv
  unfold b at hz
  rw [map_sub, map_smul, s.normalized, smul_eq_mul, mul_one, sub_eq_zero] at hz
  simp [phaseSpeed, ← hz, hc]

theorem phaseSpeed_pos : 0 < s.phaseSpeed := s.phaseSpeed_spec.1
end BlochPhaseSplit
end SpiralWave
