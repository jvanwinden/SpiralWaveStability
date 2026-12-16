/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Linear.FarField.BlochPhaseSpeed

@[expose] public noncomputable section

namespace SpiralWave
open Complex Filter Set
open scoped ContDiff Topology

open ComplexConjugate

/-! Reality of the Bloch equation and its normalized phase splitting. -/
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {K Ω : ℝ} {w : ℝ → H}

theorem vectorConj_baseChange (A : H →ₗ[ℝ] H) (z : ComplexState H) :
    vectorConj (A.baseChange ℂ z) = A.baseChange ℂ (vectorConj z) :=
  vectorConj_complexify A.toContinuousLinearMap z

theorem IsBlochResolventSolution.conjugate_zero {v b : WaveCell H}
    (hv : IsBlochResolventSolution f D K Ω w 0 0 0 v b) :
    IsBlochResolventSolution f D K Ω w 0 0 0 v.conjugate b.conjugate := by
  refine ⟨vectorConj.contDiff.comp hv.smooth, v.conjugate.periodic, fun t ↦ ?_⟩
  have he := congrArg vectorConj (hv.equation t)
  change _ = vectorConj (b t)
  have hc : (v.conjugate : ℝ → ComplexState H) = fun t ↦ vectorConj (v t) := rfl
  rw [hc, iteratedDeriv_two_vectorConj hv.smooth,
    deriv_vectorConj (hv.smooth.differentiable (by norm_num) t)]
  simpa only [Complex.ofReal_zero, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
    zero_add, zero_smul, add_zero, sub_zero, map_add, map_smul, vectorConj_baseChange] using he

@[simp] theorem IsStableOutgoingWaveTrain.conjugate_phaseVector
    (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D) :
    (h.phaseVector hp).conjugate = h.phaseVector hp := by
  apply PeriodicMap.ext
  intro t
  simp

theorem periodicDiffusion_conjugate (D : H →ₗ[ℝ] H) (u : WaveCell H) :
    (periodicDiffusion D u).conjugate = periodicDiffusion D u.conjugate := by
  apply PeriodicMap.ext
  intro t
  simp only [PeriodicMap.conjugate_apply, periodicDiffusion_apply, vectorConj_complexify]

namespace BlochPhaseSplit
variable {h : IsStableOutgoingWaveTrain f D K Ω w} {hp : IsSmoothParabolic f D}
variable (s : BlochPhaseSplit h hp)

/-- Conjugating the normalized solution determines both the phase coefficient
and the inverse on its complement. -/
theorem solve_conjugate (b : WaveCell H) :
    IsBlochResolventSolution f D K Ω w 0 0 0 (s.inverse b).conjugate
      (b.conjugate - conj (s.functional b) • h.phaseVector hp : WaveCell H) := by
  simpa only [PeriodicMap.conjugate_sub, PeriodicMap.conjugate_smul, h.conjugate_phaseVector hp]
    using IsBlochResolventSolution.conjugate_zero (v := s.inverse b)
      (b := b - s.functional b • h.phaseVector hp) (s.solve b)

theorem functional_conjugate (b : WaveCell H) :
    s.functional b.conjugate = conj (s.functional b) := by
  have hh := s.annihilates_range _ _ (s.solve_conjugate b)
  simpa only [map_sub, map_smul, s.normalized, smul_eq_mul, mul_one, sub_eq_zero] using hh

theorem inverse_conjugate (b : WaveCell H) : s.inverse b.conjugate = (s.inverse b).conjugate := by
  have hc : s.functional (s.inverse b).conjugate = 0 := by
    rw [s.functional_conjugate, s.complement, map_zero]
  have he := s.inverse_unique _ _ (s.solve_conjugate b) hc
  simpa only [map_sub, map_smul, s.inverse_phase, smul_zero, sub_zero] using he.symm

def longitudinalCorrector : WaveCell H := s.inverse (h.longitudinalSource hp)

theorem longitudinalCorrector_normalized : s.functional s.longitudinalCorrector = 0 :=
  s.complement _

theorem longitudinalCorrector_outgoing_equation :
    IsBlochResolventSolution f D K Ω w 0 0 0 s.longitudinalCorrector
      (fun t ↦ -(2 * K) • realToComplex (D (iteratedDeriv 2 w t)) -
        s.phaseSpeed • realToComplex (deriv w t)) := by
  have he : (h.longitudinalSource hp : ℝ → ComplexState H) =
      fun t ↦ -(2 * K) • realToComplex (D (iteratedDeriv 2 w t)) :=
    funext (h.longitudinalSource_apply hp)
  have hv := s.solve (h.longitudinalSource hp)
  rw [← s.phaseSpeed_spec.2, he] at hv
  simpa only [Pi.sub_def, Pi.smul_def, h.phaseVector_apply hp,
    RCLike.real_smul_eq_coe_smul (K := ℂ)] using! hv

theorem longitudinalCorrector_conjugate :
    s.longitudinalCorrector.conjugate = s.longitudinalCorrector := by
  rw [longitudinalCorrector, ← s.inverse_conjugate]
  congr 1
  apply PeriodicMap.ext
  intro t
  rw [PeriodicMap.conjugate_apply, h.longitudinalSource_apply hp, map_smul, vectorConj_realToComplex]

def longitudinalCorrectorDerivative : WaveCell H :=
  PeriodicMap.ofContinuous wavePeriod_pos.ne' (deriv s.longitudinalCorrector)
    (s.longitudinalCorrector_outgoing_equation.smooth.continuous_deriv (by norm_num))
    (periodic_deriv s.longitudinalCorrector.periodic)

theorem longitudinalCorrectorDerivative_conjugate :
    s.longitudinalCorrectorDerivative.conjugate = s.longitudinalCorrectorDerivative := by
  have hf : (fun t ↦ vectorConj (s.longitudinalCorrector t)) = s.longitudinalCorrector := by
    funext t
    exact congrArg (fun v : WaveCell H ↦ v t) s.longitudinalCorrector_conjugate
  apply PeriodicMap.ext
  intro t
  change vectorConj (deriv s.longitudinalCorrector t) = deriv s.longitudinalCorrector t
  rw [← deriv_vectorConj (s.longitudinalCorrector_outgoing_equation.smooth.differentiable (by norm_num) t), hf]

def longitudinalDiffusionSource : WaveCell H :=
  periodicDiffusion D (h.phaseVector hp) + (2 * K : ℂ) • periodicDiffusion D s.longitudinalCorrectorDerivative

theorem longitudinalDiffusionSource_conjugate :
    s.longitudinalDiffusionSource.conjugate = s.longitudinalDiffusionSource := by
  simp only [longitudinalDiffusionSource, PeriodicMap.conjugate_add, PeriodicMap.conjugate_smul,
    periodicDiffusion_conjugate, h.conjugate_phaseVector hp, s.longitudinalCorrectorDerivative_conjugate,
    map_mul, map_ofNat, Complex.conj_ofReal]

/-- A real forcing has a real phase component. -/
theorem real_functional {v : WaveCell H} (hv : v.conjugate = v) :
    ((s.functional v).re : ℂ) = s.functional v := by
  have he := s.functional_conjugate v
  rw [hv] at he
  exact Complex.ext rfl (by simpa using (Complex.conj_eq_iff_im.mp he.symm).symm)

def transverseDiffusion : ℝ := (s.functional (periodicDiffusion D (h.phaseVector hp))).re

theorem transverseDiffusion_coe :
    (s.transverseDiffusion : ℂ) = s.functional (periodicDiffusion D (h.phaseVector hp)) :=
  s.real_functional (by rw [periodicDiffusion_conjugate, h.conjugate_phaseVector hp])

def longitudinalDiffusion : ℝ := (s.functional s.longitudinalDiffusionSource).re

theorem longitudinalDiffusion_coe :
    (s.longitudinalDiffusion : ℂ) = s.functional s.longitudinalDiffusionSource :=
  s.real_functional s.longitudinalDiffusionSource_conjugate

def transverseCorrector : WaveCell H := s.inverse (periodicDiffusion D (h.phaseVector hp))

theorem transverseCorrector_solution :
    IsBlochResolventSolution f D K Ω w 0 0 0 s.transverseCorrector
      (periodicDiffusion D (h.phaseVector hp) - (s.transverseDiffusion : ℂ) • h.phaseVector hp) := by
  rw [s.transverseDiffusion_coe]
  exact s.solve _

theorem transverseCorrector_conjugate
    : s.transverseCorrector.conjugate = s.transverseCorrector := by
  have hc : (periodicDiffusion D (h.phaseVector hp)).conjugate = periodicDiffusion D (h.phaseVector hp) := by
    rw [periodicDiffusion_conjugate, h.conjugate_phaseVector hp]
  rw [transverseCorrector, ← s.inverse_conjugate, hc]

def longitudinalSecondCorrector : WaveCell H :=
  s.inverse (s.longitudinalDiffusionSource + (s.phaseSpeed : ℂ) • s.longitudinalCorrector)

theorem longitudinalSecondCorrector_solution :
    IsBlochResolventSolution f D K Ω w 0 0 0 s.longitudinalSecondCorrector
      (s.longitudinalDiffusionSource + (s.phaseSpeed : ℂ) • s.longitudinalCorrector -
        (s.longitudinalDiffusion : ℂ) • h.phaseVector hp) := by
  have hh := s.solve (s.longitudinalDiffusionSource + (s.phaseSpeed : ℂ) • s.longitudinalCorrector)
  simpa only [map_add, map_smul, s.longitudinalCorrector_normalized, smul_zero, add_zero,
    s.longitudinalDiffusion_coe, longitudinalSecondCorrector] using! hh

theorem longitudinalSecondCorrector_conjugate :
    s.longitudinalSecondCorrector.conjugate = s.longitudinalSecondCorrector := by
  rw [longitudinalSecondCorrector, ← s.inverse_conjugate]
  simp only [PeriodicMap.conjugate_add, PeriodicMap.conjugate_smul,
    s.longitudinalDiffusionSource_conjugate, Complex.conj_ofReal, s.longitudinalCorrector_conjugate]
end BlochPhaseSplit

variable {h : IsStableOutgoingWaveTrain f D K Ω w} {hp : IsSmoothParabolic f D}

namespace BlochPhaseSplit
variable (s : BlochPhaseSplit h hp)

theorem source_branch_diffusive_bound (ψ : ℂ × ℂ → WaveCell H × ℂ)
    (h0 : ψ 0 = (h.phaseSource hp, 0))
    (he : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ),
      h.blochPolynomial hp z.1 z.2 (ψ z).2 (ψ z).1 = 0 ∧ s.sourceNormalization (ψ z).1 = 1) :
    ∃ d > 0, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), (ψ (z.1, z.2)).2.re ≤ -d * (z.1 ^ 2 + z.2 ^ 2) := by
  obtain ⟨d, hd, hb⟩ := h.diffusive_bloch_bound hp
  refine ⟨d, hd, ?_⟩
  have hc : Continuous (fun z : ℝ × ℝ ↦ ((z.1 : ℂ), (z.2 : ℂ))) := by fun_prop
  have ht : Tendsto (fun z : ℝ × ℝ ↦ ((z.1 : ℂ), (z.2 : ℂ))) (𝓝 0) (𝓝 0) := by
    simpa only [Prod.fst_zero, Prod.snd_zero, Complex.ofReal_zero, Prod.mk_zero_zero] using hc.tendsto 0
  have hK : 0 < |K| / 2 := div_pos (abs_pos.mpr h.wavenumber) (by norm_num)
  have hi : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), |z.1| ≤ |K| / 2 :=
    continuous_fst.abs.continuousAt (ge_mem_nhds (by simpa using hK))
  filter_upwards [ht.eventually he, hi] with z hz hξ
  by_cases hz0 : z = 0
  · subst z
    simp only [Prod.fst_zero, Prod.snd_zero, Complex.ofReal_zero, Prod.mk_zero_zero, h0,
      Complex.zero_re, zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero, le_refl]
  · have hf : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
      by_contra! hh
      exact hz0 (Prod.ext hh.1 hh.2)
    let u := (ψ ((z.1 : ℂ), (z.2 : ℂ))).1
    let v := PeriodicMap.secondInverse wavePeriod_pos u
    have hv : IsBlochResolventSolution f D K Ω w z.1 z.2 (ψ (z.1, z.2)).2 v 0 := by
      apply (h.blochPolynomial_iff hp z.1 z.2 _ u 0).mpr
      simpa only [map_zero] using hz.1
    have hn : (v : ℝ → ComplexState H) ≠ 0 := by
      intro heq
      have hv0 : v = 0 := PeriodicMap.ext (fun t ↦ congrFun heq t)
      have hnorm : s.functional v = 1 := hz.2
      rw [hv0, map_zero] at hnorm
      exact zero_ne_one hnorm
    exact (hb z.1 z.2 _ v hξ hf hv hn).le

/-- The same normalized equation recovers the eigenvector and eigenvalue variations. -/
theorem variation {v b : WaveCell H} {c : ℂ} (hn : s.sourceNormalization v = 0)
    (he : h.blochRegularized hp v = b + c • h.blochMass hp (h.phaseSource hp)) :
    PeriodicMap.secondInverse wavePeriod_pos v = s.inverse (h.blochDenormalizer hp b) ∧
      c = -s.functional (h.blochDenormalizer hp b) := by
  let B := h.blochDenormalizer hp b
  have hv : IsBlochResolventSolution f D K Ω w 0 0 0 (PeriodicMap.secondInverse wavePeriod_pos v)
      (B + c • h.phaseVector hp : WaveCell H) := by
    apply (h.blochRegularized_iff hp v _).mpr
    rw [he, map_add, map_smul, h.blochNormalizer_denormalizer hp]
    simp only [IsStableOutgoingWaveTrain.blochMass, ContinuousLinearMap.comp_apply,
      h.secondInverse_phaseSource hp]
  have hc := s.annihilates_range _ _ hv
  rw [map_add, map_smul, s.normalized, smul_eq_mul, mul_one] at hc
  refine ⟨?_, eq_neg_of_add_eq_zero_right hc⟩
  simpa only [map_add, map_smul, s.inverse_phase, smul_zero, add_zero] using!
    s.inverse_unique _ _ hv hn

/-- Recover both variations of a normalized eigenpair along a frequency line.
Here `J` and `q` are the linear coefficient and the weight of the diffusion term. -/
theorem line_variations (J : WaveCell H →L[ℂ] WaveCell H) (q : ℂ)
    {u : ℂ → WaveCell H} {μ : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hm : AnalyticAt ℂ μ 0)
    (hu0 : u 0 = h.phaseSource hp) (hm0 : μ 0 = 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℂ), h.blochRegularized hp (u t) + t • J (u t) -
      t ^ 2 • (q • h.blochQuadratic hp) (u t) - μ t • h.blochMass hp (u t) = 0 ∧
      s.sourceNormalization (u t) = 1) :
    let b := h.blochDenormalizer hp (J (h.phaseSource hp))
    let v := fun t ↦ PeriodicMap.secondInverse wavePeriod_pos (u t)
    let B := q • periodicDiffusion D (h.phaseVector hp) + deriv μ 0 • deriv v 0 -
      h.blochDenormalizer hp (J (deriv u 0))
    deriv v 0 = -s.inverse b ∧ deriv μ 0 = s.functional b ∧
      deriv (deriv v) 0 = (2 : ℂ) • s.inverse B ∧ deriv (deriv μ) 0 = -2 * s.functional B := by
  intro b v B
  have hn : (fun t ↦ s.sourceNormalization (u t)) =ᶠ[𝓝 0] fun _ ↦ (1 : ℂ) :=
    he.mono fun _ ht ↦ ht.2
  have hn₁ : s.sourceNormalization (deriv u 0) = 0 := by
    have hh := (s.sourceNormalization.hasFDerivAt.comp_hasDerivAt 0 hu.differentiableAt.hasDerivAt).deriv
    rw [← hh]
    exact hn.deriv_eq.trans (deriv_const _ _)
  have hn₂ : s.sourceNormalization (deriv (deriv u) 0) = 0 := by
    have hh := hn.deriv.deriv_eq
    rw [analytic_second_deriv_clm hu s.sourceNormalization] at hh
    simpa using hh
  have h₁ := eigenBranch_first_variation _ J _ _ hu.differentiableAt.hasDerivAt
    hm.differentiableAt.hasDerivAt hu0 hm0 (he.mono fun _ ht ↦ ht.1)
  have h₂ := eigenBranch_second_variation _ J _ _ hu hm hm0 (he.mono fun _ ht ↦ ht.1)
  rw [hu0] at h₂
  have hv : deriv v 0 = PeriodicMap.secondInverse wavePeriod_pos (deriv u 0) :=
    ((PeriodicMap.secondInverse (𝕜 := ℂ) (E := ComplexState H) wavePeriod_pos).hasFDerivAt.comp_hasDerivAt
      0 hu.differentiableAt.hasDerivAt).deriv
  obtain ⟨hv₁, hm₁⟩ := s.variation hn₁ (b := -J (h.phaseSource hp)) (c := deriv μ 0)
    (eq_neg_add_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_zero.mp h₁)))
  let R := (q • h.blochQuadratic hp) (h.phaseSource hp) + deriv μ 0 • h.blochMass hp (deriv u 0) -
    J (deriv u 0)
  have hR : h.blochDenormalizer hp R = B := by
    unfold R B
    rw [hv, map_sub, map_add, _root_.smul_apply, map_smul, map_smul]
    simp only [IsStableOutgoingWaveTrain.blochQuadratic, IsStableOutgoingWaveTrain.blochMass,
      ContinuousLinearMap.comp_apply, h.blochDenormalizer_normalizer hp, h.secondInverse_phaseSource hp]
    rfl
  obtain ⟨hv₂, hm₂⟩ := s.variation hn₂ (b := (2 : ℂ) • R) (c := deriv (deriv μ) 0) (by
    rw [eq_sub_iff_add_eq.mpr h₂]
    unfold R
    module)
  rw [map_neg, map_neg] at hv₁
  rw [map_neg, map_neg, neg_neg] at hm₁
  refine ⟨hv.trans hv₁, hm₁, ?_, ?_⟩
  · unfold v
    rw [analytic_second_deriv_clm hu (PeriodicMap.secondInverse wavePeriod_pos), hv₂, map_smul,
      hR, map_smul]
  · rw [hm₂, map_smul, hR, map_smul, smul_eq_mul, neg_mul]

/-- Along a line the quadratic forcing separates into its two diagonal terms. -/
theorem branch_variations (ψ : ℂ × ℂ → WaveCell H × ℂ)
    (ha : AnalyticAt ℂ ψ 0) (h0 : ψ 0 = (h.phaseSource hp, 0))
    (he : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ),
      h.blochPolynomial hp z.1 z.2 (ψ z).2 (ψ z).1 = 0 ∧ s.sourceNormalization (ψ z).1 = 1)
    (z : ℂ × ℂ) :
    let V := fun t : ℂ ↦ PeriodicMap.secondInverse wavePeriod_pos (ψ (t • z)).1
    let μ := fun t : ℂ ↦ (ψ (t • z)).2
    deriv V 0 = (I * z.1) • s.longitudinalCorrector ∧
      deriv μ 0 = -I * s.phaseSpeed * z.1 ∧
      deriv (deriv V) 0 = (2 * z.1 ^ 2) • s.longitudinalSecondCorrector +
        (2 * z.2 ^ 2) • s.transverseCorrector ∧
      deriv (deriv μ) 0 = -2 * (z.1 ^ 2 * s.longitudinalDiffusion + z.2 ^ 2 * s.transverseDiffusion) := by
  intro V μ
  let u := fun t : ℂ ↦ (ψ (t • z)).1
  have hx := analytic_complex_line ha z
  have hau : AnalyticAt ℂ u 0 := hx.contDiffAt.fst.analyticAt
  have ht : Tendsto (fun t : ℂ ↦ t • z) (𝓝 0) (𝓝 0) := by
    exact (show Continuous (fun t : ℂ ↦ t • z) by fun_prop).tendsto' 0 _ (zero_smul _ _)
  have hX := s.line_variations (z.1 • h.blochLinear hp) (z.1 ^ 2 + z.2 ^ 2) (μ := μ)
    hau hx.contDiffAt.snd.analyticAt (by simp [u, h0]) (by simp [μ, h0]) (by
      filter_upwards [ht.eventually he] with t heq
      change h.blochPolynomial hp (t * z.1) (t * z.2) _ _ = 0 ∧ _ at heq
      simpa only [IsStableOutgoingWaveTrain.blochPolynomial,
        _root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, smul_smul,
        mul_pow, mul_add, u, μ] using heq)
  have hV : deriv V 0 = (I * z.1) • s.longitudinalCorrector := by
    rw [hX.1, _root_.smul_apply, map_smul, map_smul, longitudinalCorrector,
      IsStableOutgoingWaveTrain.longitudinalSource, map_smul, mul_comm I, mul_smul,
      smul_smul I, I_mul_I, neg_one_smul, smul_neg]
  have hμ : deriv μ 0 = -I * s.phaseSpeed * z.1 := by
    rw [hX.2.1, _root_.smul_apply, map_smul, map_smul, s.phaseSpeed_spec.2,
      IsStableOutgoingWaveTrain.longitudinalSource, map_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc (-I), neg_mul, I_mul_I, neg_neg, one_mul, mul_comm]
  have hv : PeriodicMap.secondInverse wavePeriod_pos (deriv u 0) = (I * z.1) • s.longitudinalCorrector :=
    (((PeriodicMap.secondInverse (𝕜 := ℂ) (E := ComplexState H) wavePeriod_pos).hasFDerivAt.comp_hasDerivAt
      0 hau.differentiableAt.hasDerivAt).deriv).symm.trans hV
  have hd : PeriodicMap.secondInverseDerivative wavePeriod_pos (deriv u 0) =
      (I * z.1) • s.longitudinalCorrectorDerivative := by
    apply PeriodicMap.ext
    intro x
    rw [← (PeriodicMap.hasDerivAt_secondInverse wavePeriod_pos (deriv u 0) x).deriv, hv]
    exact deriv_const_smul (I * z.1)
      (s.longitudinalCorrector_outgoing_equation.smooth.differentiable (by norm_num) x)
  have hB : (z.1 ^ 2 + z.2 ^ 2) • periodicDiffusion D (h.phaseVector hp) +
      deriv μ 0 • deriv V 0 - h.blochDenormalizer hp ((z.1 • h.blochLinear hp) (deriv u 0)) =
      z.1 ^ 2 • (s.longitudinalDiffusionSource + (s.phaseSpeed : ℂ) • s.longitudinalCorrector) +
      z.2 ^ 2 • periodicDiffusion D (h.phaseVector hp) := by
    rw [hμ, hV, _root_.smul_apply, map_smul, h.denormalized_blochLinear hp, hd, map_smul,
      smul_smul (2 * _ * I), ← mul_assoc _ I, mul_assoc (2 * (K : ℂ)), I_mul_I,
      smul_smul (-I * _ * _), ← mul_assoc _ I, mul_right_comm _ z.1 I,
      mul_right_comm (-I), neg_mul, I_mul_I]
    unfold longitudinalDiffusionSource
    module
  refine ⟨hV, hμ, hX.2.2.1.trans ?_, hX.2.2.2.trans ?_⟩
  · rw [hB, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul]
    rfl
  · rw [hB, map_add, map_smul, map_smul, map_add, map_smul,
      s.longitudinalCorrector_normalized, smul_zero, add_zero,
      s.longitudinalDiffusion_coe, s.transverseDiffusion_coe]
    rfl

theorem diffusion_positive : 0 < s.longitudinalDiffusion ∧ 0 < s.transverseDiffusion := by
  obtain ⟨ψ, ha, h0, he⟩ := s.exists_analytic_source_branch
  have h₂ (z : ℂ × ℂ) := (s.branch_variations ψ ha h0 he z).2.2.2
  obtain ⟨d, hd, hb⟩ := s.source_branch_diffusive_bound ψ h0 he
  have pos {μ : ℂ → ℂ} {a : ℝ} (hm : AnalyticAt ℂ μ 0) (hm0 : μ 0 = 0)
      (hm₂ : deriv (deriv μ) 0 = -2 * a)
      (hle : ∀ᶠ t : ℝ in 𝓝 0, (μ t).re ≤ -d * t ^ 2) : 0 < a := by
    have hc : AnalyticAt ℝ (fun t : ℝ ↦ μ t) 0 := by
      apply AnalyticAt.comp (f := Complex.ofRealCLM) _ (Complex.ofRealCLM.analyticAt _)
      simpa using hm.restrictScalars (𝕜 := ℝ)
    have hh := second_derivative_le_of_quadratic_upper_bound
      (Complex.reCLM.contDiff.contDiffAt.comp 0 hc.contDiffAt) (by simp [hm0]) hle
    rw [Function.comp_def, analytic_second_deriv_clm hc Complex.reCLM, second_real_line hm, hm₂] at hh
    simp at hh
    linarith
  constructor
  · refine pos (μ := fun t ↦ (ψ (t, 0)).2) ?_ (congrArg Prod.snd h0) ?_ ?_
    · exact (ha.comp (f := fun t : ℂ ↦ (t, 0)) (x := 0)
        ((ContinuousLinearMap.inl ℂ ℂ ℂ).analyticAt 0)).contDiffAt.snd.analyticAt
    · simpa [Prod.smul_mk] using h₂ (1, 0)
    · have ht : Tendsto (fun t : ℝ ↦ (t, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
        (ContinuousLinearMap.inl ℝ ℝ ℝ).continuous.tendsto 0
      simpa using ht.eventually hb
  · refine pos (μ := fun t ↦ (ψ (0, t)).2) ?_ (congrArg Prod.snd h0) ?_ ?_
    · exact (ha.comp (f := fun t : ℂ ↦ (0, t)) (x := 0)
        ((ContinuousLinearMap.inr ℂ ℂ ℂ).analyticAt 0)).contDiffAt.snd.analyticAt
    · simpa [Prod.smul_mk] using h₂ (0, 1)
    · have ht : Tendsto (fun t : ℝ ↦ ((0 : ℝ), t)) (𝓝 0) (𝓝 0) :=
        (ContinuousLinearMap.inr ℝ ℝ ℝ).continuous.tendsto 0
      simpa using ht.eventually hb

theorem longitudinalDiffusion_pos : 0 < s.longitudinalDiffusion := s.diffusion_positive.1

theorem transverseDiffusion_pos : 0 < s.transverseDiffusion := s.diffusion_positive.2
end BlochPhaseSplit
end SpiralWave
