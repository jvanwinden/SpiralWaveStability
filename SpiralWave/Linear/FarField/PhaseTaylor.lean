/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Linear.FarField.PhaseBand
public import SpiralWave.Linear.FarField.QuadraticPhaseReconstruction
public import SpiralWave.General.Fourier.WindowApproximation

@[expose] public noncomputable section

namespace SpiralWave
open BUC Complex Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform RealInnerProductSpace Topology

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

section
variable {K Ω : ℝ} {w : ℝ → H} {f : H → H} {D : H →ₗ[ℝ] H}
  {h : IsStableOutgoingWaveTrain f D K Ω w} {hp : IsSmoothParabolic f D} {b : ℝ^2}

namespace BlochPhaseSplit
variable (s : BlochPhaseSplit h hp)

def drift : ℝ^2 := !₂[s.phaseSpeed - Ω / K, 0]

structure PhaseGerm where
  V : ℂ × ℂ → WaveCell H
  analytic : AnalyticAt ℂ V 0
  phase : V 0 = h.phaseVector hp
  first : ∀ z, fderiv ℂ V 0 z = (I * z.1) • s.longitudinalCorrector
  second : ∀ z, fderiv ℂ (fderiv ℂ V) 0 z z =
    (2 * z.1 ^ 2) • s.longitudinalSecondCorrector + (2 * z.2 ^ 2) • s.transverseCorrector

theorem exists_germ :
    ∃ (g : s.PhaseGerm) (φ : ℝ^2 → ℂ) (d : ℝ), 0 < d ∧ φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℝ^2), ContDiffAt ℝ ∞ φ z ∧ (φ z).re ≤ -d * ‖z‖ ^ 2 ∧
        ∃ μ, IsBlochResolventSolution f D K Ω w (radians z 0) (radians z 1) μ (g.V (frequency z)) 0 ∧
          movingRate K Ω (radians z) μ = phaseRate φ s.drift z := by
  obtain ⟨ψ, ha, h0, he⟩ := s.exists_analytic_source_branch
  let V := fun z ↦ PeriodicMap.secondInverse wavePeriod_pos (ψ z).1
  have haV : AnalyticAt ℂ V 0 :=
    ((PeriodicMap.secondInverse (𝕜 := ℂ) (E := ComplexState H) wavePeriod_pos).contDiff.contDiffAt.comp
      0 ha.contDiffAt.fst).analyticAt
  have hV0 : V 0 = h.phaseVector hp := by
    unfold V
    rw [h0]
    exact h.secondInverse_phaseSource hp
  have hv := s.branch_variations ψ ha h0 he
  let g : s.PhaseGerm := {
    V := V
    analytic := haV
    phase := hV0
    first := fun z ↦ (analytic_hasDerivAt_line haV z).deriv.symm.trans (hv z).1
    second := fun z ↦ (analytic_second_deriv_line haV z).symm.trans (hv z).2.2.1 }
  let μ := fun z ↦ (ψ z).2
  let ν := fun z : ℂ × ℂ ↦ μ z + I * s.phaseSpeed * z.1
  have haμ : AnalyticAt ℂ μ 0 := ha.contDiffAt.snd.analyticAt
  have haν : AnalyticAt ℂ ν 0 := by
    apply ContDiffAt.analyticAt
    exact haμ.contDiffAt.add (by fun_prop)
  have hdν : fderiv ℂ ν 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    let L := (I * s.phaseSpeed) • (ContinuousLinearMap.fst ℂ ℂ ℂ)
    change fderiv ℂ (fun z ↦ μ z + L z) 0 z = 0
    have hdμ := (analytic_hasDerivAt_line haμ z).deriv.symm.trans (hv z).2.1
    rw [fderiv_fun_add haμ.differentiableAt L.differentiableAt, L.fderiv, _root_.add_apply, hdμ]
    change -I * s.phaseSpeed * z.1 + I * s.phaseSpeed * z.1 = 0
    ring
  obtain ⟨d, hd, hb⟩ := s.source_branch_diffusive_bound ψ h0 he
  refine ⟨g, ν ∘ frequency, d * (2 * Real.pi) ^ 2, by positivity, ?_, ?_, ?_⟩
  · simp [ν, μ, h0]
  · have hh := (haν.differentiableAt.hasFDerivAt.restrictScalars ℝ)
    rw [hdν, ← map_zero frequency] at hh
    exact (hh.comp 0 frequency.hasFDerivAt).fderiv
  let r (z : ℝ^2) := (radians z 0, radians z 1)
  have hr : Tendsto r (𝓝 0) (𝓝 0) := by
    have hc : Continuous r := by unfold r radians; fun_prop
    exact hc.tendsto' 0 0 (by ext <;> simp [r, radians])
  have hf : Tendsto frequency (𝓝 0) (𝓝 0) := frequency.continuous.tendsto' 0 _ (map_zero _)
  filter_upwards [hf.eventually he, hr.eventually hb, hf.eventually haν.eventually_analyticAt]
    with z hz hz' haz
  refine ⟨(haz.contDiffAt.restrict_scalars ℝ).comp z frequency.contDiff.contDiffAt,
    ?_, μ (frequency z), ?_, ?_⟩
  · simp only [r] at hz'
    simpa [Function.comp_def, ν, μ, frequency_apply, neg_mul, mul_assoc, ← radians_sq] using hz'
  · rw [frequency_apply] at hz ⊢
    apply (h.blochPolynomial_iff hp _ _ _ _ 0).mpr
    simpa only [map_zero] using hz.1
  · simp [movingRate, phaseRate, ν, frequency_apply, drift, PiLp.inner_apply, Fin.sum_univ_two]
    ring

omit [FiniteDimensional ℝ H] in
private theorem response_cutoff (L : CellFunctional (ComplexState H)) {v : WaveCell H}
    (hv : ‖1 - cellMean L v‖ < 1) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ‖1 - cellMean L (r • v)‖ < 1 := by
  have he : cellMean L (r • v) = r • cellMean L v := by
    unfold cellMean
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro t _
    exact ((L _).restrictScalars ℝ).map_smul r (v _)
  rw [he, show 1 - r • cellMean L v = (1 - r) • (1 : ℂ) + r • (1 - cellMean L v) by module]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul, norm_one, norm_smul, Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg (sub_nonneg.mpr hr')]
  nlinarith

theorem exists_band :
    ∃ (a : PhaseBand h hp s.drift) (g : s.PhaseGerm), a.B =ᶠ[𝓝 0] g.V ∘ frequency := by
  obtain ⟨g, φ, d, hd, h0, hφ, hnear⟩ := s.exists_germ
  obtain ⟨L, hl⟩ := exists_cellFunctional s.phaseVector_ne_zero
  let V := g.V ∘ frequency
  have hv : V 0 = h.phaseVector hp := by simp [V, g.phase]
  have hc : ∀ᶠ z in 𝓝 (0 : ℝ^2), ContDiffAt ℝ ∞ V z := by
    have ht := frequency.continuous.tendsto' 0 _ (map_zero _)
    filter_upwards [ht.eventually g.analytic.eventually_analyticAt] with z hz
    exact (hz.contDiffAt.restrict_scalars ℝ).comp z frequency.contDiff.contDiffAt
  have hr : ∀ᶠ z in 𝓝 (0 : ℝ^2), ‖1 - cellMean L (exp (φ z) • V z)‖ < 1 := by
    have hcont := (continuous_cellMean L).continuousAt.comp
      (hnear.self_of_nhds.1.continuousAt.cexp.smul hc.self_of_nhds.continuousAt)
    exact (continuousAt_const.sub hcont).norm.eventually
      (gt_mem_nhds (by simp [h0, hv, hl]))
  have hf : ∀ᶠ z in 𝓝 (0 : ℝ^2), |radians z 0| < |K| / 2 := by
    have hcont : Continuous (fun z ↦ |radians z 0|) := by unfold radians; fun_prop
    exact (hcont.tendsto 0).eventually (gt_mem_nhds (by
      simpa [radians] using half_pos (abs_pos.mpr h.wavenumber)))
  obtain ⟨r, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hc.and (hr.and (hf.and hnear)))
  let χ : ContDiffBump (0 : ℝ^2) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let η : ContDiffBump (0 : ℝ^2) := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  have hχ : tsupport χ ⊆ Metric.ball 0 r := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by dsimp only [χ]; linarith)
  have hη : tsupport η ⊆ Metric.ball 0 r := by
    rw [η.tsupport_eq]
    exact Metric.closedBall_subset_ball (by dsimp only [η]; linarith)
  let B (z) := χ z • V z
  let Φ (z) := η z • φ z
  have hb : tsupport B ⊆ tsupport χ := tsupport_smul_subset_left _ _
  have he : Φ =ᶠ[𝓝 0] φ := cutoff_smul_eq_near_zero η.eventuallyEq_one
  have he' : B =ᶠ[𝓝 0] V := cutoff_smul_eq_near_zero (F := V) χ.eventuallyEq_one
  have heq (z) (hz : z ∈ tsupport B) : Φ z = φ z := by
    have hh := hb hz
    rw [χ.tsupport_eq] at hh
    unfold Φ
    rw [η.one_of_mem_closedBall hh, one_smul]
  have hs : DiffusiveSymbol Φ B d 0 := by
    refine ⟨hd, contDiff_cutoff_smul η.contDiff (fun z hz ↦ (hball z (hη hz)).2.2.2.1),
      he.fderiv_eq.trans hφ, contDiff_cutoff_smul χ.contDiff (fun z hz ↦ (hball z (hχ hz)).1),
      χ.hasCompactSupport.smul_right, fun z hz ↦ ?_, VanishesTo.zero _⟩
    rw [heq z hz]
    exact (hball z (hχ (hb hz))).2.2.2.2.1
  refine ⟨⟨Φ, B, d, hs, L, he.self_of_nhds.trans h0, he'.self_of_nhds.trans hv, hl,
    fun z hz ↦ (hball z (hχ (hb (subset_tsupport _ hz)))).2.2.1, ?_, ?_⟩, g, he'⟩
  · intro z hz
    have hh := subset_tsupport _ hz
    have hp : 0 < χ z := by
      apply lt_of_le_of_ne χ.nonneg
      intro he
      exact hz (by simp [B, ← he])
    simp only [transported, zero_smul, neg_zero, carrier, inner_zero_right, ofReal_zero, mul_zero,
      exp_zero, one_smul, damped, diffusionScale_zero, one_pow, ofReal_one, one_mul, heq z hh, B]
    rw [smul_comm]
    exact response_cutoff L (hball z (hχ (hb hh))).2.1 hp χ.le_one
  intro z hz
  have hh := subset_tsupport _ hz
  obtain ⟨μ, hμ, hrate⟩ := (hball z (hχ (hb hh))).2.2.2.2.2
  refine ⟨μ, ?_, ?_⟩
  · simpa only [smul_zero, Complex.coe_smul] using! hμ.smul (χ z)
  · rw [hrate, phaseRate, phaseRate, heq z hh]
end BlochPhaseSplit
end

section
variable {K Ω : ℝ} {w : ℝ → H} {f : H → H} {D : H →ₗ[ℝ] H}
  {h : IsStableOutgoingWaveTrain f D K Ω w} {hp : IsSmoothParabolic f D} {b : ℝ^2}
  {R : ℝ} {k : ℕ} {S : Submodule ℂ C(Window R, WaveCell H)}

/-- On each window one profile approximates the whole output with error of order
`(1 + t)^(-k/2)`. The input may grow polynomially about the incoming point. -/
def LocalPhaseBound (K : ℝ) (S : Submodule ℂ C(Window R, WaveCell H)) (k m : ℕ)
    (b : ℝ^2) (ε t : ℝ) (A : PlanarOperator H) (C : ℝ) :=
  ∀ δ ∈ Icc 0 ε, δ ≤ (diffusionScale t)⁻¹ → ∀ u : BUC (ℝ^2) (ComplexState H), ∀ x r, 0 ≤ r →
    (∀ y, ‖u y‖ ≤ r * (1 + δ * dist y (x - t • b)) ^ m) → ∃ v ∈ S, ∀ y : Window R,
      ‖A u (x + y.val) - v y (K * (x + y.val) 0)‖ * diffusionScale t ^ k ≤ C * r

variable {m : ℕ} {ε : ℝ}

omit [FiniteDimensional ℝ H] in
theorem LocalPhaseBound.comp {A B : PlanarOperator H} {t s C D M : ℝ}
    (ha : LocalPhaseBound K S k m b ε t A C) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hle : s ≤ 1 + t) (hm : 0 ≤ M)
    (hb : ∀ δ ∈ Icc 0 ε, Moment B m δ (s • b) M) (hd : C * (M * 2 ^ k) ≤ D) :
    LocalPhaseBound K S k m b ε (t + s) (A.comp B) D := by
  intro δ hδ hδ' u x r hr hu
  have ht' := one_le_diffusionScale ht
  have hq : diffusionScale (t + s) ≤ diffusionScale t * 2 := by
    nlinarith [diffusionScale_sq (show 0 ≤ t + s by positivity), diffusionScale_sq ht]
  have hδt := hδ'.trans (inv_anti₀ (zero_lt_one.trans_le ht')
    (show diffusionScale t ≤ diffusionScale (t + s) by unfold diffusionScale; gcongr; linarith))
  rw [add_smul] at hu
  obtain ⟨v, hv, hh⟩ := ha δ hδ hδt (B u) x _ (mul_nonneg hm hr)
    ((hb δ hδ).envelope hδ.1 hr hu)
  refine ⟨v, hv, fun y ↦ ?_⟩
  have ht₀ := one_le_diffusionScale (add_nonneg ht hs)
  rw [ContinuousLinearMap.comp_apply]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq k) (norm_nonneg _)).trans
  rw [mul_pow, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (hh y) (by positivity : 0 ≤ (2 : ℝ) ^ k)).trans
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_right hd hr)

namespace PhaseBand
variable (a : PhaseBand h hp b)

theorem local_projected (hs : IsClosed (S : Set C(Window R, WaveCell H)))
    (hj : VanishesModulo S k (windowAmplitude R a.B)) (m : ℕ) (ε : ℝ) :
    ∃ C > 0, ∀ t ≥ 0, LocalPhaseBound K S k m b ε t ((h.moving hp t).comp a.project) C := by
  obtain ⟨C, hC, hc⟩ := (a.symbol.window R).approximate b S hs hj m
  let L := measurePhase K a.L
  refine ⟨C * (‖a.L‖ + 1), by positivity, fun t ht δ hδ hδ' u x r hr hu ↦ ?_⟩
  have hu' := (measurePhase_moment K a.L m δ).envelope (c := t • b) (x := x)
    (u := u) hδ.1 hr (by simpa only [add_zero] using hu)
  obtain ⟨v, hv, hh⟩ := hc t ht δ ⟨hδ.1, hδ'⟩ (L u) x _ (mul_nonneg (norm_nonneg _) hr) hu'
  refine ⟨v, hv, fun y ↦ ?_⟩
  let T : C(Window R, WaveCell H) →L[ℂ] ComplexState H :=
    (PeriodicMap.evaluation (𝕜 := ℂ) (E := ComplexState H) (P := 2 * Real.pi)
      (K * (x + y.val) 0)).comp (ContinuousMap.evalCLM ℂ y)
  let W := phaseConvolution a.φ (windowAmplitude R a.B) b t (L u) x
  have he : T W = h.moving hp t (a.project u) (x + y.val) := by
    have he := (a.symbol.window R).convolution_map b (ContinuousMap.evalCLM ℂ y)
      (A := a.B) y.val (fun z ↦ windowWave_frequency z (a.B z) y) ht (L u) x
    rw [show h.moving hp t (a.project u) =
      (h.moving hp t).comp (a.symbol.output K b le_rfl) (L u) from rfl, a.moving_output ht]
    erw [a.symbol.output_eq]
    exact congrArg (fun v : WaveCell H ↦ v (K * (x + y.val) 0)) he
  have ht' := one_le_diffusionScale ht
  rw [ContinuousLinearMap.comp_apply, ← he]
  change ‖T W - T v‖ * _ ≤ _
  rw [← T.map_sub W v]
  have hw : ‖T (W - v)‖ ≤ ‖W - v‖ :=
    (((W - v) y).norm_apply_le _).trans ((W - v).norm_coe_le_norm y)
  apply (mul_le_mul_of_nonneg_right (hw.trans hh) (by positivity : 0 ≤ diffusionScale t ^ k)).trans
  rw [mul_right_comm, div_mul_cancel₀ _ (by positivity : diffusionScale t ^ k ≠ 0), mul_assoc]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

theorem local_bound (hs : IsClosed (S : Set C(Window R, WaveCell H)))
    (hj : VanishesModulo S k (windowAmplitude R a.B)) (m : ℕ) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ C > 0, ∀ t ≥ 0, LocalPhaseBound K S k m b ε t (h.moving hp t) C := by
  obtain ⟨N, hN, hn⟩ := a.small_power (by positivity : 0 ≤ (2 : ℝ) ^ m * 2 ^ k)
  obtain ⟨D, hD, hd⟩ := a.remainder_moment (m + 1) N
  obtain ⟨ε, hε, he⟩ := hd.contracts hD (by positivity) hn
  refine ⟨min ε 1, ⟨by positivity, min_le_right _ _⟩, ?_⟩
  apply a.iterate (LocalPhaseBound K S k m b (min ε 1)) _ (a.local_projected hs hj m _) _ hN
  · intro t ht A c _ ha
    apply ha.comp (by linarith) (by positivity) (by linarith)
      (by positivity : 0 ≤ (1 : ℝ) / (2 * 2 ^ k))
    · intro δ hδ
      rw [Nat.cast_smul_eq_nsmul]
      exact he δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
    exact le_of_eq (by field_simp)
  · obtain ⟨M, hM, hm⟩ := h.moving_moment hp m (by positivity : (0 : ℝ) ≤ 2 * N)
    let L := 1 + |R| + 2 * N * ‖b‖
    refine ⟨M * L ^ m * diffusionScale (2 * N) ^ k, by unfold L diffusionScale; positivity,
      fun C hC t ht δ hδ _ u x r hr hu ↦ ⟨0, S.zero_mem, fun y ↦ ?_⟩⟩
    have hδ' := hδ.2.trans (min_le_right _ _)
    have hbound := ((hm t ht).scale hδ.1 hδ').envelope (c := t • b) (x := x)
      (u := u) hδ.1 hr (by simpa only [add_zero] using hu) (x + y.val)
    have hy : 1 + δ * dist (x + y.val) (x - t • b) ≤ L := by
      rw [dist_eq_norm, add_sub_sub_cancel, add_comm y.val]
      apply (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hδ')).trans
      have hy : ‖y.val‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using y.property
      have hh := norm_add_le (t • b) y.val
      rw [norm_smul, Real.norm_of_nonneg ht.1] at hh
      unfold L
      linarith [le_abs_self R, mul_le_mul_of_nonneg_right ht.2 (norm_nonneg b)]
    change ‖h.moving hp t u (x + y.val) - 0‖ * _ ≤ _
    rw [sub_zero]
    apply le_trans _ (mul_le_mul_of_nonneg_right hC hr)
    rw [mul_right_comm _ _ r, mul_right_comm M _ r]
    have hδ₀ := hδ.1
    apply mul_le_mul (hbound.trans (by gcongr)) _ (by unfold diffusionScale; positivity)
      (by unfold L; positivity)
    unfold diffusionScale
    gcongr
    exact ht.2
  · intro t ht A B c d e ha hb hle δ hδ hδ' u x r hr hu
    obtain ⟨v, hv, hav⟩ := ha δ hδ hδ' u x r hr hu
    obtain ⟨w, hw, hbw⟩ := hb δ hδ hδ' u x r hr hu
    refine ⟨v + w, S.add_mem hv hw, fun y ↦ ?_⟩
    rw [_root_.add_apply, BUC.add_apply, _root_.add_apply, PeriodicMap.add_apply,
      add_sub_add_comm]
    apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by unfold diffusionScale; positivity :
      0 ≤ diffusionScale t ^ k)).trans
    rw [add_mul]
    apply (add_le_add (hav y) (hbw y)).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hle hr
  obtain ⟨M, hM, hm⟩ := a.remainder_moment m 1
  rw [pow_one, one_smul] at hm
  refine ⟨M * 2 ^ k, by positivity, fun t ht A c _ ha ↦ ?_⟩
  apply ha.comp ht zero_le_one (by linarith) hM.le _ le_rfl
  intro δ hδ
  rw [one_smul]
  exact hm.scale hδ.1 (hδ.2.trans (min_le_right _ _))
end PhaseBand
end

variable {K Ω : ℝ} {w : ℝ → H} {f : H → H} {D : H →ₗ[ℝ] H}
  {h : IsStableOutgoingWaveTrain f D K Ω w} {hp : IsSmoothParabolic f D} {b : ℝ^2}
  {R : ℝ} {s : BlochPhaseSplit h hp}

namespace BlochPhaseSplit
/-- The window profile determined by a scalar phase and its derivatives up to order two. -/
def jetAt (s : BlochPhaseSplit h hp) (p : Fin 6 → ℂ) (x : ℝ^2) : WaveCell H :=
  (p 0 + p 1 * x 0 + p 2 * x 1 +
    p 3 * (x 0 : ℂ) ^ 2 / 2 + p 4 * x 0 * x 1 + p 5 * (x 1 : ℂ) ^ 2 / 2) • h.phaseVector hp +
  (p 1 + p 3 * x 0 + p 4 * x 1) • s.longitudinalCorrector -
  p 3 • s.longitudinalSecondCorrector - p 5 • s.transverseCorrector

def phaseJetMap (s : BlochPhaseSplit h hp) (R : ℝ) :
    (Fin 6 → ℂ) →ₗ[ℂ] C(Window R, WaveCell H) where
  toFun p := ⟨fun x ↦ s.jetAt p x, by unfold jetAt; fun_prop⟩
  map_add' p q := by
    apply ContinuousMap.ext
    intro x
    change s.jetAt (p + q) x = s.jetAt p x + s.jetAt q x
    simp only [jetAt, Pi.add_apply]
    module
  map_smul' c p := by
    apply ContinuousMap.ext
    intro x
    change s.jetAt (c • p) x = c • s.jetAt p x
    simp only [jetAt, Pi.smul_apply, smul_eq_mul]
    module

namespace PhaseGerm
variable (g : s.PhaseGerm)

def wave (R : ℝ) (z : ℂ × ℂ) := windowWave R z (g.V z)

theorem wave_analytic (R : ℝ) : AnalyticAt ℂ (g.wave R) 0 :=
  ((analytic_windowWave (E := WaveCell H) R 0).contDiffAt.clm_apply
    g.analytic.contDiffAt).analyticAt

theorem wave_zero : g.wave R 0 = ContinuousMap.const (Window R) (h.phaseVector hp) := by
  apply ContinuousMap.ext
  intro x
  simp [wave, windowWave_apply, g.phase]

theorem wave_line (z : ℂ × ℂ) (x : Window R) (t : ℂ) :
    g.wave R (t • z) x =
      exp (t * (I * (z.1 * x.val 0 + z.2 * x.val 1))) • g.V (t • z) := by
  rw [wave, windowWave_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  congr 2
  ring

theorem wave_first (z : ℂ × ℂ) :
    deriv (fun t : ℂ ↦ g.wave R (t • z)) 0 ∈ (s.phaseJetMap R).range := by
  refine ⟨![0, I * z.1, I * z.2, 0, 0, 0], ?_⟩
  apply ContinuousMap.ext
  intro x
  let L := ContinuousMap.evalCLM ℂ (M := WaveCell H) x
  let c := I * (z.1 * x.val 0 + z.2 * x.val 1)
  have he := (L.hasFDerivAt.comp_hasDerivAt 0 (analytic_hasDerivAt_line (g.wave_analytic R) z)).deriv
  have hd := (((hasDerivAt_id' (0 : ℂ)).mul_const c).cexp.smul
    (analytic_hasDerivAt_line g.analytic z)).deriv
  have hh : (L ∘ fun t : ℂ ↦ g.wave R (t • z)) =
      fun t ↦ exp (t * c) • g.V (t • z) := funext (g.wave_line z x)
  rw [hh] at he
  have he := hd.symm.trans he
  rw [(analytic_hasDerivAt_line (g.wave_analytic R) z).deriv]
  change s.jetAt _ x = L _
  rw [← he]
  simp [jetAt, g.first, g.phase, c]
  module

private theorem exp_second (c : ℂ) : deriv (deriv (fun t : ℂ ↦ exp (t * c))) 0 = c ^ 2 := by
  have hh (t) := (((hasDerivAt_id' (t : ℂ)).mul_const c).cexp).deriv
  rw [funext hh, (((hasDerivAt_id' (0 : ℂ)).mul_const c).cexp.mul_const (1 * c)).deriv]
  simp [sq]

theorem wave_second (z : ℂ × ℂ) :
    deriv (deriv (fun t : ℂ ↦ g.wave R (t • z))) 0 ∈ (s.phaseJetMap R).range := by
  refine ⟨![0, 0, 0, -2 * z.1 ^ 2, -2 * z.1 * z.2, -2 * z.2 ^ 2], ?_⟩
  apply ContinuousMap.ext
  intro x
  let L := ContinuousMap.evalCLM ℂ (M := WaveCell H) x
  let c := I * (z.1 * x.val 0 + z.2 * x.val 1)
  have hc : AnalyticAt ℂ (fun t : ℂ ↦ exp (t * c)) 0 := by
    apply ContDiffAt.analyticAt
    fun_prop
  have he := analytic_second_deriv_clm (analytic_complex_line (g.wave_analytic R) z) L
  have hh : (fun t : ℂ ↦ L (g.wave R (t • z))) =
      fun t ↦ exp (t * c) • g.V (t • z) := funext (g.wave_line z x)
  rw [hh, analytic_second_deriv_smul hc (analytic_complex_line g.analytic z), exp_second,
    ((hasDerivAt_id' (0 : ℂ)).mul_const c).cexp.deriv, analytic_second_deriv_line g.analytic z,
    (analytic_hasDerivAt_line g.analytic z).deriv, g.first, g.second, zero_smul, g.phase] at he
  change s.jetAt _ x = L _
  rw [← he]
  simp [jetAt, c, mul_pow, I_sq, smul_smul, ← mul_assoc, mul_comm _ I]
  module

theorem quadratic_order {a : PhaseBand h hp b} (he : a.B =ᶠ[𝓝 0] g.V ∘ frequency) (R : ℝ) :
    VanishesModulo (s.phaseJetMap R).range 3 (windowAmplitude R a.B) := by
  intro F _ _ _ T ht
  have ha := g.wave_analytic R
  apply vanishesTo_three_of_lines ((T.analyticAt _).comp ha) _ _ _ frequency
  · filter_upwards [he] with z hz
    simp [windowAmplitude, hz, wave]
  · apply ht
    refine ⟨![1, 0, 0, 0, 0, 0], ?_⟩
    rw [g.wave_zero]
    apply ContinuousMap.ext
    intro x
    change s.jetAt _ x = _
    simp [jetAt]
  · intro v
    exact (T.hasFDerivAt.comp_hasDerivAt 0
      (analytic_complex_line ha v).differentiableAt.hasDerivAt).deriv.trans
        (ht _ (g.wave_first v))
  · intro v
    exact (analytic_second_deriv_clm (analytic_complex_line ha v) T).trans
      (ht _ (g.wave_second v))
end PhaseGerm
end BlochPhaseSplit
end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {K Ω : ℝ} {w : ℝ → H} {f : H → H} {D : H →ₗ[ℝ] H}
  {h : IsStableOutgoingWaveTrain f D K Ω w} {hp : IsSmoothParabolic f D} {b : ℝ^2}

def movingDatum (K Ω r : ℝ) (u : BUC (ℝ^2) H) :=
  complexOfParts (BUC.translate (r • waveTransportVelocity K Ω) u) 0

theorem IsStableOutgoingWaveTrain.moving_datum
    (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)
    (t r : ℝ) (u : BUC (ℝ^2) H) (x : ℝ^2) :
    h.moving hp t (movingDatum K Ω r u) ((-(t + r)) • waveTransportVelocity K Ω + x) =
      realToComplex (h.planarLaboratoryEvolution hp (t + r) r u x) := by
  rw [moving, movingDatum, complexifyOperator_real_data,
    complexOfParts_zero, h.planarLaboratoryEvolution_apply, add_sub_cancel_right,
    BUC.translate_apply, add_comm x]
  rfl

/-- The neutral Bloch mode returns whenever the laboratory phase recurs. -/
theorem IsStableOutgoingWaveTrain.planarReturn_phase
    (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)
    {t : ℝ} (ht : 0 ≤ t) (hper : Periodic w (Ω * t)) :
    h.planarReturn hp t h.planarPhaseBUC = h.planarPhaseBUC := by
  have hd : movingDatum K Ω (-t) h.planarPhaseBUC = h.phaseMode := by
    rw [movingDatum, complexOfParts_zero, phaseMode]
    congr 1
    apply BUC.ext
    intro x
    rw [BUC.translate_apply, h.planarPhaseBUC_apply, h.planarPhaseBUC_apply]
    change deriv w (wavePhaseCoordinate K (x + (-t) • waveTransportVelocity K Ω)) = _
    rw [wavePhaseCoordinate_translate h.wavenumber, sub_eq_add_neg, periodic_deriv hper.neg]
  have hm : h.moving hp t h.phaseMode = h.phaseMode := by
    simpa [movingRate] using h.moving_packet hp (p := 0)
      (h.phaseVector_solution hp) (h.phaseMode_eq hp) ht
  apply BUC.ext
  intro x
  apply realToComplex_injective
  rw [h.planarReturn_eq, ← h.moving_datum, hd, hm, add_neg_cancel, neg_zero, zero_smul, zero_add]
  rfl

namespace BlochPhaseSplit
variable (s : BlochPhaseSplit h hp)

/-- Transfer the weighted estimate to the laboratory frame. The center of the input
envelope now travels at group velocity. -/
theorem local_lab {R : ℝ} {k : ℕ} {S : Submodule ℂ C(Window R, WaveCell H)}
    {a : PhaseBand h hp s.drift} (hs : IsClosed (S : Set C(Window R, WaveCell H)))
    (hj : VanishesModulo S k (windowAmplitude R a.B)) (m : ℕ) :
    ∃ C > 0, ∀ t ≥ 0, ∀ r : ℝ, ∀ u : BUC (ℝ^2) H, ∀ x : ℝ^2, ∀ M ≥ 0,
      (∀ y : ℝ^2, ‖u y‖ ≤ M * (1 + ‖x - y - !₂[s.phaseSpeed * t, 0]‖ / diffusionScale t) ^ m) →
      ∃ v ∈ S, ∀ z : Window R, ‖h.planarLaboratoryEvolution hp (t + r) r u (x + z.val) -
        vectorRe (v z (K * (x + z.val) 0 + -(Ω * (t + r))))‖ ≤ C / diffusionScale t ^ k * M := by
  obtain ⟨ε, hε, C, hC, hc⟩ := a.local_bound hs hj m
  have he := hε.1
  refine ⟨C * ε⁻¹ ^ m, by positivity, fun t ht r u x M hM hu ↦ ?_⟩
  let e := waveTransportVelocity K Ω
  let δ := ε / diffusionScale t
  have hq := one_le_diffusionScale ht
  have hδ : δ ∈ Icc 0 ε := ⟨by unfold δ; positivity, div_le_self he.le hq⟩
  have hd : δ ≤ (diffusionScale t)⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right hε.2 (by positivity)
  have hg (y : ℝ^2) : ‖movingDatum K Ω r u y‖ ≤
      M * ε⁻¹ ^ m * (1 + δ * dist y (-(t + r) • e + x - t • s.drift)) ^ m := by
    rw [movingDatum, complexOfParts_zero, postcomp_apply,
      norm_realToComplex, BUC.translate_apply, dist_comm, dist_eq_norm]
    have hv : t • (s.drift + e) = !₂[s.phaseSpeed * t, 0] := by
      ext i
      fin_cases i <;> simp [e, drift, waveTransportVelocity, EuclideanSpace.basisFun_apply, mul_comm t]
      ring
    rw [show -(t + r) • e + x - t • s.drift - y =
        x - (y + r • e) - !₂[s.phaseSpeed * t, 0] by rw [← hv]; module, mul_assoc, ← mul_pow]
    apply (hu _).trans
    gcongr
    rw [mul_add, mul_one, ← mul_assoc, show ε⁻¹ * δ = (diffusionScale t)⁻¹ by
      unfold δ; field_simp, div_eq_inv_mul]
    exact add_le_add (one_le_inv₀ he |>.mpr hε.2) le_rfl
  obtain ⟨v, hv, hh⟩ := hc t ht δ hδ hd _ _ _ (by positivity) hg
  refine ⟨v, hv, fun z ↦ ?_⟩
  specialize hh z
  unfold e at hh
  rw [add_assoc, h.moving_datum, PiLp.add_apply, mul_add,
    waveTransportVelocity_phase_shift h.wavenumber, mul_neg, add_comm (-(Ω * _))] at hh
  have hb := (le_div_iff₀ (by positivity : 0 < diffusionScale t ^ k)).mpr hh
  have hreal := (norm_vectorRe_le _).trans hb
  change ‖vectorRe (_ - _)‖ ≤ _ at hreal
  rw [map_sub, vectorRe_realToComplex] at hreal
  exact hreal.trans_eq (by ring)

def realJet (p : Fin 6 → ℂ) : PlanarQuadratic :=
  ⟨(p 0).re, (p 1).re, (p 2).re, (p 3).re, (p 4).re, (p 5).re⟩

private theorem cell_real {v : WaveCell H} (hv : v.conjugate = v) (c : ℂ) (θ : ℝ) :
    vectorRe (c • v θ) = c.re • vectorRe (v θ) :=
  vectorRe_smul_of_conjugate c (congrArg (fun w : WaveCell H ↦ w θ) hv)

theorem real_jetAt (β : ℝ) (p : Fin 6 → ℂ) (x : ℝ^2) :
    vectorRe (s.jetAt p x (K * x 0 + β)) = s.quadraticPhase β (realJet p) x := by
  simp only [jetAt, PeriodicMap.add_apply, PeriodicMap.sub_apply, PeriodicMap.smul_apply,
    map_sub, map_add, cell_real (h.conjugate_phaseVector hp),
    cell_real s.longitudinalCorrector_conjugate, cell_real s.longitudinalSecondCorrector_conjugate,
    cell_real s.transverseCorrector_conjugate]
  simp [quadraticPhase, phaseJet, PlanarQuadratic.eval, PlanarQuadratic.first, realJet,
    ← Complex.ofReal_pow]

/-- The order-three estimate beats the subcubic growth of the incoming data. -/
theorem eventually_planarReturn_model {R B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ u : BUC (ℝ^2) H,
      (∀ y : ℝ^2, ‖u y‖ ≤ B * (1 + ‖y + !₂[s.phaseSpeed * t, 0]‖) ^ (7 / 3 : ℝ)) →
      ∃ Q : PlanarQuadratic, ∀ x : ℝ^2, ‖x‖ ≤ R →
        ‖h.planarReturn hp t u x - s.quadraticPhase 0 Q x‖ ≤ ε := by
  obtain ⟨a, g, he⟩ := s.exists_band
  obtain ⟨C, hC, hc⟩ := s.local_lab (a := a) (Submodule.isClosed_of_finiteDimensional _)
    (g.quadratic_order he R) 3
  have htend : Tendsto (fun t ↦ C * B * diffusionScale t ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa [diffusionScale] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id))).const_mul (C * B)
  filter_upwards [eventually_ge_atTop 0, htend.eventually (gt_mem_nhds hε)] with t ht ht'
  intro u hu
  have hq := one_le_diffusionScale ht
  have hq₀ := zero_lt_one.trans_le hq
  have hg (y : ℝ^2) : ‖u y‖ ≤ B * diffusionScale t ^ (7 / 3 : ℝ) *
      (1 + ‖0 - y - !₂[s.phaseSpeed * t, 0]‖ / diffusionScale t) ^ 3 := by
    rw [zero_sub, ← neg_add', norm_neg, mul_assoc, ← Real.rpow_natCast _ 3]
    apply (hu y).trans
    apply mul_le_mul_of_nonneg_left _ hB
    let d := ‖y + !₂[s.phaseSpeed * t, 0]‖
    have hd : 0 ≤ d := norm_nonneg _
    apply le_trans (Real.rpow_le_rpow (by positivity) (show 1 + d ≤
      diffusionScale t * (1 + d / diffusionScale t) by rw [mul_add, mul_one, mul_div_cancel₀ _ hq₀.ne']; gcongr)
      (by norm_num : (0 : ℝ) ≤ 7 / 3))
    rw [Real.mul_rpow hq₀.le (by positivity)]
    gcongr
    · exact le_add_of_nonneg_right (by positivity)
    · norm_num
  obtain ⟨_, ⟨p, rfl⟩, hh⟩ := hc t ht (-t) u 0 _ (by positivity) hg
  refine ⟨realJet p, fun x hx ↦ ?_⟩
  have hx' := hh ⟨x, by simpa using hx⟩
  simp only [zero_add, add_neg_cancel, mul_zero, neg_zero, add_zero] at hx'
  rw [← s.real_jetAt, add_zero]
  apply hx'.trans
  apply le_of_eq_of_le _ ht'.le
  rw [show -(2 / 3 : ℝ) = 7 / 3 - ↑(3 : ℕ) by norm_num, Real.rpow_sub hq₀, Real.rpow_natCast]
  ring

include s in
theorem planarReturn_approachesLocalSpan :
    ApproachesLocalSpan (h.planarReturn hp) h.planarPhaseBUC := by
  intro R ε hε
  obtain ⟨a, _, _⟩ := s.exists_band
  let v := ContinuousMap.const (Window R) (h.phaseVector hp)
  have hv : VanishesModulo (Submodule.span ℂ {v}) 1 (windowAmplitude R a.B) := by
    intro F _ _ _ T ht
    refine VanishesTo.succ.mpr ⟨?_, VanishesTo.zero _⟩
    have hh : windowAmplitude R a.B 0 = v := by
      ext x
      simp [windowAmplitude, windowWave_apply, a.phase, v]
    rw [Function.comp_apply, hh]
    exact ht _ (Submodule.subset_span (by simp))
  obtain ⟨C, _, hc⟩ := s.local_lab (a := a) (Submodule.isClosed_of_finiteDimensional _) hv 0
  have htend : Tendsto (fun t ↦ C / diffusionScale t) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)).const_div_atTop C
  filter_upwards [eventually_ge_atTop 0, htend.eventually (gt_mem_nhds hε)] with t ht ht'
  intro u
  obtain ⟨w, hw, hh⟩ := hc t ht (-t) u 0 _ (norm_nonneg u) (fun y ↦ by simpa using u.norm_apply_le y)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  refine ⟨c.re, fun x hx ↦ ?_⟩
  rw [h.planarReturn_eq]
  apply le_trans _ (mul_le_mul_of_nonneg_right ht'.le (norm_nonneg u))
  have he := hh ⟨x, by simpa using hx⟩
  simp only [v, zero_add, _root_.smul_apply, ContinuousMap.const_apply, PeriodicMap.smul_apply,
    pow_one, add_neg_cancel, mul_zero, neg_zero, add_zero] at he
  rw [cell_real (h.conjugate_phaseVector hp), h.phaseVector_apply,
    vectorRe_realToComplex] at he
  rw [add_neg_cancel, h.planarPhaseBUC_apply]
  exact he

theorem exists_affine_planar_bound :
    ∃ C > 0, ∀ t ≥ 1, ∀ r : ℝ, ∀ u : BUC (ℝ^2) H, ∀ x : ℝ^2, ∀ b ≥ 0, ∀ a ≥ 0,
      (∀ y : ℝ^2, ‖u y‖ ≤ b + a * |x 0 - y 0 - s.phaseSpeed * t|) →
      ‖h.planarLaboratoryEvolution hp (t + r) r u x‖ ≤ C * (b + a * √t) := by
  obtain ⟨A, _, _⟩ := s.exists_band
  obtain ⟨C, hC, hc⟩ := s.local_lab (R := 0) (k := 0) (S := ⊥) (a := A)
    (Submodule.isClosed_of_finiteDimensional _) (fun _ _ _ _ _ _ ↦ VanishesTo.zero _) 1
  refine ⟨C * 2, by positivity, fun t ht r u x b hb a ha hu ↦ ?_⟩
  have ht₀ := zero_le_one.trans ht
  have hq := one_le_diffusionScale ht₀
  have h₂ : diffusionScale t ≤ 2 * √t := by
    nlinarith [diffusionScale_sq ht₀, Real.sq_sqrt ht₀, Real.sqrt_nonneg t]
  have hg (y : ℝ^2) : ‖u y‖ ≤ 2 * (b + a * √t) *
      (1 + ‖x - y - !₂[s.phaseSpeed * t, 0]‖ / diffusionScale t) ^ 1 := by
    apply (hu y).trans
    let d := ‖x - y - !₂[s.phaseSpeed * t, 0]‖
    have hd : |x 0 - y 0 - s.phaseSpeed * t| ≤ d := PiLp.norm_apply_le (x - y - !₂[s.phaseSpeed * t, 0]) 0
    rw [pow_one, mul_add, mul_one]
    apply add_le_add (by nlinarith [mul_nonneg ha (Real.sqrt_nonneg t)])
    apply (mul_le_mul_of_nonneg_left hd ha).trans
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_right_comm]
    have hd₀ : 0 ≤ d := norm_nonneg _
    exact mul_le_mul_of_nonneg_right (by nlinarith) hd₀
  obtain ⟨v, hv, hh⟩ := hc t ht₀ r u x _ (by positivity) hg
  rw [show v = 0 from hv] at hh
  simpa [mul_assoc] using hh ⟨0, by simp⟩
end BlochPhaseSplit
end SpiralWave
