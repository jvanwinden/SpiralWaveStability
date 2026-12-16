/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Linear.FarField.MovingSemigroup
public import SpiralWave.General.Fourier.PeriodicSynthesis

@[expose] public noncomputable section

namespace SpiralWave
open BUC Complex Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform RealInnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev CellFunctional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  Cell (E →L[ℂ] ℂ)

def cellMean (L : CellFunctional E) (v : Cell E) :=
  ∫ s : ℝ in 0..1, L (2 * Real.pi * s) (v (2 * Real.pi * s))

theorem continuous_cellMean (L : CellFunctional E) : Continuous (cellMean L) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
  have hc : Continuous (fun p : Cell E × ℝ ↦ 2 * Real.pi * p.2) := by fun_prop
  · exact (L.continuous.comp hc).clm_apply
      (PeriodicMap.continuous_evaluation.comp (continuous_fst.prodMk hc))
  · exact continuous_const

theorem exists_cellFunctional {v : Cell E} (hv : v ≠ 0) :
    ∃ L : CellFunctional E, cellMean L v = 1 := by
  obtain ⟨θ, hθ⟩ : ∃ θ, v θ ≠ 0 := by
    by_contra! h
    exact hv (PeriodicMap.ext h)
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℂ) hθ
  let g (s : ℝ) := l (v (2 * Real.pi * s))
  have hg : Continuous g := l.continuous.comp (v.continuous.comp (continuous_const.mul continuous_id))
  have hp : Periodic g 1 := fun s ↦ by simp only [g, mul_add, mul_one, v.periodic _]
  -- Test against the conjugate of one nonzero scalar component of the profile.
  let a := ∫ s : ℝ in 0..1, ‖g s‖ ^ 2
  have ha : 0 < a := by
    obtain ⟨s, hs, he⟩ := hp.exists_mem_Ioc zero_lt_one (θ / (2 * Real.pi)) 0
    rw [zero_add] at hs
    apply integral_norm_sq_pos zero_lt_one hg.continuousOn hs
    rw [← he]
    unfold g
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hl]
    exact one_ne_zero
  let R (t : ℝ) := ((a : ℂ)⁻¹ * star (l (v t))) • l
  have hr : Periodic R (2 * Real.pi) := fun t ↦ by simp only [R, v.periodic t]
  have hc : Continuous R :=
    (continuous_const.mul (l.continuous.comp v.continuous).star).smul continuous_const
  refine ⟨PeriodicMap.ofContinuous Real.two_pi_pos.ne' R hc hr, ?_⟩
  change (∫ s : ℝ in 0..1, R (2 * Real.pi * s) (v (2 * Real.pi * s))) = 1
  simp only [R, _root_.smul_apply, smul_eq_mul, mul_assoc, ← starRingEnd_apply,
    Complex.conj_mul', ← Complex.ofReal_pow, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal]
  simpa only [a, g, mul_assoc] using inv_mul_cancel₀ (ofReal_ne_zero.mpr ha.ne')

def measurePhase (K : ℝ) (L : CellFunctional E) : BUC (ℝ^2) E →L[ℂ] BUC (ℝ^2) ℂ where
  toFun := actionL (postcomp (ContinuousLinearMap.restrictScalarsL ℂ E ℂ ℝ ℝ) (liftCell K L))
  map_add' := map_add _
  map_smul' := fun c u ↦ BUC.ext fun x ↦ (L (K * x 0)).map_smul c (u x)
  cont := (actionL _).continuous

@[simp] theorem measurePhase_apply (K : ℝ) (L : CellFunctional E) (u : BUC (ℝ^2) E) (x) :
    measurePhase K L u x = L (K * x 0) (u x) := rfl

theorem measurePhase_shift {K : ℝ} (L : CellFunctional E) {d : ℝ^2} (hd : IsCellShift K d) (u) :
    measurePhase K L (shift d u) = shift d (measurePhase K L u) := by
  obtain ⟨j, hj⟩ := hd
  apply BUC.ext
  intro x
  simp only [measurePhase_apply, shift_apply, PiLp.add_apply, mul_add, hj, L.periodic.zsmul j _]

theorem measurePhase_moment (K : ℝ) (L : CellFunctional E) (m : ℕ) (δ : ℝ) :
    Moment (measurePhase K L) m δ 0 ‖L‖ := by
  intro x u r hr hu
  rw [measurePhase_apply]
  apply ((L (K * x 0)).le_opNorm (u x)).trans
  exact mul_le_mul (L.norm_apply_le _) (by simpa using hu x) (norm_nonneg _) (norm_nonneg _)

private theorem average_zero {a : ℝ^2} {ξ : ℝ} {u : BUC (ℝ^2) ℂ}
    (hu : shift a u = exp (I * ξ) • u) :
    spatialAverage a (u - spatialAverage a u ξ) ξ = 0 := by
  let v := spatialAverage a u ξ
  have hh (t : ℝ) : exp (-(I * ξ) * t) • shift (t • a) v = v := by
    unfold v
    rw [shift_spatialAverage_same hu, smul_smul, neg_mul, exp_neg, inv_mul_cancel₀ (exp_ne_zero _),
      one_smul]
  have hc : Continuous (fun t : ℝ ↦ shift (t • a) u) :=
    (continuous_translate u).comp (continuous_id.smul continuous_const)
  change modeAverage (fun t : ℝ ↦ shift (t • a) (u - v)) (I * ξ) = 0
  unfold modeAverage
  simp only [map_sub, smul_sub, hh]
  rw [intervalIntegral.integral_sub _ intervalIntegrable_const, intervalIntegral.integral_const]
  · simp only [sub_zero, one_smul]
    exact sub_self v
  · exact ((show Continuous (fun t : ℝ ↦ exp (-(I * ξ) * t)) by fun_prop).smul hc).intervalIntegrable _ _

private theorem average_character {a ζ : ℝ} (ha : a ≠ 0) {u : BUC (ℝ^2) ℂ} {p : ℝ^2}
    (hy : ∀ s, shift (transverse s) u = carrier p (transverse s) • u)
    (hx : ∀ s : ℝ, shift (s • (a • EuclideanSpace.basisFun (Fin 2) ℝ 0)) u =
      exp (I * ζ * s) • u) (x) : u x = carrier !₂[ζ / a, p 1] x * u 0 := by
  apply character_of_shifts (ζ := p 1) ha one_ne_zero hx _ x |>.trans
  · rw [div_one]
  intro s
  rw [one_smul]
  change shift (transverse s) u = _
  rw [hy, carrier_apply]
  simp [mul_assoc]

private theorem separated_frequency {K ζ : ℝ} (hk : K ≠ 0) {p : ℝ^2}
    (hp : |p 0| ≤ |K| / 2)
    (he : exp (I * ζ) = exp (I * ↑(p 0 * (2 * Real.pi / K))))
    (hne : ζ ≠ p 0 * (2 * Real.pi / K)) :
    |K| / 2 ≤ |ζ / (2 * Real.pi / K)| := by
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hz : ζ = p 0 * (2 * Real.pi / K) + j * (2 * Real.pi) := by
    simpa using congrArg Complex.im hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp [hne] at hz
  rw [hz, add_div, mul_div_cancel_right₀ _ (div_ne_zero Real.two_pi_pos.ne' hk),
    div_div_eq_mul_div, mul_right_comm, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  exact half_le_abs_add_int_mul hp hj0

open scoped FourierTransform

variable [CompleteSpace E] {K : ℝ} {p : ℝ^2}

def modeCoefficient (K : ℝ) (p : ℝ^2) (u : BUC (ℝ^2) ℂ) :=
  spatialAverage (wavelengthShift K) u (p 0 * (2 * Real.pi / K)) 0

/-- Only the central Fourier coefficient survives a cutoff strictly inside the first band. -/
theorem synthesis_mode (hk : K ≠ 0) {B : ℝ^2 → Cell E} (hc : Continuous B) (hi : Integrable B)
    (hinv : Integrable (𝓕⁻ B)) (hs : ∀ q : ℝ^2, |K| / 2 ≤ |q 0| → B (cycles q) = 0)
    (hp : |p 0| ≤ |K| / 2) {u : BUC (ℝ^2) ℂ}
    (hx : shift (wavelengthShift K) u = carrier p (wavelengthShift K) • u)
    (hy : ∀ s, shift (transverse s) u = carrier p (transverse s) • u) (x) :
    synthesis K (continuous_inverseFourier hi) hinv u x =
      (carrier p x * modeCoefficient K p u) • B (cycles p) (K * x 0) := by
  let a := 2 * Real.pi / K
  let ξ := p 0 * a
  let d := wavelengthShift K
  let v := spatialAverage d u ξ
  have ha : a ≠ 0 := div_ne_zero Real.two_pi_pos.ne' hk
  have hu : shift d u = exp (I * ξ) • u := by
    simpa [d, ξ, a, carrier_apply, wavelengthShift] using hx
  have hv := shift_spatialAverage_same hu
  have hvy (s) := shift_spatialAverage d u ξ _ (hy s)
  let T := synthesis K (continuous_inverseFourier hi) hinv
  have he : T u = T v := by
    rw [← sub_eq_zero, ← map_sub]
    by_contra hn
    have hw : shift d (u - v) = exp (I * ξ) • (u - v) := by
      rw [map_sub, hu, shift_spatialAverage _ _ _ _ hu, smul_sub]
    obtain ⟨ζ, hz, ht, hm⟩ := exists_spatialAverage hn hw
    apply ht
    by_cases hζ : ζ = ξ
    · subst ζ
      rw [average_zero hu, map_zero]
    have hwy (s) : shift (transverse s) (u - v) = carrier p (transverse s) • (u - v) := by
      rw [map_sub, hy, hvy, smul_sub]
    apply BUC.ext
    intro y
    rw [synthesis_character K hc hi hinv (average_character ha
      (fun s ↦ shift_spatialAverage _ _ _ _ (hwy s)) hm), hs _ (separated_frequency hk hp hz hζ)]
    simp
  rw [he]
  apply synthesis_character K hc hi hinv
  have heq : !₂[ξ / a, p 1] = p := by
    ext i
    fin_cases i <;> simp [ξ, mul_div_cancel_right₀ _ ha]
  have hh := average_character ha hvy hv
  rw [heq] at hh
  exact hh

omit [CompleteSpace E] in
theorem modeCoefficient_packet (hk : K ≠ 0) (L : CellFunctional E) {v : Cell E} {c : ℂ}
    {u : BUC (ℝ^2) E} (hu : ∀ x, u x = (carrier p x * c) • v (K * x 0)) :
    modeCoefficient K p (measurePhase K L u) = c * cellMean L v := by
  let d := wavelengthShift K
  let ξ := p 0 * (2 * Real.pi / K)
  let g := measurePhase K L u
  have hc : Continuous (fun t : ℝ ↦ shift (t • d) g) :=
    (continuous_translate g).comp (continuous_id.smul continuous_const)
  have he : Continuous (fun t : ℝ ↦ exp (-(I * ξ) * t) • shift (t • d) g) :=
    (show Continuous (fun t : ℝ ↦ exp (-(I * ξ) * t)) by fun_prop).smul hc
  change evaluation 0 (∫ t : ℝ in 0..1, exp (-(I * ξ) * t) • shift (t • d) g) = _
  rw [← (evaluation 0).intervalIntegral_comp_comm (he.intervalIntegrable _ _), cellMean,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have hx : K * (t • d) 0 = 2 * Real.pi * t := by
    simp [d, wavelengthShift]
    field_simp
  have hy : carrier p (t • d) = exp (I * ξ * t) := by
    simp [carrier_apply, d, wavelengthShift, ξ]
    ring_nf
  simp only [evaluation_apply, complex_smul_apply, shift_apply, zero_add, g, measurePhase_apply, hu,
    map_smul, smul_eq_mul, hx, hy, neg_mul, exp_neg]
  field_simp
end

variable {K Ω : ℝ} {w : ℝ → H} {f : H → H} {D : H →ₗ[ℝ] H}
  {h : IsStableOutgoingWaveTrain f D K Ω w} {hp : IsSmoothParabolic f D} {b : ℝ^2}

def phaseRate (φ : ℝ^2 → ℂ) (b z : ℝ^2) := φ z - I * ↑(⟪radians z, b⟫ : ℝ)

/-- Compact patch of the neutral branch with drift removed from the exponent. -/
structure PhaseBand
    (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D) (b : ℝ^2) where
  φ : ℝ^2 → ℂ
  B : ℝ^2 → WaveCell H
  d : ℝ
  symbol : DiffusiveSymbol φ B d 0
  L : CellFunctional (ComplexState H)
  origin : φ 0 = 0
  phase : B 0 = h.phaseVector hp
  normalized : cellMean L (h.phaseVector hp) = 1
  support : ∀ z ∈ Function.support B, |radians z 0| < |K| / 2
  response : ∀ z ∈ Function.support B, ‖1 - cellMean L (transported φ B b 0 z)‖ < 1
  eigen : ∀ z ∈ Function.support B, ∃ μ,
    IsBlochResolventSolution f D K Ω w (radians z 0) (radians z 1) μ (B z) 0 ∧
    movingRate K Ω (radians z) μ = phaseRate φ b z

namespace PhaseBand
variable (a : PhaseBand h hp b)

def project : PlanarOperator H :=
  (a.symbol.output K b (le_refl 0)).comp (measurePhase K a.L)

theorem project_shift (d) (hd : IsCellShift K d) (u) :
    a.project (shift d u) = shift d (a.project u) := by
  erw [project, ContinuousLinearMap.comp_apply, measurePhase_shift _ hd]
  exact synthesis_shift K _ _ hd.choose hd.choose_spec _

theorem project_mode {p : ℝ^2} (hp₀ : |p 0| ≤ |K| / 2)
    {u : BUC (ℝ^2) (ComplexState H)} (hm : PlaneMode K p u) (x) :
    a.project u x = (carrier p x * modeCoefficient K p (measurePhase K a.L u)) •
      transported a.φ a.B b 0 (cycles p) (K * x 0) := by
  refine synthesis_mode h.wavenumber (a.symbol.continuous_transported b 0)
    (a.symbol.integrable_transported b 0) (a.symbol.integrable_inverse b le_rfl) ?_ hp₀
    (u := measurePhase K a.L u) ?_ ?_ x
  · intro q hq
    have he : a.B (cycles q) = 0 := by
      by_contra hn
      have hh := a.support _ hn
      rw [radians_cycles] at hh
      exact hh.not_ge hq
    simp [transported, damped, he]
  · erw [← measurePhase_shift _ (wavelength_isCellShift h.wavenumber), hm.longitudinal, map_smul]
  · intro s
    erw [← measurePhase_shift _ (transverse_isCellShift K s), hm.lateral, map_smul]

theorem evolve {p : ℝ^2} {c : ℂ} {u : BUC (ℝ^2) (ComplexState H)}
    (hu : ∀ x, u x = (carrier p x * c) • transported a.φ a.B b 0 (cycles p) (K * x 0))
    {t : ℝ} (ht : 0 ≤ t) :
    h.moving hp t u = exp (phaseRate a.φ b (cycles p) * t) • u := by
  by_cases hn : a.B (cycles p) = 0
  · have he : u = 0 := BUC.ext fun x ↦ by simp [hu, transported, damped, hn]
    rw [he, map_zero, smul_zero]
  obtain ⟨μ, hv, he⟩ := a.eigen _ hn
  rw [radians_cycles] at hv he
  let l := c * exp (a.φ (cycles p))
  have hs := hv.smul l
  rw [smul_zero] at hs
  rw [← he]
  apply h.moving_packet hp (v := l • a.B (cycles p)) hs _ ht
  funext x
  simp [hu, packet, transported, damped, carrier, l, smul_smul, mul_assoc]

theorem project_packet {p : ℝ^2} (hp₀ : |p 0| ≤ |K| / 2)
    {c : ℂ} {v : WaveCell H} {u : BUC (ℝ^2) (ComplexState H)}
    (hu : ∀ x, u x = (carrier p x * c) • v (K * x 0)) (x) :
    a.project u x = (carrier p x * (c * cellMean a.L v)) •
      transported a.φ a.B b 0 (cycles p) (K * x 0) := by
  have hh (d) (hd : IsCellShift K d) : shift d u = carrier p d • u := by
    obtain ⟨j, hj⟩ := hd
    apply BUC.ext
    intro y
    simp only [shift_apply, complex_smul_apply, hu, PiLp.add_apply, carrier_add, mul_add, hj,
      v.periodic.zsmul j _, smul_smul, mul_left_comm (carrier p d), mul_assoc]
  have hm : PlaneMode K p u :=
    ⟨hh _ (wavelength_isCellShift h.wavenumber), fun s ↦ hh _ (transverse_isCellShift K s)⟩
  rw [a.project_mode hp₀ hm, modeCoefficient_packet h.wavenumber a.L hu]

theorem project_phase : a.project h.phaseMode = h.phaseMode := by
  have he (x) : h.phaseMode x = (carrier 0 x * 1) • h.phaseVector hp (K * x 0) := by
    rw [h.phaseMode_eq hp]
    simp [packet]
  have hz : |(0 : ℝ^2) 0| ≤ |K| / 2 := by simp; positivity
  apply BUC.ext
  intro x
  rw [a.project_packet hz he, he]
  simp [a.normalized, cycles, transported, damped, carrier, a.origin, a.phase]

theorem feedback : PhaseFeedback h hp a.project := by
  refine ⟨a.project_phase, a.project_shift, fun p hp₀ u hm hn ↦ ?_⟩
  have he := a.project_mode hp₀ hm
  let z := cycles p
  have hz : z ∈ Function.support a.B := by
    intro hz
    change a.B (cycles p) = 0 at hz
    exact hn (BUC.ext fun x ↦ by simp [he, transported, damped, hz])
  let rate := phaseRate a.φ b z
  let α := cellMean a.L (transported a.φ a.B b 0 z)
  have hd : rate.re ≤ -a.d * ‖z‖ ^ 2 := by
    simpa [rate, phaseRate] using a.symbol.decay _ (subset_tsupport _ hz)
  have hd₀ := a.symbol.positive
  refine ⟨exp rate, α, ?_, ?_, ?_, ?_⟩
  · simpa only [ofReal_one, mul_one] using a.evolve he zero_le_one
  · apply BUC.ext
    intro x
    rw [a.project_packet hp₀ he, complex_smul_apply, he, smul_smul]
    congr 1
    exact (mul_assoc _ _ α).symm.trans (mul_comm _ _)
  · rw [norm_mul, norm_exp]
    have hr : Real.exp rate.re ≤ 1 :=
      Real.exp_le_one_iff.mpr (hd.trans (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hd₀.le) (sq_nonneg _)))
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans_lt (a.response _ hz)
  intro hr
  rw [norm_exp, Real.one_le_exp_iff] at hr
  have hez : z = 0 := by
    by_contra hn
    exact (hr.trans hd).not_gt (mul_neg_of_neg_of_pos (neg_neg_of_pos hd₀)
      (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  have hep : p = 0 := by
    rw [← radians_cycles p, show cycles p = 0 from hez]
    simp [radians]
  have hl : phaseRate a.φ b (cycles p) = 0 := by
    simp [hep, cycles, radians, phaseRate, a.origin]
  refine ⟨hep, by change exp (phaseRate _ _ _) = 1; rw [hl, exp_zero], fun t ht ↦ ?_⟩
  rw [a.evolve he ht, hl, zero_mul, exp_zero, one_smul]

private theorem moving_output_character {t : ℝ} (ht : 0 ≤ t) (p : ℝ^2) (c : ℂ)
    (u : BUC (ℝ^2) ℂ) (hu : ∀ x, u x = carrier p x * c) :
    h.moving hp t (a.symbol.output K b le_rfl u) = a.symbol.output K b ht u := by
  have hch (r) (hr : 0 ≤ r) (x) : a.symbol.output K b hr u x =
      (carrier p x * c) • transported a.φ a.B b r (cycles p) (K * x 0) :=
    synthesis_character K (a.symbol.continuous_transported b r)
      (a.symbol.integrable_transported b r) (a.symbol.integrable_inverse b hr) hu x
  refine (a.evolve (u := a.symbol.output K b le_rfl u) (hch 0 le_rfl) ht).trans ?_
  apply BUC.ext
  intro x
  change exp (phaseRate a.φ b (cycles p) * t) • a.symbol.output K b le_rfl u x = a.symbol.output K b ht u x
  rw [hch, hch, transported_eq ht, PeriodicMap.smul_apply, smul_comm]
  rfl

theorem moving_output {t : ℝ} (ht : 0 ≤ t) :
    (h.moving hp t).comp (a.symbol.output K b le_rfl) = a.symbol.output K b ht := by
  obtain ⟨M, hM, hm⟩ := h.moving_moment hp 1 ht
  obtain ⟨A, hA, ha⟩ := a.symbol.output_local K b (le_refl 0) 1
  obtain ⟨C, hC, hc⟩ := a.symbol.output_local K b ht 1
  have hh := (hm t ⟨ht, le_rfl⟩).comp ha zero_le_one hA.le
  rw [zero_add] at hh
  apply sub_eq_zero.mp
  apply eq_zero_of_characters (by positivity : 0 < M * A + C) (hh.sub hc)
  intro p c u hu
  change h.moving hp t (a.symbol.output K b le_rfl u) -
    (show BUC (ℝ^2) (ComplexState H) from a.symbol.output K b ht u) = 0
  apply sub_eq_zero.mpr
  exact a.moving_output_character ht p c u hu

def R : PlanarOperator H := h.remainder hp a.project

theorem remainder_moment (m j : ℕ) : ∃ C > 0, Moment (a.R ^ j) m 1 (j • b) C := by
  obtain ⟨C, hC, hc⟩ := a.symbol.output_local K b (le_refl 0) m
  have hz := hc.comp (measurePhase_moment K a.L m 1) zero_le_one (norm_nonneg _)
  rw [zero_add] at hz
  have hm : Moment a.project m 1 0 (C * (‖a.L‖ + 1)) :=
    hz.mono (by gcongr; linarith)
  obtain ⟨D, hD, hd⟩ := h.remainder_moment hp (by positivity) hm
  exact ⟨_, by positivity, (hd.pow hD.le j).recenter (j • b)⟩

theorem small_power {c : ℝ} (hc₀ : 0 ≤ c) :
    ∃ j : ℕ, 0 < j ∧ ‖a.R ^ j‖ * c ≤ 1 / 4 := by
  obtain ⟨C, hC, hc⟩ := a.remainder_moment 1 1
  rw [pow_one] at hc
  obtain ⟨M, _, r, hr, hm⟩ := h.remainder_decay hp a.feedback ((hc.recenter 0).preserves
    (by positivity))
  have ht : Tendsto (fun j : ℕ ↦ M * r ^ j * |c|) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul M).mul_const |c|
  obtain ⟨j, hj, hj'⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  exact ⟨j, hj, (mul_le_mul (hm j) (le_abs_self c) hc₀
    ((norm_nonneg (a.R ^ j)).trans (hm j))).trans hj'.le⟩

/-- Write `U` for the moving evolution, `A` for the phase operator and `R = U(1)(1 - A)`.
Expanding `U(t + 1) = U(t + 1) A + U(t) R` for `N` steps leaves a term with `R ^ N`,
which halves the bound. The same iteration controls transport moments and approximation
by local phase profiles. -/
theorem iterate (P : ℝ → PlanarOperator H → ℝ → Prop)
    (add : ∀ t ≥ 0, ∀ A B c d e, P t A c → P t B d → c + d ≤ e → P t (A + B) e)
    (phase : ∃ C > 0, ∀ t ≥ 0, P t ((h.moving hp t).comp a.project) C)
    (step : ∃ M > 0, ∀ t ≥ 0, ∀ A c, 0 ≤ c → P t A c → P (t + 1) (A.comp a.R) (c * M))
    {N : ℕ} (hN : 0 < N)
    (contract : ∀ t ≥ (N : ℝ), ∀ A c, 0 ≤ c → P t A c →
      P (t + N) (A.comp (a.R ^ N)) (c / 2))
    (slab : ∃ L > 0, ∀ C ≥ L, ∀ t ∈ Icc (0 : ℝ) (2 * N), P t (h.moving hp t) C) :
    ∃ C > 0, ∀ t ≥ 0, P t (h.moving hp t) C := by
  obtain ⟨C, hC, hc⟩ := phase
  obtain ⟨M, hM, hm⟩ := step
  obtain ⟨L, hL, hl⟩ := slab
  let U := h.moving hp
  have split (t : ℝ) (ht : 0 ≤ t) :
      U (t + 1) = (U (t + 1)).comp a.project + (U t).comp a.R := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [U, _root_.add_apply, ContinuousLinearMap.comp_apply, R, h.remainder_apply,
      map_sub, h.moving_add hp ht zero_le_one]
    abel
  have expand (j : ℕ) (hj : 0 < j) : ∃ D > 0, ∀ t ≥ 0,
      P (t + j) (U (t + j) - (U t).comp (a.R ^ j)) D := by
    induction j, hj using Nat.le_induction with
    | base =>
      refine ⟨C, hC, fun t ht ↦ ?_⟩
      rw [Nat.cast_one, pow_one, split t ht]
      convert hc (t + 1) (by positivity) using 2
      apply ContinuousLinearMap.ext
      intro u
      rw [_root_.sub_apply, _root_.add_apply, add_sub_cancel_right]
    | succ j _ ih =>
      obtain ⟨D, hD, hd⟩ := ih
      refine ⟨C + D * M, by positivity, fun t ht ↦ ?_⟩
      rw [Nat.cast_succ, ← add_assoc]
      have h₀ : 0 ≤ t + j := by positivity
      have he := add _ (show 0 ≤ t + j + 1 by positivity) _ _ _ _ _ (hc _ (by positivity))
        (hm _ h₀ _ _ hD.le (hd t ht)) le_rfl
      convert he using 2
      rw [split _ h₀, pow_succ]
      apply ContinuousLinearMap.ext
      intro u
      simp only [_root_.sub_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, add_sub_assoc]
      rfl
  obtain ⟨D, hD, hd⟩ := expand N hN
  let B := L + 2 * D
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B, hb, fun t ht ↦ ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_gt t
  induction j generalizing t with
  | zero => simp at hj; linarith
  | succ j ih =>
    by_cases hsmall : t ≤ 2 * N
    · exact hl B (by unfold B; linarith) t ⟨ht, hsmall⟩
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hs : (N : ℝ) ≤ t - N := by linarith
    have hs₀ : 0 ≤ t - N := by linarith
    rw [Nat.cast_succ] at hj
    have he := contract _ hs _ B hb.le (ih _ hs₀ (by linarith))
    have hh := add _ (by linarith : 0 ≤ t - N + (N : ℝ)) _ _ _ _ B (hd _ hs₀) he
      (by unfold B; linarith)
    rw [sub_add_cancel] at hh
    convert hh using 2
    apply ContinuousLinearMap.ext
    intro u
    unfold U
    rw [_root_.add_apply, _root_.sub_apply, sub_add_cancel]

end PhaseBand
end SpiralWave
