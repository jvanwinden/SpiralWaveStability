/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Linear.FarField.BlochFields

@[expose] public noncomputable section

namespace SpiralWave
open BUC Complex Filter Function Set
open scoped ContDiff NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

variable {K Ω : ℝ} {w : ℝ → H} {f : H → H} {D : H →ₗ[ℝ] H}

def IsCellShift (K : ℝ) (d : ℝ^2) := ∃ j : ℤ, K * d 0 = j • (2 * Real.pi)

theorem wavelength_isCellShift (hK : K ≠ 0) : IsCellShift K (wavelengthShift K) :=
  ⟨1, by simp [wavelengthShift, mul_div_cancel₀ _ hK]⟩

theorem transverse_isCellShift (K t : ℝ) : IsCellShift K (transverse t) :=
  ⟨0, by simp⟩

theorem cellShift_cover (hK : K ≠ 0) (x : ℝ^2) :
    ∃ d ∈ {d | IsCellShift K d}, ∃ y ∈ planePhaseShift K '' Icc 0 (2 * Real.pi), y + d = x := by
  obtain ⟨j, hj, _⟩ := existsUnique_sub_zsmul_mem_Ico wavePeriod_pos (K * x 0) 0
  rw [zero_add] at hj
  let θ := K * x 0 - j • (2 * Real.pi)
  let y := planePhaseShift K θ
  refine ⟨x - y, ⟨j, ?_⟩, y, ⟨θ, Ico_subset_Icc_self hj, rfl⟩, add_sub_cancel _ _⟩
  rw [PiLp.sub_apply, mul_sub, planePhaseShift_zero, mul_div_cancel₀ _ hK]
  exact sub_sub_cancel _ _

namespace IsStableOutgoingWaveTrain
variable (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)

@[simp] theorem moving_zero (u : BUC (ℝ^2) (ComplexState H)) : h.moving hp 0 u = u := by
  simp only [moving, BUC.complexifyOperatorC_apply,
    h.planarMovingEvolution_zero, BUC.complexOfParts_parts]

theorem moving_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u : BUC (ℝ^2) (ComplexState H)) :
    h.moving hp s (h.moving hp t u) = h.moving hp (s + t) u := by
  have he : h.planarMovingEvolution hp (s + t) =
      (h.planarMovingEvolution hp s).comp (h.planarMovingEvolution hp t) :=
    ContinuousLinearMap.ext (h.planarMovingEvolution_add hp hs ht)
  rw [moving, moving, moving, he, BUC.complexifyOperatorC_comp]
  rfl

theorem continuous_moving
    (u : BUC (ℝ^2) (ComplexState H)) : Continuous (fun t ↦ h.moving hp t u) := by
  have hc := BUC.continuous_complexOfParts.comp
    ((h.continuous_planarMovingEvolution hp (BUC.postcomp vectorRe u)).prodMk
      (h.continuous_planarMovingEvolution hp (BUC.postcomp vectorIm u)))
  exact hc

theorem moving_shift {d : ℝ^2} (hd : IsCellShift K d) {t : ℝ} (ht : 0 ≤ t)
    (u : BUC (ℝ^2) (ComplexState H)) :
    h.moving hp t (BUC.shift d u) = BUC.shift d (h.moving hp t u) := by
  obtain ⟨j, hj⟩ := hd
  have hper : Periodic w (K * d 0) := by rw [hj]; exact h.periodic.zsmul j
  have hreal := h.planarLaboratoryEvolution_translate hp hper ht
  have hh : h.complexPlanarLaboratoryEvolution hp t 0 (BUC.shift d u) =
      BUC.shift d (h.complexPlanarLaboratoryEvolution hp t 0 u) := by
    change BUC.complexOfParts
      (h.planarLaboratoryEvolution hp t 0 (BUC.translate d (BUC.postcomp vectorRe u)))
      (h.planarLaboratoryEvolution hp t 0 (BUC.translate d (BUC.postcomp vectorIm u))) = _
    rw [hreal, hreal]
    rfl
  apply BUC.ext
  intro x
  rw [BUC.shift_apply d (h.moving hp t u), ← h.moving_lab, ← h.moving_lab, hh,
    BUC.shift_apply, add_right_comm]

theorem moving_smooths
    (u : BUC (ℝ^2) (ComplexState H)) : ∃ L : ℝ≥0, LipschitzWith L (h.moving hp 1 u) := by
  have hr (v : BUC (ℝ^2) H) : ∃ L, LipschitzWith L (h.planarLaboratoryEvolution hp 1 0 v) := by
    obtain ⟨G, _, _, _, hd, _⟩ := (h.planarLaboratoryEvolution_regularity hp 0 v 2).exists_derivative_hessian
    have hg := hd 1 zero_lt_one
    simp only [zero_add, max_eq_left zero_le_one] at hg
    refine ⟨‖G 1‖₊, lipschitzWith_of_nnNorm_fderiv_le (fun x ↦ (hg x).differentiableAt) ?_⟩
    intro x
    rw [(hg x).fderiv]
    exact (G 1).norm_apply_le x
  obtain ⟨_, hre⟩ := hr (BUC.postcomp vectorRe u)
  obtain ⟨_, him⟩ := hr (BUC.postcomp vectorIm u)
  have hl := (realToComplex.lipschitzWith.comp hre).add (imaginaryToComplexCLM.lipschitzWith.comp him)
  have ht := hl.comp (isometry_add_right ((1 : ℝ) • waveTransportVelocity K Ω)).lipschitzWith
  have he : ⇑(h.moving hp 1 u) = fun x ↦
      h.complexPlanarLaboratoryEvolution hp 1 0 u (x + (1 : ℝ) • waveTransportVelocity K Ω) :=
    funext fun _ ↦ (h.moving_lab _ _ _ _).symm
  rw [he]
  exact ⟨_, ht⟩

theorem moving_average {p : ℝ^2} {u : BUC (ℝ^2) (ComplexState H)} (hm : PlaneMode K p u) (μ : ℂ) :
    PlaneMode K p (modeAverage (fun t ↦ h.moving hp t u) μ) := by
  have he (d : ℝ^2) (hd : IsCellShift K d) (hu : BUC.shift d u = carrier p d • u) :
      BUC.shift d (modeAverage (fun t ↦ h.moving hp t u) μ) =
        carrier p d • modeAverage (fun t ↦ h.moving hp t u) μ := by
    rw [modeAverage_map _ (h.continuous_moving hp u), ← modeAverage_smul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    dsimp only
    rw [← h.moving_shift hp hd ht.1, hu, map_smul]
  exact ⟨he _ (wavelength_isCellShift h.wavenumber) hm.longitudinal,
    fun s ↦ he _ (transverse_isCellShift K s) (hm.lateral s)⟩
end IsStableOutgoingWaveTrain

theorem uniform_lipschitz_bound {A : BUC (ℝ^2) (ComplexState H) →L[ℂ] BUC (ℝ^2) (ComplexState H)}
    (hl : ∀ u, ∃ L : ℝ≥0, LipschitzWith L (A u)) :
    ∃ L : ℝ≥0, ∀ u, ‖u‖ = 1 → LipschitzWith L (A u) := by
  let T (p : ℝ^2 × ℝ^2) : BUC (ℝ^2) (ComplexState H) →L[ℝ] ComplexState H :=
    (dist p.1 p.2)⁻¹ • ContinuousLinearMap.comp
      (BUC.evaluation p.1 - BUC.evaluation p.2) (A.restrictScalars ℝ)
  have he (p : ℝ^2 × ℝ^2) (u) :
      ‖T p u‖ = dist (A u p.1) (A u p.2) / dist p.1 p.2 := by
    simp [T, norm_smul, dist_eq_norm, div_eq_inv_mul]
  have hb (u) : ∃ C, ∀ p, ‖T p u‖ ≤ C := by
    obtain ⟨L, hL⟩ := hl u
    refine ⟨L, fun ⟨x, y⟩ ↦ ?_⟩
    rw [he]
    by_cases h : x = y
    · simp [h]
    exact (div_le_iff₀ (dist_pos.mpr h)).mpr (hL.dist_le_mul x y)
  obtain ⟨C, hC⟩ := banach_steinhaus hb
  refine ⟨C.toNNReal, fun u hu ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  by_cases h : x = y
  · simp [h]
  apply (div_le_iff₀ (dist_pos.mpr h)).mp
  rw [← he (x, y) u]
  exact ((T _).le_opNorm _).trans (by rw [hu, mul_one]; exact (hC _).trans (Real.le_coe_toNNReal C))

omit [FiniteDimensional ℝ H] in
theorem PlaneMode.linear {p : ℝ^2} {u v : BUC (ℝ^2) (ComplexState H)}
    (hu : PlaneMode K p u) (hv : PlaneMode K p v) (c : ℂ) :
    PlaneMode K p (c • u + v) where
  longitudinal := by
    rw [map_add, map_smul, hu.longitudinal, hv.longitudinal, smul_add, smul_comm c]
  lateral s := by
    rw [map_add, map_smul, hu.lateral, hv.lateral, smul_add, smul_comm c]

omit [FiniteDimensional ℝ H] in
theorem PlaneMode.zero (K : ℝ) (p : ℝ^2) : PlaneMode (H := H) K p 0 :=
  ⟨by simp, fun _ ↦ by simp⟩

namespace IsStableOutgoingWaveTrain
variable (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)

def phaseMode : BUC (ℝ^2) (ComplexState H) := BUC.postcomp realToComplex h.planarPhaseBUC

theorem phaseMode_eq : ⇑h.phaseMode = packet K 0 0 (h.phaseVector hp) := by
  funext x
  simp [phaseMode, packet, carrier]

/-- Every unstable eigenvector is annihilated by any bounded linear map
annihilating the phase. Apply Fourier uniqueness after taking the map. -/
theorem unstable_annihilated {p : ℝ^2} {z : ℂ} {u : BUC (ℝ^2) (ComplexState H)}
    (hp₀ : |p 0| ≤ |K| / 2) (hz : 1 ≤ ‖z‖) (hm : PlaneMode K p u)
    (hu : h.moving hp 1 u = z • u) {T : BUC (ℝ^2) (ComplexState H) →L[ℂ] BUC (ℝ^2) (ComplexState H)}
    (hT : T h.phaseMode = 0) : T u = 0 := by
  by_contra ht
  have hz0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hz).ne'
  have hn : T (h.moving hp 1 u) ≠ 0 := by rw [hu, map_smul]; exact smul_ne_zero hz0 ht
  have hc := h.continuous_moving hp u
  obtain ⟨ν, hν, hre, hg⟩ := exists_modeAverage_ne_zero (T.continuous.comp hc) hn (log z)
  rw [exp_log hz0] at hν
  let g := modeAverage (fun t ↦ h.moving hp t u) ν
  have htg : T g ≠ 0 := by
    unfold g
    rw [modeAverage_map T hc]
    exact hg
  let μ := ν - I * ↑(p 0 * (Ω / K))
  have hr : 0 ≤ μ.re := by simp [μ, hre, log_re, Real.log_nonneg hz]
  have ho (t) (ht : 0 ≤ t) : h.moving hp t g =
      exp (movingRate K Ω p μ * t) • (g + (t - 1) • (0 : BUC (ℝ^2) (ComplexState H))) := by
    simp only [smul_zero, add_zero, movingRate, μ, sub_add_cancel]
    exact modeAverage_orbit hc (fun _ _ hs ht ↦ h.moving_add hp hs ht u)
      (hu.trans (by rw [hν])) ht
  have hgm := h.moving_average hp hm ν
  have he : IsBlochResolventSolution f D K Ω w (p 0) (p 1) μ (planeCell K p g) 0 := by
    have hh := h.bloch_of_orbit hp hgm (.zero _ _) contDiff_const ho
    simpa only [show planeCell K p (0 : BUC (ℝ^2) (ComplexState H)) = 0 by ext; simp [planeCell]] using hh
  have hne : planeCell K p g ≠ 0 := by
    intro heq
    apply htg
    have hh : g = 0 := BUC.ext fun x ↦ by
      rw [← hgm.packet_eq h.wavenumber, heq]
      simp [packet]
    rw [hh, map_zero]
  have hpz : p = 0 := by
    obtain ⟨d, hd, hs⟩ := h.diffusive_bloch_bound hp
    by_contra hn
    have hn' : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
      by_contra! h0
      apply hn
      ext i
      fin_cases i
      · exact h0.1
      · exact h0.2
    exact (hs _ _ _ _ hp₀ hn' he hne).not_ge
      ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (by positivity)).trans hr)
  subst p
  obtain ⟨d, _, hs⟩ := h.spectrum
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hs _ _ _ _ 0 hp₀ (by simpa using hr) he).1
  have hh : g = c • h.phaseMode := by
    apply BUC.ext
    intro x
    rw [BUC.complex_smul_apply, ← hgm.packet_eq h.wavenumber, ← hc]
    simp [packet, carrier, phaseMode, realToComplex_eq]
  exact htg (by rw [hh, map_smul, hT, smul_zero])

theorem no_phase_jordan {u b : BUC (ℝ^2) (ComplexState H)}
    (hm : PlaneMode K 0 u) (hb : PlaneMode K 0 b)
    (hu : h.moving hp 1 u = u + b) (he : ∀ t, 0 ≤ t → h.moving hp t b = b) : b = 0 := by
  let g := modeAverage (fun t ↦ h.moving hp t u) 0
  have hc := h.continuous_moving hp u
  have hi : g = ∫ t : ℝ in 0..1, h.moving hp t u := by
    simp [g, modeAverage]
    rfl
  have hg (s : ℝ) (hs : 0 ≤ s) : h.moving hp s g = g + s • b := by
    have hh (t) (ht : 0 ≤ t) : h.moving hp (t + 1) u = h.moving hp t u + b := by
      rw [← h.moving_add hp ht zero_le_one, hu, map_add, he t ht]
    rw [hi]
    erw [← integral_orbit_shift hc hh hs,
      ← (h.moving hp s).intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact h.moving_add hp hs ht.1 u
  have hs : ContDiff ℝ 2 b := by
    simpa only [he 1 zero_le_one] using h.moving_contDiff hp (u := b)
  have he₁ : IsBlochResolventSolution f D K Ω w 0 0 0 (planeCell K 0 b) 0 := by
    have h₀ (s : ℝ) (ht : 0 ≤ s) : h.moving hp s b =
        exp (movingRate K Ω 0 0 * s) • (b + (s - 1) • (0 : BUC (ℝ^2) (ComplexState H))) := by
      simp [movingRate, he s ht]
    have hh := h.bloch_of_orbit hp hb (.zero _ _) contDiff_const h₀
    simpa only [show planeCell K 0 (0 : BUC (ℝ^2) (ComplexState H)) = 0 by ext; simp [planeCell]] using! hh
  have h₁ (s : ℝ) (ht : 0 ≤ s) : h.moving hp s g =
      exp (movingRate K Ω 0 0 * s) • ((1 : ℂ) • g + b + (s - 1) • b) := by
    simp [movingRate, hg s ht, add_assoc]
    module
  have he₂ := h.bloch_of_orbit hp ((h.moving_average hp hm 0).linear hb 1) hb hs h₁
  have hz := (h.origin_spectrum he₁).2 _ he₂
  apply BUC.ext
  intro x
  rw [← hb.packet_eq h.wavenumber, hz]
  simp [packet]
end IsStableOutgoingWaveTrain

abbrev PlanarOperator
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  BUC (ℝ^2) (ComplexState H) →L[ℂ] BUC (ℝ^2) (ComplexState H)

/-- On each plane mode the feedback has range in one eigendirection.
The phase is removed completely at the origin. -/
structure PhaseFeedback (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)
    (A : PlanarOperator H) : Prop where
  phase : A h.phaseMode = h.phaseMode
  commutes : ∀ d, IsCellShift K d → ∀ u, A (BUC.shift d u) = BUC.shift d (A u)
  action : ∀ p : ℝ^2, |p 0| ≤ |K| / 2 → ∀ u, PlaneMode K p u → A u ≠ 0 →
    ∃ ρ α : ℂ, h.moving hp 1 (A u) = ρ • A u ∧ A (A u) = α • A u ∧
      ‖ρ * (1 - α)‖ < 1 ∧
      (1 ≤ ‖ρ‖ → p = 0 ∧ ρ = 1 ∧ ∀ t, 0 ≤ t → h.moving hp t (A u) = A u)

namespace IsStableOutgoingWaveTrain
variable (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)

def remainder (A : PlanarOperator H) : PlanarOperator H :=
  (h.moving hp 1).comp (1 - A)

theorem remainder_apply (A : PlanarOperator H) (u) :
    h.remainder hp A u = h.moving hp 1 u - h.moving hp 1 (A u) :=
  map_sub (h.moving hp 1) _ _

theorem remainder_commutes {A : PlanarOperator H} (ha : PhaseFeedback h hp A)
    (d) (hd : IsCellShift K d) (u) :
    h.remainder hp A (BUC.shift d u) = BUC.shift d (h.remainder hp A u) := by
  rw [remainder_apply, remainder_apply, ha.commutes d hd, moving_shift h hp hd zero_le_one,
    moving_shift h hp hd zero_le_one, map_sub]

private theorem feedback_resonance {A : PlanarOperator H} (ha : PhaseFeedback h hp A)
    {p : ℝ^2} (hp₀ : |p 0| ≤ |K| / 2) {z : ℂ} (hz : 1 ≤ ‖z‖)
    {u : BUC (ℝ^2) (ComplexState H)} (hne : u ≠ 0) (hm : PlaneMode K p u)
    (hu : h.remainder hp A u = z • u) (ham : PlaneMode K p (A u))
    {ρ α : ℂ} (he : h.moving hp 1 (A u) = ρ • A u) (he' : A (A u) = α • A u)
    (hs : ‖ρ * (1 - α)‖ < 1) : z = ρ := by
  let R := h.remainder hp A
  let b := A u
  have hb : R b = (ρ * (1 - α)) • b := by
    unfold R b
    rw [remainder_apply, he, he', map_smul, he]
    module
  have hpu : h.moving hp 1 u = z • u + ρ • b := by
    rw [← hu, remainder_apply, he, sub_add_cancel]
  let v := (z - ρ) • u + ρ • b
  have hpm : PlaneMode K p v := by
    have hh := (PlaneMode.zero (H := H) K p)
    have hbm : PlaneMode K p (ρ • b) := by simpa using ham.linear hh ρ
    exact hm.linear hbm (z - ρ)
  have hpv : h.moving hp 1 v = z • v := by
    have hh : h.moving hp 1 b = ρ • b := he
    unfold v
    rw [map_add, map_smul, map_smul, hpu, hh]
    module
  have hr : R v = 0 := h.unstable_annihilated hp hp₀ hz hpm hpv (by
    unfold R
    rw [remainder_apply, ha.phase, sub_self])
  let δ := ρ * (1 - α)
  have hz0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hz).ne'
  have hδ : z ≠ δ := fun e ↦ hs.not_ge (hz.trans_eq (congrArg norm e))
  have hh : R (R v) - δ • R v = ((z - ρ) * z * (z - δ)) • u := by
    have hru : R u = z • u := hu
    change R b = δ • b at hb
    simp only [v, map_add, map_smul, hb, hru]
    module
  rw [hr, map_zero, smul_zero, sub_zero, eq_comm, smul_eq_zero] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp (hh.resolve_right hne)).resolve_right
    (sub_ne_zero.mpr hδ))).resolve_right hz0)

theorem remainder_no_mode {A : PlanarOperator H} (ha : PhaseFeedback h hp A)
    {p : ℝ^2} (hp₀ : |p 0| ≤ |K| / 2) {z : ℂ} (hz : 1 ≤ ‖z‖)
    {u : BUC (ℝ^2) (ComplexState H)} (hm : PlaneMode K p u) (hu : h.remainder hp A u = z • u) :
    u = 0 := by
  by_contra hn
  have hau : A u ≠ 0 := by
    intro he
    have hh := hu
    rw [remainder_apply, he, map_zero, sub_zero] at hh
    have hph : h.remainder hp A h.phaseMode = 0 := by rw [remainder_apply, ha.phase, sub_self]
    have hz0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hz).ne'
    exact smul_ne_zero hz0 hn (hu.symm.trans (h.unstable_annihilated hp hp₀ hz hm hh hph))
  have ham : PlaneMode K p (A u) := by
    constructor
    · rw [← ha.commutes _ (wavelength_isCellShift h.wavenumber), hm.longitudinal, map_smul]
    · intro s
      rw [← ha.commutes _ (transverse_isCellShift K s), hm.lateral, map_smul]
  obtain ⟨ρ, α, he, he', hs, hr⟩ := ha.action p hp₀ u hm hau
  have hzρ := h.feedback_resonance hp ha hp₀ hz hn hm hu ham he he' hs
  subst z
  obtain ⟨rfl, rfl, hb⟩ := hr hz
  rw [remainder_apply, he, one_smul, one_smul] at hu
  exact hau (h.no_phase_jordan hp hm ham (sub_eq_iff_eq_add.mp hu) hb)

theorem remainder_decay {A : PlanarOperator H} (ha : PhaseFeedback h hp A)
    (hc : BUC.PreservesLocalLimits (h.remainder hp A)) :
    ∃ C > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ j : ℕ, ‖h.remainder hp A ^ j‖ ≤ C * r ^ j := by
  obtain ⟨L, hl⟩ := uniform_lipschitz_bound (A := h.remainder hp A)
    (fun u ↦ h.moving_smooths hp (u - A u))
  have hK : IsCompact (planePhaseShift K '' Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.image (by unfold planePhaseShift; fun_prop)
  apply exists_norm_pow_decay_of_spectrum_lt_one
  apply BUC.spectrum_lt_one_of_periodic _ hK (cellShift_cover h.wavenumber)
    (h.remainder_commutes hp ha) hc hl (wavelength_isCellShift h.wavenumber)
    (transverse_isCellShift K 1)
  intro z l r hz u hu hx hy
  by_contra hn
  obtain ⟨p, v, hp₀, hv, hm, he⟩ := exists_planeMode h.wavenumber hn
    (fun s ↦ h.remainder_commutes hp ha _ (transverse_isCellShift K s)) hu hx hy
  exact hv (h.remainder_no_mode hp ha hp₀ hz hm he)

theorem weighted_lab (T : ℝ) :
    ∃ C > 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ^2, ∀ u,
      ‖complexScalarAction (radialWeight zero_le_one x) (h.complexPlanarLaboratoryEvolution hp t 0 u)‖ ≤
        C * ‖complexScalarAction (radialWeight zero_le_one x) u‖ := by
  let R := 2 * (1 : ℝ) ^ 2 * ↑hp.heatSpread +
    ↑hp.heatBound * ‖h.planarReactionCoefficient hp.smooth‖
  let M := (hp.heatBound : ℝ) * Real.exp (R * T)
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨2 * (M + 1), by positivity, fun t ht x u ↦ ?_⟩
  apply norm_weighted_complexifyOperatorC_le _ _ (by positivity)
  intro v
  have hh := h.norm_weighted_planarLaboratoryEvolution_le hp _
    (radialWeight_ratio zero_le_one x) 0 ht.1 v
  rw [add_zero, mul_right_comm] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_add_of_le_of_nonneg _ zero_le_one
  unfold M R
  gcongr
  exact ht.2

theorem lab_moment (m : ℕ) (T : ℝ) :
    ∃ C > 0, ∀ t ∈ Icc 0 T, Moment (h.complexPlanarLaboratoryEvolution hp t 0) m 1 0 C := by
  obtain ⟨M, hM, hb⟩ := h.weighted_lab hp T
  obtain ⟨B, hB, hpow⟩ := exists_polynomial_exponential_bound zero_lt_one m
  refine ⟨M * B, by positivity, fun t ht x u r hr hu ↦ ?_⟩
  have hh := hb t ht x u
  rw [complexScalarAction_eq, complexScalarAction_eq] at hh
  apply (norm_apply_center_le_weighted zero_le_one x _).trans (hh.trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hM.le
  apply (BUC.norm_le (by positivity)).mpr
  intro y
  rw [scalarAction_apply, norm_smul, radialWeight_apply,
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  simp only [one_mul, sub_zero] at hu
  apply (mul_le_mul_of_nonneg_left (hu y) (Real.exp_pos _).le).trans
  rw [mul_comm r, ← mul_assoc]
  simpa only [neg_mul, one_mul] using
    mul_le_mul_of_nonneg_right (hpow (dist y x) dist_nonneg) hr

theorem moving_lab_eq (t : ℝ) :
    h.moving hp t = (BUC.shift (t • waveTransportVelocity K Ω)).comp (h.complexPlanarLaboratoryEvolution hp t 0) :=
  ContinuousLinearMap.ext fun u ↦ BUC.ext fun x ↦ (h.moving_lab hp t u x).symm

theorem moving_moment (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C > 0, ∀ t ∈ Icc 0 T, Moment (h.moving hp t) m 1 0 C := by
  obtain ⟨M, hM, hb⟩ := h.lab_moment hp m T
  refine ⟨(1 + T * ‖waveTransportVelocity K Ω‖) ^ m * M, by positivity, fun t ht ↦ ?_⟩
  rw [h.moving_lab_eq, ← zero_add (0 : ℝ^2)]
  apply Moment.comp _ (hb t ht) zero_le_one hM.le
  have hh := (moment_translate (E := ComplexState H) m (t • waveTransportVelocity K Ω)).recenter 0
  apply hh.mono
  rw [one_mul, dist_zero_right, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
  have ht0 := ht.1
  gcongr
  exact ht.2

theorem moving_slab {T : ℝ} (hT : 0 ≤ T) :
    ∃ C > 0, ∀ t ∈ Icc 0 T, ‖h.moving hp t‖ ≤ C := by
  obtain ⟨C, hC, hc⟩ := h.moving_moment hp 0 hT
  exact ⟨C, hC, fun t ht ↦ ((hc t ht).scale le_rfl zero_le_one).norm_le hC.le⟩

theorem remainder_moment {A : PlanarOperator H} {m : ℕ} {a : ℝ} (ha : 0 < a)
    (hm : Moment A m 1 0 a) :
    ∃ C > 0, Moment (h.remainder hp A) m 1 0 C := by
  obtain ⟨M, hM, hb⟩ := h.moving_moment hp m zero_le_one
  refine ⟨M * (1 + a), by positivity, ?_⟩
  have hh := (hb 1 ⟨zero_le_one, le_rfl⟩).comp ((moment_one m).sub hm) zero_le_one
    (by positivity)
  simpa only [zero_add] using! hh

theorem moving_lab_norm (t r : ℝ) (u : BUC (ℝ^2) H) :
    ‖h.planarLaboratoryEvolution hp t r u‖ ≤ ‖h.moving hp (t - r)‖ * ‖u‖ := by
  rw [h.planarLaboratoryEvolution_apply, BUC.norm_translate]
  have hh := (h.moving hp (t - r)).le_opNorm
    (BUC.complexOfParts (BUC.translate (r • waveTransportVelocity K Ω) u) 0)
  simpa only [moving, complexifyOperator_real_data,
    norm_complexOfParts_zero, norm_translate] using hh

theorem moving_pow (j : ℕ) : h.moving hp j = h.moving hp 1 ^ j := by
  induction j with
  | zero =>
    ext u
    simp
  | succ j ih =>
    rw [Nat.cast_succ, pow_succ, ← ih]
    exact ContinuousLinearMap.ext fun u ↦ (h.moving_add hp (by positivity) zero_le_one u).symm

theorem moving_decay_of_phase_zero (hz : h.phaseMode = 0) :
    ∃ C > 0, ∃ η > 0, ∀ t ≥ 0, ‖h.moving hp t‖ ≤ C * Real.exp (-η * t) := by
  have ha : PhaseFeedback h hp 0 :=
    ⟨by simp [hz], by simp, fun _ _ _ _ hn ↦ False.elim (hn rfl)⟩
  have he : h.remainder hp 0 = h.moving hp 1 := by
    apply ContinuousLinearMap.ext
    intro u
    simp [remainder_apply]
  obtain ⟨M, hM, hm⟩ := h.moving_moment hp 1 zero_le_one
  have hc : PreservesLocalLimits (h.remainder hp 0) :=
    he.symm ▸ (hm 1 ⟨zero_le_one, le_rfl⟩).preserves hM
  obtain ⟨C, hC, r, hr, hb⟩ := h.remainder_decay hp ha hc
  rw [he] at hb
  obtain ⟨L, hL, hl⟩ := h.moving_slab hp zero_le_one
  have hr0 := hr.1
  have hlog := Real.log_neg hr0 hr.2
  refine ⟨L * C * Real.exp (-Real.log r), by positivity, -Real.log r, neg_pos.mpr hlog,
    fun t ht ↦ ?_⟩
  let j := ⌊t⌋₊
  have ht₁ := Nat.floor_le ht
  have ht₂ := Nat.lt_floor_add_one t
  have hd : t - j ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht₁, by unfold j; linarith⟩
  have hh : h.moving hp t = (h.moving hp (t - j)).comp (h.moving hp j) := by
    apply ContinuousLinearMap.ext
    intro u
    rw [ContinuousLinearMap.comp_apply, h.moving_add hp hd.1 (by positivity), sub_add_cancel]
  rw [hh, h.moving_pow]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply (mul_le_mul (hl _ hd) (hb j) (norm_nonneg (h.moving hp 1 ^ j)) hL.le).trans
  rw [← Real.exp_log hr0, ← Real.exp_natCast_mul, Real.log_exp, neg_neg, mul_assoc (L * C),
    ← Real.exp_add, ← mul_assoc]
  gcongr
  unfold j
  nlinarith

section Constant
variable {a : H} (hw : IsStableOutgoingWaveTrain f D K Ω (fun _ ↦ a))

include hw in
theorem exists_constant_planarLaboratoryEvolution_decay (hp : IsSmoothParabolic f D) :
    ∃ C > 0, ∃ η > 0, ∀ t r : ℝ, r ≤ t → ∀ u : BUC (ℝ^2) H,
      ‖hw.planarLaboratoryEvolution hp t r u‖ ≤ C * Real.exp (-η * (t - r)) * ‖u‖ := by
  have hz : hw.phaseMode = 0 := by
    apply BUC.ext
    intro x
    simp [phaseMode]
  obtain ⟨C, hC, η, hη, hb⟩ := hw.moving_decay_of_phase_zero hp hz
  exact ⟨C, hC, η, hη, fun t r hrt u ↦ (hw.moving_lab_norm hp t r u).trans
    (mul_le_mul_of_nonneg_right (hb _ (sub_nonneg.mpr hrt)) (norm_nonneg _))⟩
end Constant
end IsStableOutgoingWaveTrain
end SpiralWave
