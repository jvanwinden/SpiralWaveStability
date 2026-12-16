/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Linear.Core.ModeGrowth

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function MeasureTheory Set
open scoped ContDiff Laplacian NNReal Topology

namespace IsSmoothSpiral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H}

variable {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

variable (h : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)

variable (hw : IsStableOutgoingWaveTrain f D K ((m : ℝ) * ω₀) w)

/-! Compact approximation of the weighted real period map on bounded data. -/
theorem exists_weighted_realPeriodMap_compact_approximation
    {η₀ ε : ℝ} (hη₀ : 0 < η₀) (hε : 0 < ε) :
    ∃ j : ℕ, 0 < j ∧ ∃ η : ℝ, ∃ hη : 0 ≤ η, η ≤ η₀ ∧
      (0 < η → (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) ∧
      h.ContractsOutside hp hw hη j ε ∧
      ∃ Q : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H, IsCompactOperator Q ∧
        ∀ u : BUC (ℝ^2) H,
        let W : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H := BUC.scalarAction (BUC.radialWeight hη 0)
        ‖W ((h.realPeriodMap hp hw.smooth ^ j) u) - W (Q (W u))‖ ≤ ε * ‖W u‖ := by
  obtain ⟨j, hj, η, hη, hsmall, hphase, R, _, he⟩ :=
    h.exists_weighted_realPeriodMap_exterior_contraction hp hw hη₀ hε
  let t := (j : ℝ) * rotationPeriod ω₀
  have ht : 0 < t := mul_pos (Nat.cast_pos.mpr hj) (rotationPeriod_pos ω₀)
  let A := h.realPeriodMap hp hw.smooth ^ j
  have hc : IsCompactOperator ((BUC.scalarAction (BUC.radialCutoff (V := ℝ^2) R)).comp A) := by
    unfold A
    rw [h.realPeriodMap_pow hp hw.smooth]
    apply BUC.isCompactOperator_radialCutoff_comp
    exact h.laboratoryEvolution_spatial_smooth hp hw.smooth ht
  let k := (2 * (η + 1) ^ 2 * ↑hp.heatSpread +
    ↑hp.heatBound * ‖h.periodicReactionOperator hp.smooth hw.smooth‖) * t
  have hlim : Tendsto (fun z : ℝ ↦ (hp.heatBound : ℝ) * Real.exp z) atBot (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_atBot.const_mul (hp.heatBound : ℝ)
  obtain ⟨z, hz⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  let a := BUC.radialWeight hη (0 : ℝ^2)
  have htail (u : BUC (ℝ^2) H) (x : ℝ^2) (hu : ∀ y, dist y x < k - z → u y = 0) :
      ‖a x • A u x‖ ≤ ε * ‖BUC.scalarAction a u‖ := by
    have hh := h.norm_weighted_laboratoryEvolution_tail hp hw.smooth ht.le u x hu hη
    rw [sub_zero, show (2 * (η + 1) ^ 2 * ↑hp.heatSpread +
      ↑hp.heatBound * ‖h.periodicReactionOperator hp.smooth hw.smooth‖) * t - (k - z) = z from
      sub_sub_cancel k z] at hh
    unfold A
    rw [h.realPeriodMap_pow hp hw.smooth]
    exact hh.trans (mul_le_mul_of_nonneg_right (le_of_lt hz) (norm_nonneg _))
  refine ⟨j, hj, η, hη, hsmall, hphase, ⟨R, he⟩, ?_⟩
  exact BUC.exists_weighted_compact_approximation A hη hε.le hc he htail

/-! A power of the weighted period map is a compact operator plus a strict contraction. -/
theorem exists_weightedPeriodMap_compact_approximation
    {η₀ ε : ℝ} (hη₀ : 0 < η₀) (hε : 0 < ε) :
    ∃ η : ℝ, ∃ hη : 0 ≤ η, η ≤ η₀ ∧
      (0 < η → (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) ∧ ∃ j : ℕ, 0 < j ∧
      h.ContractsOutside hp hw hη j (ε / 2) ∧
      ∃ Q : WeightedSpace (ℝ^2) H hη →L[ℂ] WeightedSpace (ℝ^2) H hη,
        IsCompactOperator Q ∧ ‖h.weightedPeriodMap hp hw.smooth hη ^ j - Q‖ ≤ ε := by
  obtain ⟨j, hj, η, hη, hsmall, hphase, he, Q, hQ, hb⟩ :=
    h.exists_weighted_realPeriodMap_compact_approximation hp hw hη₀ (half_pos hε)
  let a := BUC.radialWeight hη (0 : ℝ^2)
  let W := BUC.complexWeight (ℝ^2) H hη
  have hc (u : BUC (ℝ^2) (ComplexState H)) : ‖W ((h.periodMap hp hw.smooth ^ j) u) -
      W (BUC.complexifyOperatorC Q (W u))‖ ≤ ε * ‖W u‖ := by
    have hh := BUC.norm_weighted_complexifyOperatorC_error_le a
      (h.realPeriodMap hp hw.smooth ^ j) Q (half_pos hε).le hb u
    rw [BUC.complexifyOperatorC_pow, h.complexify_realPeriodMap,
      mul_div_cancel₀ ε (by norm_num : (2 : ℝ) ≠ 0)] at hh
    exact hh
  refine ⟨η, hη, hsmall, hphase, j, hj, he, ?_⟩
  exact exists_operatorOnRangeClosure_compact_approximation W (h.periodMap hp hw.smooth)
    (h.exists_complexWeight_laboratoryEvolution_bound hp hw.smooth hη (rotationPeriod_pos ω₀).le)
    hε.le (BUC.isCompactOperator_complexifyOperatorC hQ) hc
end IsSmoothSpiral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

section
/-! The rotating-frame differential expression, with complex scaling on smooth profiles. -/

def coreOperator (f : H → H) (D : H →ₗ[ℝ] H) (ω₀ : ℝ) (U : ℝ^2 → H)
    (v : ℝ^2 → ComplexState H) (x : ℝ^2) : ComplexState H :=
  complexify D.toContinuousLinearMap (Δ v x) + ω₀ • aderiv v x + complexify (fderiv ℝ f (U x)) (v x)

variable (f : H → H) (D : H →ₗ[ℝ] H) (ω₀ : ℝ) (U : ℝ^2 → H)

theorem coreOperator_smul (c : ℂ) {v : ℝ^2 → ComplexState H} (hv : ContDiff ℝ 2 v) :
    coreOperator f D ω₀ U (c • v) = c • coreOperator f D ω₀ U v := by
  funext x
  have hB := aderiv_const_smul c (hv.differentiable (by norm_num)) x
  simp only [coreOperator, Pi.smul_apply, InnerProductSpace.laplacian_smul c hv.contDiffAt,
    hB, map_smul, smul_add, smul_comm ω₀ c]

/-! Time integration of the rotating-frame differential expression. -/

variable {a b : ℝ} {u : ℝ → ℝ^2 → ComplexState H}

theorem continuousOn_coreOperator_time {s : Set ℝ} (hu : SpatialRegularity (.joint 0) 2 s u) (x : ℝ^2) :
    ContinuousOn (fun t ↦ coreOperator f D ω₀ U (u t) x) s := by
  exact (((complexify D.toContinuousLinearMap).continuous.comp_continuousOn (hu.continuousOn_laplacian_time x)).add
    ((hu.of_succ.continuousOn_aderiv_time x).const_smul ω₀)).add
    ((complexify (fderiv ℝ f (U x))).continuous.comp_continuousOn (hu.continuousOn_time x))

theorem coreOperator_intervalIntegral (hu : SpatialRegularity (.joint 0) 2 (Icc a b) u) (hab : a ≤ b)
    (x : ℝ^2) :
    coreOperator f D ω₀ U (fun y ↦ ∫ t in a..b, u t y) x =
      ∫ t in a..b, coreOperator f D ω₀ U (u t) x := by
  have hΔ := (hu.continuousOn_laplacian_time x).intervalIntegrable_of_Icc (μ := volume) hab
  have hBω : IntervalIntegrable (fun t ↦ ω₀ • aderiv (u t) x) volume a b :=
    ((hu.of_succ.continuousOn_aderiv_time x).const_smul ω₀).intervalIntegrable_of_Icc hab
  have hval := (hu.continuousOn_time x).intervalIntegrable_of_Icc (μ := volume) hab
  have hD := ((complexify D.toContinuousLinearMap).continuous.comp_continuousOn
    (hu.continuousOn_laplacian_time x)).intervalIntegrable_of_Icc (μ := volume) hab
  have hA := ((complexify (fderiv ℝ f (U x))).continuous.comp_continuousOn
    (hu.continuousOn_time x)).intervalIntegrable_of_Icc (μ := volume) hab
  dsimp only [Function.comp_def] at hD hA
  have heD := (complexify D.toContinuousLinearMap).intervalIntegral_comp_comm hΔ
  have heA := (complexify (fderiv ℝ f (U x))).intervalIntegral_comp_comm hval
  simp only [coreOperator, hu.laplacian_intervalIntegral hab x,
    hu.of_succ.aderiv_intervalIntegral hab x]
  rw [intervalIntegral.integral_add (hD.add hBω) hA,
    intervalIntegral.integral_add hD hBω, intervalIntegral.integral_smul, heD, heA]

/-- Integrating the rotating-frame resolvent commutes with the spatial operator. -/
theorem coreResolventSolution_of_integral {T M : ℝ} {α : ℕ} {μ : ℂ} {g : ℝ^2 → ComplexState H}
    (hT : 0 ≤ T) (hu : SpatialRegularity (.joint 0) 2 (Ici a) u)
    (hbound : ∀ t ∈ Icc a (a + T), ∀ x, ‖u t x‖ ≤ M * (1 + ‖x‖) ^ α)
    (he : ∀ x, (∫ t in a..a + T, coreOperator f D ω₀ U (u t) x - μ • u t x) = g x) :
    IsCoreResolventSolution f D ω₀ U α μ (fun x ↦ ∫ t in a..a + T, u t x) g := by
  refine ⟨(hu.movingIntegral hT).contDiff (mem_Ici.mpr le_rfl), ⟨M * T, fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [mul_right_comm]
    exact norm_movingIntegral_le (u := u) hT (fun t ht ↦ hbound t ht x)
  have hab := le_add_of_nonneg_right (a := a) hT
  have hr := hu.mono (show Icc a (a + T) ⊆ Ici a from Icc_subset_Ici_self)
  have hL := (continuousOn_coreOperator_time f D ω₀ U hr x).intervalIntegrable_of_Icc (μ := volume) hab
  have hval := ((hr.continuousOn_time x).const_smul μ).intervalIntegrable_of_Icc (μ := volume) hab
  change IntervalIntegrable (fun t ↦ μ • u t x) volume a (a + T) at hval
  have hh := he x
  rw [intervalIntegral.integral_sub hL hval, intervalIntegral.integral_smul,
    ← coreOperator_intervalIntegral f D ω₀ U hr hab x] at hh
  exact hh
end

namespace IsSmoothSpiral
variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}
variable (h : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)

variable (hw : ContDiff ℝ ∞ w)

/-! The actual linearized evolution in rotating spatial coordinates. -/
def rotatingPerturbation (u : BUC (ℝ^2) (ComplexState H)) (t : ℝ) (x : ℝ^2) : ComplexState H :=
  h.complexLaboratoryEvolution hp hw t 0 u (rotate (ω₀ * t) x)

theorem rotatingPerturbation_spatial_smooth (u : BUC (ℝ^2) (ComplexState H)) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (h.rotatingPerturbation hp hw u t) :=
  (h.complexLaboratoryEvolution_spatial_smooth hp hw ht u).comp
    (rotationIsometry (ω₀ * t)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff

theorem rotatingPerturbation_spaceTime_smooth (u : BUC (ℝ^2) (ComplexState H)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ^2 ↦ h.rotatingPerturbation hp hw u p.1 p.2)
      (Ioi 0 ×ˢ univ) := by
  have hr : ContDiff ℝ ∞ (fun p : ℝ × ℝ^2 ↦ rotate (ω₀ * p.1) p.2) := by
    simpa only [neg_neg, id_eq] using! contDiff_rotating_profile (U := id) contDiff_id (-ω₀)
  have hF := h.complexLaboratoryEvolution_spaceTime_smooth hp hw u
  exact hF.comp (contDiff_fst.prodMk hr).contDiffOn (fun p hp ↦ ⟨hp.1, mem_univ _⟩)

theorem rotatingPerturbation_hasDerivAt
    (u : BUC (ℝ^2) (ComplexState H)) {t : ℝ} (ht : 0 < t) (x : ℝ^2) :
    HasDerivAt (fun s ↦ h.rotatingPerturbation hp hw u s x)
      (coreOperator f D ω₀ U (h.rotatingPerturbation hp hw u t) x) t := by
  have hF := h.complexLaboratoryEvolution_spaceTime_smooth hp hw u
  have hdiff := (hF.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
    (show (t, rotate (ω₀ * t) x) ∈ Ioi 0 ×ˢ (univ : Set (ℝ^2)) from ⟨ht, mem_univ _⟩))).differentiableAt
      (by simp)
  have hd := hasDerivAt_rotating_field x hdiff
    (h.complexLaboratoryEvolution_hasDerivAt hp hw ht u (rotate (ω₀ * t) x))
  have hs := h.complexLaboratoryEvolution_spatial_smooth hp hw ht u
  apply hd.congr_deriv
  unfold coreOperator rotatingPerturbation
  rw [laplacian_comp_rotate (hs.of_le (by simp)), aderiv_comp_rotate (hs.differentiable (by simp))]
  simp only [neg_mul, rotate_neg_rotate]
  abel

/-! Smooth periodic profiles obtained from eigenvectors of the period map. -/
def floquetProfile (μ : ℂ) (u : BUC (ℝ^2) (ComplexState H)) (t : ℝ) (x : ℝ^2) : ComplexState H :=
  Complex.exp (-μ * (t : ℂ)) • h.rotatingPerturbation hp hw u t x

theorem floquetProfile_spaceTime_smooth (μ : ℂ) (u : BUC (ℝ^2) (ComplexState H)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ^2 ↦ h.floquetProfile hp hw μ u p.1 p.2)
      (Ioi 0 ×ˢ univ) := by
  have he : ContDiff ℝ ∞ (fun p : ℝ × ℝ^2 ↦ Complex.exp (-μ * (p.1 : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  exact he.contDiffOn.smul (h.rotatingPerturbation_spaceTime_smooth hp hw u)

theorem floquetProfile_hasDerivAt
    (μ : ℂ) (u : BUC (ℝ^2) (ComplexState H)) {t : ℝ} (ht : 0 < t) (x : ℝ^2) :
    HasDerivAt (fun s ↦ h.floquetProfile hp hw μ u s x)
      (coreOperator f D ω₀ U (h.floquetProfile hp hw μ u t) x - μ • h.floquetProfile hp hw μ u t x) t := by
  have hi : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
    simpa using! (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
  have he := (hi.const_mul (-μ)).cexp
  have hd := he.smul (h.rotatingPerturbation_hasDerivAt hp hw u ht x)
  have hL := congrFun (coreOperator_smul f D ω₀ U (Complex.exp (-μ * (t : ℂ)))
    ((h.rotatingPerturbation_spatial_smooth hp hw u ht).of_le (by simp))) x
  change coreOperator f D ω₀ U (h.floquetProfile hp hw μ u t) x =
    Complex.exp (-μ * (t : ℂ)) • coreOperator f D ω₀ U (h.rotatingPerturbation hp hw u t) x at hL
  apply hd.congr_deriv
  rw [hL]
  simp only [floquetProfile, mul_one, smul_smul, mul_neg, neg_smul, sub_eq_add_neg]
  rw [mul_comm μ, add_comm]

variable {η : ℝ} (hη : 0 ≤ η)

/-! Rotating Floquet profiles for data in the weighted completion. -/
def weightedFloquetProfile
    (μ : ℂ) (u : WeightedSpace (ℝ^2) H hη) (t : ℝ) (x : ℝ^2) : ComplexState H :=
  Complex.exp (-μ * (t : ℂ)) • WeightedSpace.evaluation hη (rotate (ω₀ * t) x)
    (h.weightedLaboratoryEvolution hp hw hη t 0 u)

theorem weightedFloquetProfile_inclusion
    (μ : ℂ) (u : BUC (ℝ^2) (ComplexState H)) {t : ℝ} (ht : 0 ≤ t) :
    h.weightedFloquetProfile hp hw hη μ (WeightedSpace.inclusion hη u) t =
      h.floquetProfile hp hw μ u t := by
  funext x
  rw [weightedFloquetProfile, h.weightedLaboratoryEvolution_inclusion hp hw hη ht,
    WeightedSpace.evaluation_inclusion]
  rfl

theorem continuous_weightedFloquetProfile_data (μ : ℂ) (t : ℝ) (x : ℝ^2) :
    Continuous (fun u ↦ h.weightedFloquetProfile hp hw hη μ u t x) :=
  (((WeightedSpace.evaluation hη (rotate (ω₀ * t) x)).continuous.comp
    (h.weightedLaboratoryEvolution hp hw hη t 0).continuous)).const_smul (Complex.exp (-μ * (t : ℂ)))

theorem weightedFloquetProfile_bound (μ : ℂ) (b : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u, ∀ t ∈ Icc 0 b, ∀ x,
      ‖h.weightedFloquetProfile hp hw hη μ u t x‖ ≤ C * ‖u‖ * Real.exp (η * ‖x‖) := by
  obtain ⟨A, hA, ha⟩ := h.weightedLaboratoryEvolution_bound_slab hp hw hη 0 b
  obtain ⟨B, hb⟩ := (isCompact_Icc : IsCompact (Icc 0 b)).exists_bound_of_continuousOn
    (show Continuous (fun t : ℝ ↦ Complex.exp (-μ * (t : ℂ))) by fun_prop).continuousOn
  refine ⟨max B 0 * A, by positivity, fun u t ht x ↦ ?_⟩
  rw [weightedFloquetProfile, norm_smul]
  apply (mul_le_mul ((hb t ht).trans (le_max_left B 0))
    (WeightedSpace.norm_evaluation_le hη _ _) (norm_nonneg _) (le_max_right B 0)).trans
  rw [norm_rotate, ← mul_assoc, mul_assoc (max B 0) A]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((h.weightedLaboratoryEvolution hp hw hη t 0).le_of_opNorm_le (ha t ht) u)
    (le_max_right B 0)) (Real.exp_pos _).le

/-- Polynomial growth of the initial datum persists on every bounded time interval.
The Gaussian localization estimate can be centered at the evaluation point, even
for data in the completion, by accounting for the weighted approximation error. -/
theorem weightedFloquetProfile_polynomial (μ : ℂ) (b : ℝ)
    (u : WeightedSpace (ℝ^2) H hη) {α : ℕ}
    (hu : ∃ C, ∀ x, ‖WeightedSpace.evaluation hη x u‖ ≤ C * (1 + ‖x‖) ^ α) :
    ∃ C, ∀ t ∈ Icc 0 b, ∀ x,
      ‖h.weightedFloquetProfile hp hw hη μ u t x‖ ≤ C * (1 + ‖x‖) ^ α := by
  obtain ⟨C, hc⟩ := hu
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hc 0)
  obtain ⟨A, hA, ha⟩ := exists_polynomial_exponential_bound zero_lt_one α
  obtain ⟨B, hb⟩ := (isCompact_Icc : IsCompact (Icc 0 b)).exists_bound_of_continuousOn
    (show Continuous (fun t : ℝ ↦ Complex.exp (-μ * (t : ℂ))) by fun_prop).continuousOn
  let d := 2 * (η + 1) ^ 2 * ↑hp.heatSpread +
    ↑hp.heatBound * ‖h.periodicReactionOperator hp.smooth hw‖
  let F := 2 * (↑hp.heatBound * Real.exp (d * b))
  have hF : 0 ≤ F := by unfold F; positivity
  refine ⟨max B 0 * F * (A * C), fun t ht x ↦ ?_⟩
  let y := rotate (ω₀ * t) x
  let E := WeightedSpace.evaluation (H := H) hη y
  let L := h.weightedLaboratoryEvolution hp hw hη t 0
  let M := A * C * (1 + ‖x‖) ^ α
  have hM : 0 ≤ M := by unfold M; positivity
  have hη' := add_nonneg hη zero_le_one
  let a := BUC.radialWeight hη' y
  have bound (z : ℝ^2) : ‖a z‖ * ‖WeightedSpace.evaluation hη z u‖ ≤ M := by
    have hz : 1 + ‖z‖ ≤ (1 + dist z y) * (1 + ‖x‖) := by
      have hh := norm_le_norm_add_const_of_dist_le (a := z) (b := y) le_rfl
      rw [show ‖y‖ = ‖x‖ from norm_rotate _ _] at hh
      nlinarith [mul_nonneg (dist_nonneg (x := z) (y := y)) (norm_nonneg x)]
    have he : ‖a z‖ ≤ Real.exp (-1 * dist z y) := by
      rw [BUC.radialWeight_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hη (dist_nonneg (x := z) (y := y))])
    apply (mul_le_mul he ((hc z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hz α) hC)) (norm_nonneg _) (by positivity)).trans
    rw [mul_pow]
    unfold M
    convert mul_le_mul_of_nonneg_right (ha (dist z y) dist_nonneg)
      (show 0 ≤ C * (1 + ‖x‖) ^ α by positivity) using 1 <;> ring
  have est (v : WeightedSpace (ℝ^2) H hη) : ‖E (L v)‖ ≤
      F * (M + Real.exp (η * ‖y‖) * ‖v - u‖) := by
    refine (WeightedSpace.denseRange_inclusion hη).induction ?_
      (isClosed_le (E.continuous.comp L.continuous).norm (by fun_prop)) v
    rintro _ ⟨g, rfl⟩
    have hv := WeightedSpace.norm_localized_inclusion hη u y hM bound g
    have ht' := ht.1
    unfold E L
    rw [h.weightedLaboratoryEvolution_inclusion hp hw hη ht', WeightedSpace.evaluation_inclusion]
    apply le_trans _ (mul_le_mul_of_nonneg_left hv hF)
    have he := (BUC.complexScalarAction a (h.complexLaboratoryEvolution hp hw t 0 g)).norm_apply_le y
    simp only [BUC.complexScalarAction_apply, a, BUC.radialWeight_apply, dist_self,
      mul_zero, neg_zero, Real.exp_zero, one_smul] at he
    apply he.trans
    unfold F
    apply BUC.norm_weighted_complexifyOperatorC_le _ _ (by positivity)
    intro v
    rw [mul_right_comm (hp.heatBound : ℝ)]
    apply (h.norm_weighted_laboratoryEvolution_le hp hw _ (BUC.radialWeight_ratio hη' y) ht' v).trans
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ d by unfold d; positivity))) (by positivity)
  have he := est u
  rw [sub_self, norm_zero, mul_zero, add_zero] at he
  rw [weightedFloquetProfile, norm_smul]
  apply (mul_le_mul ((hb t ht).trans (le_max_left B 0)) he (norm_nonneg _)
    (le_max_right B 0)).trans_eq
  unfold M
  ring

theorem weightedFloquetProfile_add_period (μ : ℂ) (u : WeightedSpace (ℝ^2) H hη)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ^2) :
    h.weightedFloquetProfile hp hw hη μ u (t + rotationPeriod ω₀) x =
      (Complex.exp (μ * (rotationPeriod ω₀ : ℂ)))⁻¹ •
        h.weightedFloquetProfile hp hw hη μ (h.weightedPeriodMap hp hw hη u) t x := by
  have hr := rotate_positive_time_periodic ω₀ x t
  dsimp only at hr
  unfold weightedFloquetProfile
  rw [hr, h.weightedLaboratoryEvolution_add_period hp hw hη ht u, Complex.ofReal_add,
    mul_add, Complex.exp_add, neg_mul μ (rotationPeriod ω₀ : ℂ), Complex.exp_neg, mul_comm, mul_smul]

theorem weightedFloquetProfile_periodic {z μ : ℂ} {u : WeightedSpace (ℝ^2) H hη}
    (hu : h.weightedPeriodMap hp hw hη u = z • u)
    (hexp : Complex.exp (μ * (rotationPeriod ω₀ : ℂ)) = z)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ^2) :
    h.weightedFloquetProfile hp hw hη μ u (t + rotationPeriod ω₀) x =
      h.weightedFloquetProfile hp hw hη μ u t x := by
  rw [h.weightedFloquetProfile_add_period hp hw hη μ u ht, hu, ← hexp]
  unfold weightedFloquetProfile
  rw [map_smul, map_smul, smul_comm (Complex.exp (-μ * (t : ℂ))),
    inv_smul_smul₀ (Complex.exp_ne_zero _)]

/-! Regularity of weighted profiles in smooth positive-time coordinates. -/

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {τ : V → ℝ}
variable {p : V → ℝ^2}

omit [ProperSpace V] in
private theorem smooth_floquet_data (μ : ℂ)
    (ht : ContDiff ℝ ∞ τ) (hp' : ContDiff ℝ ∞ p) (hpos : ∀ y, 0 < τ y) :
    SmoothLinearFamily (fun u y ↦ h.floquetProfile hp hw μ u (τ y) (p y)) := by
  constructor
  · intro y
    let A := (BUC.evaluation (E := ComplexState H) (rotate (ω₀ * τ y) (p y))).comp
      ((h.complexLaboratoryEvolution hp hw (τ y) 0).restrictScalars ℝ)
    exact ⟨Complex.exp (-μ * (τ y : ℂ)) • A, fun _ ↦ rfl⟩
  · intro u
    have hc := (h.floquetProfile_spaceTime_smooth hp hw μ u).comp_contDiff
      (ht.prodMk hp') (fun y ↦ ⟨hpos y, mem_univ _⟩)
    exact hc

theorem floquetProfile_smoothWeightedFamily (μ : ℂ)
    (ht : ContDiff ℝ ∞ τ) (hp' : ContDiff ℝ ∞ p) (hpos : ∀ y, 0 < τ y) :
    SmoothWeightedFamily (fun u y ↦ h.floquetProfile hp hw μ u (τ y) (p y)) := by
  refine ⟨h.smooth_floquet_data hp hw μ ht hp' hpos, ?_⟩
  intro η hη R
  obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn
    ht.continuous.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn
    hp'.continuous.continuousOn
  obtain ⟨C, hC, hbound⟩ := h.weightedFloquetProfile_bound hp hw hη μ b
  refine ⟨C * Real.exp (η * M), by positivity, fun u y hy ↦ ?_⟩
  have hty : τ y ∈ Icc 0 b := ⟨(hpos y).le, (le_abs_self _).trans (hb y hy)⟩
  rw [← h.weightedFloquetProfile_inclusion hp hw hη μ u hty.1, ← WeightedSpace.norm_inclusion hη,
    mul_right_comm C]
  exact (hbound _ _ hty _).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM y hy) hη)) (by positivity))

theorem weightedFloquetProfile_parametric (μ : ℂ)
    (ht : ContDiff ℝ ∞ τ) (hp' : ContDiff ℝ ∞ p) (hpos : ∀ y, 0 < τ y) :
    let G := fun u y ↦ h.weightedFloquetProfile hp hw hη μ u (τ y) (p y)
    (∀ u, ContDiff ℝ ∞ (G u)) ∧ (∀ y, Continuous (fun u ↦ fderiv ℝ (G u) y)) ∧
      ∀ y, Continuous (fun u ↦ fderiv ℝ (fderiv ℝ (G u)) y) := by
  intro G
  exact WeightedSpace.smooth_extension hη (g := G)
    (h.floquetProfile_smoothWeightedFamily hp hw μ ht hp' hpos)
    (fun y ↦ h.continuous_weightedFloquetProfile_data hp hw hη μ (τ y) (p y))
    (fun u ↦ funext fun y ↦ congrFun
      (h.weightedFloquetProfile_inclusion hp hw hη μ u (hpos y).le) (p y))

theorem weightedFloquetProfile_spaceTime_smooth (μ : ℂ) (u : WeightedSpace (ℝ^2) H hη) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ^2 ↦ h.weightedFloquetProfile hp hw hη μ u q.1 q.2)
      (Ioi 0 ×ˢ univ) := by
  have hg := (h.weightedFloquetProfile_parametric hp hw hη μ
    (τ := fun q : ℝ × ℝ^2 ↦ Real.exp q.1) (p := Prod.snd)
    (Real.contDiff_exp.comp contDiff_fst) contDiff_snd (fun _ ↦ Real.exp_pos _)).1 u
  have hl : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ^2 ↦ (Real.log q.1, q.2)) (Ioi 0 ×ˢ univ) :=
    (contDiffOn_fst.log (fun (q : ℝ × ℝ^2)
    (hq : q ∈ Ioi 0 ×ˢ univ) ↦ (show 0 < q.1 from hq.1).ne')).prodMk contDiffOn_snd
  apply (hg.comp_contDiffOn hl).congr
  intro q hq
  simp only [Function.comp_apply, Real.exp_log (show 0 < q.1 from hq.1)]

theorem continuous_coreOperator_weightedFloquetProfile (μ : ℂ) {t : ℝ} (ht : 0 < t) (x : ℝ^2) :
    Continuous (fun u ↦ coreOperator f D ω₀ U (h.weightedFloquetProfile hp hw hη μ u t) x) := by
  have hs := h.weightedFloquetProfile_parametric hp hw hη μ
    (τ := fun _ : ℝ^2 ↦ t) (p := id) contDiff_const contDiff_id (fun _ ↦ ht)
  have hc := (complexify D.toContinuousLinearMap).continuous.comp
    (BUC.hessianTrace.continuous.comp (hs.2.2 x))
  have ha := ((hs.2.1 x).clm_apply (continuous_const (y := !₂[-x 1, x 0]))).const_smul ω₀
  have hf := (complexify (fderiv ℝ f (U x))).continuous.comp
    (h.continuous_weightedFloquetProfile_data hp hw hη μ t x)
  simp only [coreOperator, ← BUC.hessianTrace_fderiv, aderiv]
  exact (hc.add ha).add hf

open Filter Topology in
theorem weightedFloquetProfile_hasDerivAt (μ : ℂ) (u : WeightedSpace (ℝ^2) H hη)
    {t : ℝ} (ht : 0 < t) (x : ℝ^2) :
    HasDerivAt (fun s ↦ h.weightedFloquetProfile hp hw hη μ u s x)
      (coreOperator f D ω₀ U (h.weightedFloquetProfile hp hw hη μ u t) x -
        μ • h.weightedFloquetProfile hp hw hη μ u t x) t := by
  let G := fun v s ↦ h.weightedFloquetProfile hp hw hη μ v (Real.exp s) x
  let B := fun v ↦ fderiv ℝ (G v) (Real.log t) t⁻¹
  have hs := h.weightedFloquetProfile_parametric hp hw hη μ
    (τ := Real.exp) (p := fun _ ↦ x) Real.contDiff_exp contDiff_const Real.exp_pos
  have hc : Continuous B := (hs.2.1 (Real.log t)).clm_apply continuous_const
  have hd (v : WeightedSpace (ℝ^2) H hη) :
      HasDerivAt (fun s ↦ h.weightedFloquetProfile hp hw hη μ v s x) (B v) t := by
    have hg : Differentiable ℝ (G v) := (hs.1 v).differentiable (by simp)
    apply ((hg (Real.log t)).hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_log ht.ne')).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hst
    simp only [Function.comp_apply, G, Real.exp_log hst]
  suffices he : B u = coreOperator f D ω₀ U (h.weightedFloquetProfile hp hw hη μ u t) x -
      μ • h.weightedFloquetProfile hp hw hη μ u t x by rw [← he]; exact hd u
  refine (WeightedSpace.denseRange_inclusion hη).induction ?_ (isClosed_eq hc
    ((h.continuous_coreOperator_weightedFloquetProfile hp hw hη μ ht x).sub
      ((h.continuous_weightedFloquetProfile_data hp hw hη μ t x).const_smul μ))) u
  rintro _ ⟨v, rfl⟩
  rw [h.weightedFloquetProfile_inclusion hp hw hη μ v ht.le]
  apply (hd _).unique
  apply (h.floquetProfile_hasDerivAt hp hw μ v ht x).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hst
  rw [h.weightedFloquetProfile_inclusion hp hw hη μ v hst.le]
end

/-! Weighted period-map eigenvectors give solutions of the core resolvent equation. -/
def weightedFloquetIntegral (μ : ℂ) (u : WeightedSpace (ℝ^2) H hη) (a b : ℝ) (x : ℝ^2) :
    ComplexState H := ∫ t in a..b, h.weightedFloquetProfile hp hw hη μ u t x

theorem weightedFloquetProfile_regular (μ : ℂ) (u : WeightedSpace (ℝ^2) H hη)
    {a : ℝ} (ha : 0 < a) :
    SpatialRegularity (.joint 0) 2 (Ici a) (h.weightedFloquetProfile hp hw hη μ u) :=
  (SpatialRegularity.of_contDiffOn isOpen_Ioi
    (h.weightedFloquetProfile_spaceTime_smooth hp hw hη μ u) 0 2).mono (fun _ ht ↦ ha.trans_le ht)

/-- For arbitrary data, one period gives the resolvent with the endpoint difference
as source. This includes both eigenvectors and generalized eigenvectors. -/
theorem weightedFloquetIntegral_resolventSolution (μ : ℂ) (u : WeightedSpace (ℝ^2) H hη)
    {α : ℕ} (hg : ∃ C, ∀ x, ‖WeightedSpace.evaluation hη x u‖ ≤ C * (1 + ‖x‖) ^ α)
    {a : ℝ} (ha : 0 < a) :
    IsCoreResolventSolution f D ω₀ U α μ
      (h.weightedFloquetIntegral hp hw hη μ u a (a + rotationPeriod ω₀))
      (fun x ↦ h.weightedFloquetProfile hp hw hη μ u (a + rotationPeriod ω₀) x -
        h.weightedFloquetProfile hp hw hη μ u a x) := by
  obtain ⟨C, hbound⟩ := h.weightedFloquetProfile_polynomial hp hw hη μ (a + rotationPeriod ω₀) u hg
  have hr := h.weightedFloquetProfile_regular hp hw hη μ u ha
  have hT := (rotationPeriod_pos ω₀).le
  refine coreResolventSolution_of_integral f D ω₀ U hT hr
    (fun t ht ↦ hbound t ⟨ha.le.trans ht.1, ht.2⟩) (fun x ↦ ?_)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [uIcc_of_le (le_add_of_nonneg_right hT)] at ht
    exact h.weightedFloquetProfile_hasDerivAt hp hw hη μ u (ha.trans_le ht.1) x
  exact (((continuousOn_coreOperator_time f D ω₀ U hr x).sub
    ((hr.continuousOn_time x).const_smul μ)).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      (le_add_of_nonneg_right hT)

end IsSmoothSpiral

namespace IsSmoothSpiral
variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}
variable (h : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)
section
variable (hw : ContDiff ℝ ∞ w)
variable {η : ℝ} (hη : 0 ≤ η)

theorem weightedFloquetIntegral_fourierCoeffOn (μ : ℂ) (u : WeightedSpace (ℝ^2) H hη)
    (a : ℝ) (j : ℤ) (x : ℝ^2) :
    AddCircle.fourierCoeffOn (lt_add_of_pos_right a (rotationPeriod_pos ω₀))
      (fun t ↦ h.weightedFloquetProfile hp hw hη μ u t x) j =
        (1 / rotationPeriod ω₀) • h.weightedFloquetIntegral hp hw hη
          (μ + Complex.I * (periodFrequency (rotationPeriod ω₀) j : ℂ)) u a (a + rotationPeriod ω₀) x := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp only [add_sub_cancel_left]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [fourier_neg_eq_exp_periodFrequency]
  simp only [weightedFloquetProfile, smul_smul, ← Complex.exp_add]
  congr 2
  ring_nf

theorem weightedFloquetProfile_at_period (μ : ℂ) (u : WeightedSpace (ℝ^2) H hη) (x : ℝ^2) :
    h.weightedFloquetProfile hp hw hη μ u (rotationPeriod ω₀) x =
      Complex.exp (-μ * (rotationPeriod ω₀ : ℂ)) •
        WeightedSpace.evaluation hη x (h.weightedPeriodMap hp hw hη u) := by
  have hr := rotate_positive_time_periodic ω₀ x 0
  simp only [zero_add, mul_zero, rotate_zero] at hr
  rw [weightedFloquetProfile, hr]
  rfl

/-- Reconstruct a period-map eigenvector from its Floquet coefficients.
Fourier uniqueness on finite spatial samples suffices for a finite-dimensional target. -/
theorem weightedPeriodMap_eigenvector_mem {z : ℂ} {u : WeightedSpace (ℝ^2) H hη}
    (hu : h.weightedPeriodMap hp hw hη u = z • u) (hz : 1 ≤ ‖z‖)
    (hg : ∃ C, ∀ x, ‖WeightedSpace.evaluation hη x u‖ ≤ C * (1 + ‖x‖) ^ (0 : ℕ))
    (S : Submodule ℂ (ℝ^2 → ComplexState H)) [FiniteDimensional ℂ S]
    (hmem : ∀ μ : ℂ, 0 ≤ μ.re → Complex.exp (μ * (rotationPeriod ω₀ : ℂ)) = z →
      ∀ {a : ℝ}, 0 < a →
        let p := h.weightedFloquetIntegral hp hw hη μ u a (a + rotationPeriod ω₀)
        IsCoreResolventSolution f D ω₀ U 0 μ p 0 → p ∈ S) :
    (fun x ↦ WeightedSpace.evaluation hη x u) ∈ S := by
  let T := rotationPeriod ω₀
  let a := T / 2
  have hT : 0 < T := rotationPeriod_pos ω₀
  have ha : 0 < a := half_pos hT
  obtain ⟨μ, hμ, hexp⟩ := exists_nonnegative_floquetExponent hT hz
  let V := h.weightedFloquetProfile hp hw hη μ u
  have hcoeff (j : ℤ) : (fun x ↦ AddCircle.fourierCoeffOn (lt_add_of_pos_right a hT)
      (fun t ↦ V t x) j) ∈ S := by
    have he := (exp_add_periodFrequency hT μ j).trans hexp
    have hres := h.weightedFloquetIntegral_resolventSolution hp hw hη
      (μ + Complex.I * (periodFrequency T j : ℂ)) u hg ha
    simp only [h.weightedFloquetProfile_periodic hp hw hη hu he ha.le, sub_self] at hres
    have hj := hmem _ (by simpa using hμ) he ha hres
    simp only [V, T, h.weightedFloquetIntegral_fourierCoeffOn hp hw hη μ u]
    exact S.smul_mem (((1 / T : ℝ) : ℂ)) hj
  have hm := mem_of_fourierCoeffOn_mem S (lt_add_of_pos_right a hT) (u := V)
    (fun x ↦ ((h.weightedFloquetProfile_regular hp hw hη μ u ha).continuousOn_time x).mono
      Icc_subset_Ici_self)
    hcoeff (show T ∈ Ioc a (a + T) from ⟨half_lt_self hT, (lt_add_of_pos_left T ha).le⟩)
  have he : V T = fun x ↦ WeightedSpace.evaluation hη x u := by
    funext x
    rw [show V T x = _ from h.weightedFloquetProfile_at_period hp hw hη μ u x,
      hu, map_smul, neg_mul, Complex.exp_neg, hexp, inv_smul_smul₀]
    exact hexp ▸ Complex.exp_ne_zero _
  exact he ▸ hm

variable (hc : IsStableCore f D ω₀ U) (hg : h.HasModeGrowth hp hw hη)

/-- On a Jordan chain the endpoint difference is the eigenprofile. Integrate
over a second period to obtain the corresponding generalized resolvent solution. -/
theorem exists_weightedJordan_resolventSolution {μ : ℂ} {u v : WeightedSpace (ℝ^2) H hη}
    (hv : h.weightedPeriodMap hp hw hη v = v + u)
    (hg : ∃ C, ∀ x, ‖WeightedSpace.evaluation hη x v‖ ≤ C * (1 + ‖x‖) ^ (1 : ℕ))
    (hexp : Complex.exp (μ * (rotationPeriod ω₀ : ℂ)) = 1) {a : ℝ} (ha : 0 < a) :
    ∃ q, IsCoreResolventSolution f D ω₀ U 1 μ q
      (h.weightedFloquetIntegral hp hw hη μ u a (a + rotationPeriod ω₀)) := by
  let T := rotationPeriod ω₀
  have hT : 0 ≤ T := (rotationPeriod_pos ω₀).le
  have hr := (h.weightedFloquetProfile_regular hp hw hη μ v ha).movingIntegral hT
  obtain ⟨C, hb⟩ := h.weightedFloquetProfile_polynomial hp hw hη μ (a + T + T) v hg
  refine ⟨_, coreResolventSolution_of_integral f D ω₀ U hT hr (M := C * T) ?_ ?_⟩
  · intro t ht x
    rw [mul_right_comm]
    exact norm_movingIntegral_le (u := h.weightedFloquetProfile hp hw hη μ v) hT fun r hr ↦
      hb r ⟨ha.le.trans (ht.1.trans hr.1), hr.2.trans (add_le_add_left ht.2 _)⟩ x
  intro x
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (le_add_of_nonneg_right hT)] at ht
  have ht₀ := ha.trans_le ht.1
  apply (h.weightedFloquetIntegral_resolventSolution hp hw hη μ v hg ht₀).equation x |>.trans
  rw [h.weightedFloquetProfile_add_period hp hw hη μ v ht₀.le, hv, hexp, inv_one, one_smul]
  simp [weightedFloquetProfile, smul_add]

include hc hg

theorem weightedPeriodMap_no_neutral_jordan
    {u v : WeightedSpace (ℝ^2) H hη} (hu : h.weightedPeriodMap hp hw hη u = u)
    (hv : h.weightedPeriodMap hp hw hη v = v + u) : u = 0 := by
  have hue : h.weightedPeriodMap hp hw hη u = (1 : ℂ) • u := by simpa using hu
  have he : (fun x ↦ WeightedSpace.evaluation hη x u) ∈ (⊥ : Submodule ℂ (ℝ^2 → ComplexState H)) := by
    apply h.weightedPeriodMap_eigenvector_mem hp hw hη hue (by simp) (hg.bounded hue (by simp))
    intro μ hμ hexp a ha p hres
    obtain ⟨q, hq⟩ := h.exists_weightedJordan_resolventSolution hp hw hη hv (hg.linear hu hv) hexp ha
    exact (hc _ _ q hμ hres).2 hq
  apply WeightedSpace.ext
  intro x
  rw [show WeightedSpace.evaluation (H := H) hη x 0 = 0 by simp [WeightedSpace.evaluation_apply]]
  change (fun x ↦ WeightedSpace.evaluation hη x u) = (0 : ℝ^2 → ComplexState H) at he
  exact congrFun he x

/-! Reconstruction of weighted neutral modes in the symmetry space. -/
theorem weightedPeriodMap_eigenvector_mem_symmetry {z : ℂ} {u : WeightedSpace (ℝ^2) H hη}
    (hu : h.weightedPeriodMap hp hw hη u = z • u) (hz : 1 ≤ ‖z‖) :
    (fun x ↦ WeightedSpace.evaluation hη x u) ∈ coreSymmetrySubspace U := by
  have : FiniteDimensional ℂ (coreSymmetrySubspace U) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  apply h.weightedPeriodMap_eigenvector_mem hp hw hη hu hz (hg.bounded hu hz)
  intro μ hμ _ a _ p hres
  exact (hc _ _ 0 hμ hres).1

theorem weightedPeriodMap_neutral_mem_symmetry {u : WeightedSpace (ℝ^2) H hη}
    (hu : h.weightedPeriodMap hp hw hη u = u) :
    (fun x ↦ WeightedSpace.evaluation hη x u) ∈ coreSymmetrySubspace U :=
  h.weightedPeriodMap_eigenvector_mem_symmetry hp hw hη hc hg (z := 1) (by simpa using hu) (by simp)

theorem finiteDimensional_weightedPeriodMap_neutral_kernel :
    FiniteDimensional ℂ (LinearMap.ker (h.weightedPeriodMap hp hw hη - 1).toLinearMap) := by
  let S := coreSymmetrySubspace U
  let : FiniteDimensional ℂ S := by
    unfold S coreSymmetrySubspace
    exact FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  let N := LinearMap.ker (h.weightedPeriodMap hp hw hη - 1).toLinearMap
  let F : N →ₗ[ℂ] S :=
    { toFun := fun u ↦ ⟨fun x ↦ WeightedSpace.evaluation hη x u.val,
        h.weightedPeriodMap_neutral_mem_symmetry hp hw hη hc hg (sub_eq_zero.mp u.property)⟩
      map_add' := fun u v ↦ Subtype.ext (funext fun x ↦
        (WeightedSpace.evaluation hη x).map_add u.val v.val)
      map_smul' := fun a u ↦ Subtype.ext (funext fun x ↦
        (WeightedSpace.evaluation hη x).map_smul a u.val) }
  apply FiniteDimensional.of_injective F
  intro u v huv
  exact Subtype.ext (WeightedSpace.ext hη (congrFun (congrArg Subtype.val huv)))
end

variable (hw : IsStableOutgoingWaveTrain f D K ((m : ℝ) * ω₀) w) (hc : IsStableCore f D ω₀ U)

variable (hfix : ∀ p, h.realPeriodMap hp hw.smooth (h.symmetryTangent hp hw.smooth p) =
  h.symmetryTangent hp hw.smooth p)

variable (hcomp : (fun θ ↦ realToComplex (deriv w θ)) ≠ 0 → h.HasLinearComparison hp hw)

include hfix in
/-- Complex symmetry generators lift to fixed vectors of the unweighted period map. -/
theorem lift_symmetry {η : ℝ} (hη : 0 ≤ η) (v : WeightedSpace (ℝ^2) H hη)
    (hv : (fun x ↦ WeightedSpace.evaluation hη x v) ∈ coreSymmetrySubspace U) :
    ∃ u, WeightedSpace.inclusion hη u = v ∧ h.periodMap hp hw.smooth u = u := by
  let J (p : ℝ × ℝ^2) := BUC.complexOfParts (h.symmetryTangent hp hw.smooth p) 0
  have hj (p) : h.periodMap hp hw.smooth (J p) = J p := by
    unfold J
    rw [← h.complexify_realPeriodMap, BUC.complexifyOperator_real_data, hfix]
  obtain ⟨a, b, c, he⟩ := mem_coreSymmetrySubspace_iff.mp hv
  refine ⟨a • J (1, 0) + b • J (0, -!₂[1, 0]) + c • J (0, -!₂[0, 1]), ?_, ?_⟩
  · apply WeightedSpace.ext hη
    intro x
    rw [WeightedSpace.evaluation_inclusion, ← congrFun he x]
    simp [J, BUC.complexOfParts_zero, coreSymmetryCombination, coreRotationMode, coreTranslationMode]
  · rw [map_add, map_add, map_smul, map_smul, map_smul, hj, hj, hj]

include hc hfix hcomp in
/-- Use the ordinary supremum norm for constant waves. A positive weight
exponent is only needed when the wave has a nonzero phase mode. -/
theorem exists_weighted_periodMap_projection_decay :
    ∃ η : ℝ, ∃ hη : 0 ≤ η, (0 < η → (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) ∧
    ∃ P : BUC (ℝ^2) (ComplexState H) →L[ℂ] BUC (ℝ^2) (ComplexState H),
      h.periodMap hp hw.smooth * P = P ∧ P * h.periodMap hp hw.smooth = P ∧
      (∀ u, h.periodMap hp hw.smooth u = u → P u = u) ∧
      (∀ u, h.periodMap hp hw.smooth u = u → (u : ℝ^2 → ComplexState H) ∈ coreSymmetrySubspace U) ∧
      (∃ M ≥ (0 : ℝ), ∀ u, ‖P u‖ ≤ M * ‖WeightedSpace.inclusion hη u‖) ∧
      ∃ C > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ j : ℕ, ∀ u,
        ‖WeightedSpace.inclusion hη ((h.periodMap hp hw.smooth ^ j * (1 - P)) u)‖ ≤
          C * r ^ j * ‖WeightedSpace.inclusion hη u‖ := by
  obtain ⟨η, hη, _, hphase, j, hj, he, K', hK', hb⟩ :=
    h.exists_weightedPeriodMap_compact_approximation hp hw zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
  have hs : h.HasModeGrowth hp hw.smooth hη := by
    rcases hη.eq_or_lt with hz | hpos
    · subst η
      constructor
      · intro z u _ _
        refine ⟨‖u‖, fun x ↦ ?_⟩
        simpa only [zero_mul, Real.exp_zero, pow_zero] using WeightedSpace.norm_evaluation_le hη x u
      · intro u v _ _
        refine ⟨‖v‖, fun x ↦ ?_⟩
        have hh := WeightedSpace.norm_evaluation_le hη x v
        simp only [zero_mul, Real.exp_zero, mul_one] at hh
        simpa only [pow_one] using hh.trans (le_mul_of_one_le_right (norm_nonneg v)
          (le_add_of_nonneg_right (a := (1 : ℝ)) (norm_nonneg x)))
    exact h.exterior_mode_growth hp hw (hcomp (hphase hpos)) hpos hj he
  let B := h.weightedPeriodMap hp hw.smooth hη
  let A := h.periodMap hp hw.smooth
  let i := WeightedSpace.inclusion (V := ℝ^2) (H := H) hη
  have hAB : ∀ u, B (i u) = i (A u) := h.weightedPeriodMap_inclusion hp hw.smooth hη
  let : FiniteDimensional ℂ (LinearMap.ker (B - 1).toLinearMap) :=
    h.finiteDimensional_weightedPeriodMap_neutral_kernel hp hw.smooth hη hc hs
  obtain ⟨Q, _, _, hBQ, hQB, hfixQ, C, hC, r, hr, hdecay⟩ :=
    exists_neutral_projection_and_power_decay B hj K' hK' (lt_of_le_of_lt hb (by norm_num))
      (fun z hz v heig hnon ↦ by
        obtain ⟨u, rfl, hu⟩ := h.lift_symmetry hp hw hfix hη v
          (h.weightedPeriodMap_eigenvector_mem_symmetry hp hw.smooth hη hc hs heig hz)
        have he : z • i u = i u := heig.symm.trans ((hAB u).trans (congrArg i hu))
        exact (sub_eq_zero.mp ((smul_eq_zero.mp
          (show (z - 1) • i u = 0 by rw [sub_smul, one_smul, he, sub_self])).resolve_right hnon)))
      (fun _ _ heig hgen ↦ h.weightedPeriodMap_no_neutral_jordan hp hw.smooth hη hc hs heig hgen)
  obtain ⟨P, hAP, hPA, hfix', he, hbound⟩ :=
    exists_embedded_neutral_projection i A B (WeightedSpace.inclusion_injective hη) hAB
      (fun v hv ↦ (h.lift_symmetry hp hw hfix hη v
        (h.weightedPeriodMap_neutral_mem_symmetry hp hw.smooth hη hc hs hv)).imp fun _ h ↦ h.1)
      Q hBQ hQB hfixQ
  refine ⟨η, hη, hphase, P, hAP, hPA, hfix', ?_, hbound, C, hC, r, hr, fun k u ↦ ?_⟩
  · intro u hu
    have hm := h.weightedPeriodMap_neutral_mem_symmetry hp hw.smooth hη hc hs
      ((hAB u).trans (congrArg i hu))
    simpa only [i, WeightedSpace.evaluation_inclusion] using hm
  exact (norm_embedded_complement_pow_le i A B hAB P Q he k u).trans
    (mul_le_mul_of_nonneg_right (hdecay k) (norm_nonneg _))

include hc hfix hcomp in
/-- Restrict the complex neutral projection and decay estimate to real perturbations. -/
theorem exists_weighted_realPeriodMap_projection_decay :
    ∃ η : ℝ, ∃ hη : 0 ≤ η, (0 < η → (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) ∧
    ∃ P : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H,
      P * P = P ∧ P * h.realPeriodMap hp hw.smooth = P ∧
      (∀ u, P u = u → u ∈ LinearMap.range (h.symmetryTangent hp hw.smooth).toLinearMap) ∧
      (∃ M ≥ (0 : ℝ), ∀ u, ‖P u‖ ≤ M * ‖BUC.scalarAction (BUC.radialWeight hη 0) u‖) ∧
      ∃ C > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ j : ℕ, ∀ u,
        ‖BUC.scalarAction (BUC.radialWeight hη 0)
          ((h.realPeriodMap hp hw.smooth ^ j * (1 - P)) u)‖ ≤
            C * r ^ j * ‖BUC.scalarAction (BUC.radialWeight hη 0) u‖ := by
  obtain ⟨η, hη, hphase, P, hAP, hPA, hmem, hfix, ⟨M, hM, hbound⟩, C, hC, r, hr, hdecay⟩ :=
    h.exists_weighted_periodMap_projection_decay hp hw hc hfix hcomp
  let a := BUC.radialWeight hη (0 : ℝ^2)
  have he (u : BUC (ℝ^2) H) :
      ‖WeightedSpace.inclusion hη (BUC.complexOfParts u 0)‖ = ‖BUC.scalarAction a u‖ := by
    rw [WeightedSpace.norm_inclusion, BUC.complexOfParts_zero, BUC.scalarAction_postcomp,
      ← BUC.complexOfParts_zero, BUC.norm_complexOfParts_zero]
  have hneutral := BUC.realPartOperator_neutral (h.realPeriodMap hp hw.smooth) P hAP hPA hmem
  refine ⟨η, hη, hphase, BUC.realPartOperator P,
    hneutral.1, hneutral.2.1, ?_, ⟨M, hM, fun u ↦ ?_⟩, C, hC, r, hr, fun j u ↦ ?_⟩
  · intro u hu
    apply h.mem_range_symmetryTangent hp hw.smooth
    have hh := hneutral.2.2 u hu
    have he := hfix (BUC.complexOfParts u 0) (by
      rw [← h.complexify_realPeriodMap hp hw.smooth, BUC.complexifyOperator_real_data, hh])
    rw [BUC.complexOfParts_zero] at he
    exact he
  · rw [BUC.realPartOperator_apply]
    apply (BUC.norm_postcomp_vectorRe_le _).trans
    exact (hbound _).trans_eq (congrArg (M * ·) (he u))
  · rw [BUC.realPartOperator_complement_pow, BUC.scalarAction_postcomp]
    apply (BUC.norm_postcomp_vectorRe_le _).trans
    have hh := hdecay j (BUC.complexOfParts u 0)
    rw [he, WeightedSpace.norm_inclusion] at hh
    exact hh
end IsSmoothSpiral
end SpiralWave
