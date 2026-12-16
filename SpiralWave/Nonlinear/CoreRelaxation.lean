/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Linear.Core.PeriodMapDecay

@[expose] public noncomputable section

namespace SpiralWave
open Filter Set
open scoped ContDiff NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

namespace IsSmoothSpiral
variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

section
variable (h : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)
variable (hw : ContDiff ℝ ∞ w) {L : ℝ≥0} (hgL : LipschitzWith L f)

/-! The reference trajectory and every Euclidean copy are periodic for the cutoff flow. -/
theorem nonlinearEvolution_reference {t : ℝ} (ht : 0 ≤ t) :
    hp.nonlinearEvolution hgL t (h.profileBUC hw) = h.referenceBUC hw t :=
  hp.nonlinearEvolution_eq hgL (h.reference_solution hw) (h.referenceBUC_zero_eq_profileBUC hw) ht

theorem nonlinearEvolution_symmetryOrbit {t : ℝ} (ht : 0 ≤ t) (p : ℝ × ℝ^2) :
    hp.nonlinearEvolution hgL t (h.symmetryOrbit hw p) =
      BUC.symmetryOrbit (h.referenceBUC hw t) p := by
  rw [symmetryOrbit, BUC.symmetryOrbit_eq_affinePullback, ← hp.affinePullback_nonlinearEvolution,
    h.nonlinearEvolution_reference hp hw hgL ht, ← BUC.symmetryOrbit_eq_affinePullback]

theorem nonlinearEvolution_symmetryOrbit_period (p : ℝ × ℝ^2) :
    hp.nonlinearEvolution hgL (rotationPeriod ω₀) (h.symmetryOrbit hw p) =
      h.symmetryOrbit hw p := by
  rw [h.nonlinearEvolution_symmetryOrbit hp hw hgL (rotationPeriod_pos ω₀).le,
    h.referenceBUC_period hw]
  rfl

/-! Projected local symmetry charts consisting of fixed points of the nonlinear period map. -/
include hp in
theorem exists_fixed_period_symmetry_chart
    (P : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H) (hP : P * P = P)
    (hfix : ∀ u, P u = u → u ∈ LinearMap.range (h.symmetryTangent hp hw).toLinearMap) :
    ∃ V : LinearMap.range P.toLinearMap → BUC (ℝ^2) H,
      V 0 = h.profileBUC hw ∧
      (∀ a, hp.nonlinearEvolution hgL (rotationPeriod ω₀) (V a) = V a) ∧
      ∃ δ > 0, ∃ M > 0,
        (∀ a, ∃ p : ℝ × ℝ^2, V a = h.symmetryOrbit hw p ∧ (‖a‖ < δ → ‖p‖ ≤ M * ‖a‖)) ∧
        (∀ a, ‖a‖ < δ → P (V a - h.profileBUC hw) = (a : BUC (ℝ^2) H)) ∧
        (∀ a b, ‖a‖ < δ → ‖b‖ < δ → ‖V a - V b‖ ≤ M * ‖a - b‖) := by
  have hPP (u : BUC (ℝ^2) H) : P (P u) = P u :=
    congrArg (fun A : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H ↦ A u) hP
  obtain ⟨γ, hγ, δ, hδ, L, hL, he, hb⟩ :=
    exists_chart_of_projected_tangent (h.symmetryOrbit hw) (h.symmetryOrbit_derivative hp hw).1
      (h.symmetryTangent hp hw) (h.symmetryOrbit_derivative hp hw).2 P hPP hfix
  refine ⟨fun a ↦ h.symmetryOrbit hw (γ a), by simp [hγ],
    fun a ↦ h.nonlinearEvolution_symmetryOrbit_period hp hw hgL (γ a), δ, hδ, L, hL,
    fun a ↦ ⟨γ a, rfl, fun ha ↦ ?_⟩, ?_, fun a b ha hb' ↦ (hb a b ha hb').2⟩
  · simpa only [hγ, sub_zero] using (hb a 0 ha (by simpa using hδ)).1
  · simpa only [h.symmetryOrbit_zero hw] using he
end

variable (h : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)
variable (hw : IsStableOutgoingWaveTrain f D K ((m : ℝ) * ω₀) w) (hc : IsStableCore f D ω₀ U)
variable {L Qg : ℝ≥0} (hgL : LipschitzWith L f) (hgD : LipschitzWith Qg (fderiv ℝ f))

include hgD in
/-- The linearized return controls the difference of two nonlinear returns
in each radial weight, including the unweighted norm. -/
theorem period_remainder {η : ℝ} (hη : 0 ≤ η) (j : ℕ) :
    let W := BUC.scalarAction (E := H) (BUC.radialWeight hη (0 : ℝ^2))
    let F := hp.nonlinearEvolution hgL (j * rotationPeriod ω₀)
    ∃ C ≥ 0, ∀ u v, ‖W (F u - F v - (h.realPeriodMap hp hw.smooth ^ j) (u - v))‖ ≤
      C * (‖v - h.profileBUC hw.smooth‖ + ‖u - v‖) * ‖W (u - v)‖ := by
  let T := (j : ℝ) * rotationPeriod ω₀
  have hT := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (rotationPeriod_pos ω₀).le
  obtain ⟨Cq, hCq, hrem⟩ := hp.exists_double_weighted_remainder_bound hgL hgD
    (le_refl 0) hη hT (norm_nonneg (h.periodicReactionOperator hp.smooth hw.smooth))
  refine ⟨Cq, hCq, fun u v ↦ ?_⟩
  have he := hrem 0 (h.profileBUC hw.smooth) u v
    (h.referenceReactionCoefficient hp.smooth hw.smooth)
    (fun t ↦ h.laboratoryEvolution hp hw.smooth t 0 (u - v))
    (h.continuous_referenceReactionCoefficient hp.smooth hw.smooth)
    (fun t _ ↦ (h.periodicReactionOperator hp.smooth hw.smooth).norm_apply_le t)
    (fun t ht x ↦ by rw [h.nonlinearEvolution_reference hp hw.smooth hgL ht.1]; rfl)
    (h.laboratoryEvolution_mild_zero hp hw.smooth (u - v)) T ⟨hT, le_rfl⟩
  simpa only [zero_add, BUC.scalarAction_radialWeight_zero, T,
    ← h.realPeriodMap_pow hp hw.smooth j] using he

include hgD hgL in
/-- Every symmetry copy returns exactly. Differentiating this identity
at the original profile fixes the entire tangent space. -/
theorem realPeriodMap_symmetryTangent (p : ℝ × ℝ^2) :
    h.realPeriodMap hp hw.smooth (h.symmetryTangent hp hw.smooth p) =
      h.symmetryTangent hp hw.smooth p := by
  let F := hp.nonlinearEvolution hgL (rotationPeriod ω₀)
  let v := h.profileBUC hw.smooth
  have hd : HasFDerivAt F (h.realPeriodMap hp hw.smooth) v := by
    obtain ⟨C, _, hb⟩ := h.period_remainder hp hw hgL hgD (le_refl 0) 1
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hl : Filter.Tendsto (fun u ↦ C * ‖u - v‖) (𝓝 v) (𝓝 0) := by
      simpa using! (continuous_const.mul (continuous_id.sub continuous_const).norm :
        Continuous (fun u ↦ C * ‖u - v‖)).tendsto v
    filter_upwards [hl.eventually (gt_mem_nhds hε)] with u hu
    have he := hb u v
    simp only [BUC.scalarAction_radialWeight_zero, Nat.cast_one, one_mul, pow_one, v,
      sub_self, norm_zero, zero_add] at he
    exact he.trans (mul_le_mul_of_nonneg_right hu.le (norm_nonneg _))
  have horbit := (h.symmetryOrbit_derivative hp hw.smooth).2
  have hcomp : F ∘ h.symmetryOrbit hw.smooth = h.symmetryOrbit hw.smooth :=
    funext (h.nonlinearEvolution_symmetryOrbit_period hp hw.smooth hgL)
  rw [show v = h.symmetryOrbit hw.smooth 0 from (h.symmetryOrbit_zero hw.smooth).symm] at hd
  have he := hd.comp 0 horbit
  rw [hcomp] at he
  exact DFunLike.congr_fun (he.unique horbit) p

variable (hcomp : (fun θ ↦ realToComplex (deriv w θ)) ≠ 0 → h.HasLinearComparison hp hw)

/-! Conditional nonlinear relaxation to one Euclidean copy on any finite time interval. -/
include hc hgD hcomp in
theorem exists_conditional_core_relaxation :
    ∃ η : ℝ, ∃ hη : 0 ≤ η, (0 < η → (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) ∧
    ∃ C > 0, ∃ κ > 0, ∃ δ > 0,
    ∀ u : BUC (ℝ^2) H, ∀ H₀ ≥ 0,
      (∀ t ∈ Icc 0 H₀, ‖hp.nonlinearEvolution hgL t u - h.referenceBUC hw.smooth t‖ ≤ δ) →
      ∃ p : ℝ × ℝ^2, ‖p‖ ≤ C * ‖u - h.profileBUC hw.smooth‖ ∧
        ∀ t ∈ Icc 0 H₀, ‖BUC.scalarAction (BUC.radialWeight hη 0)
          (hp.nonlinearEvolution hgL t u - BUC.symmetryOrbit (h.referenceBUC hw.smooth t) p)‖ ≤
            C * Real.exp (-κ * t) * ‖u - h.profileBUC hw.smooth‖ := by
  obtain ⟨η, hη, hphase, P, hP, hPA, hfix, ⟨M, hM, hbound⟩, C₀, _, r, hr, hpow⟩ :=
    h.exists_weighted_realPeriodMap_projection_decay hp hw hc
      (h.realPeriodMap_symmetryTangent hp hw hgL hgD) hcomp
  let a := BUC.radialWeight hη (0 : ℝ^2)
  let W : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H := BUC.scalarAction a
  obtain ⟨j, hj, hstable⟩ := exists_weighted_stable_return_power
    (h.realPeriodMap hp hw.smooth) P W hr hpow
  obtain ⟨V, hV0, hVF, d, hd, K', hK', horbit, hVP, hVL⟩ :=
    h.exists_fixed_period_symmetry_chart hp hw.smooth hgL P hP hfix
  let S := LinearMap.range P.toLinearMap
  let Q : BUC (ℝ^2) H →L[ℝ] S := P.codRestrict S (fun u ↦ ⟨u, rfl⟩)
  let A := h.realPeriodMap hp hw.smooth ^ j
  let T := (j : ℝ) * rotationPeriod ω₀
  have hT : 0 < T := mul_pos (by exact_mod_cast hj) (rotationPeriod_pos ω₀)
  have hPA' : SemiconjBy P (h.realPeriodMap hp hw.smooth) 1 := by rw [SemiconjBy, one_mul, hPA]
  have hQA (u : BUC (ℝ^2) H) : Q (A u) = Q u := by
    have he : P * A = P := by simpa [SemiconjBy] using hPA'.pow_right j
    exact Subtype.ext (DFunLike.congr_fun he u)
  have hA (u : BUC (ℝ^2) H) (hu : Q u = 0) : ‖W (A u)‖ ≤ (1 / 4 : ℝ) * ‖W u‖ :=
    hstable u (congrArg Subtype.val hu)
  have hVQ (v : S) (hv : ‖v‖ < d) : Q (V v - h.profileBUC hw.smooth) = v := Subtype.ext (hVP v hv)
  have hVT (v : S) : hp.nonlinearEvolution hgL T (V v) = V v :=
    hp.nonlinearEvolution_nat_mul_fixed hgL (rotationPeriod_pos ω₀).le (hVF v) j
  obtain ⟨Cq, hCq, hremT⟩ := h.period_remainder hp hw hgL hgD hη j
  obtain ⟨B, hB, δ, hδ, hb⟩ := exists_weighted_chart_relaxation
    (hp.nonlinearEvolution hgL T) A W Q V (h.profileBUC hw.smooth)
    hM hK'.le hCq hd (BUC.norm_radialWeight_smul_le hη 0) hbound hQA hA hV0 hVQ hVT hVL hremT
  have hfixT : hp.nonlinearEvolution hgL T (h.profileBUC hw.smooth) = h.profileBUC hw.smooth := by
    simpa only [hV0] using hVT 0
  obtain ⟨C, hC, κ, hκ, hdec⟩ := weighted_flow_relaxation (hp.nonlinearEvolution hgL) W V _
    hT hB (hp.weightedGrowthBound_nonneg L T η) (hp.nonlinearEvolution_zero hgL)
    (fun _ _ hs ht v ↦ hp.nonlinearEvolution_add hgL v hs ht) hfixT hVT
    (fun _ ht ↦ hp.norm_weighted_nonlinearEvolution_sub_le hgL hη 0 ht) hb
  refine ⟨η, hη, hphase, max C (K' * C), hC.trans_le (le_max_left _ _), κ, hκ, δ, hδ, fun u H₀ hH hu ↦ ?_⟩
  obtain ⟨b, hb', hb0, htime⟩ := hdec u H₀ hH (fun t ht ↦ by
    rw [h.nonlinearEvolution_reference hp hw.smooth hgL ht.1]
    exact hu t ht)
  obtain ⟨p, he, hp'⟩ := horbit b
  refine ⟨p, ?_, fun t ht ↦ ?_⟩
  · apply ((hp' hb').trans (mul_le_mul_of_nonneg_left hb0 hK'.le)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · have hh := htime t ht
    rw [he, h.nonlinearEvolution_symmetryOrbit hp hw.smooth hgL ht.1] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) (norm_nonneg _))

/-! A single change of initial data makes the core decay relative to the original spiral. -/
def perturbationBUC (u : BUC (ℝ^2) H) (t : ℝ) : BUC (ℝ^2) H :=
  hp.nonlinearEvolution hgL t u - h.referenceBUC hw.smooth t

theorem perturbationBUC_zero (u : BUC (ℝ^2) H) :
    h.perturbationBUC hp hw hgL u 0 = u - h.profileBUC hw.smooth := by
  rw [perturbationBUC, hp.nonlinearEvolution_zero, h.referenceBUC_zero_eq_profileBUC]

theorem perturbationBUC_recentered (u : BUC (ℝ^2) H) (p : ℝ × ℝ^2) (t : ℝ) :
    h.perturbationBUC hp hw hgL (BUC.affinePullback (rotationIsometry (-p.1)) p.2 u) t =
      BUC.affinePullback (rotationIsometry (-p.1)) p.2
        (hp.nonlinearEvolution hgL t u - BUC.symmetryOrbit (h.referenceBUC hw.smooth t) p) := by
  rw [perturbationBUC, map_sub, BUC.affinePullback_symmetryOrbit,
    hp.affinePullback_nonlinearEvolution]

include hc hgD hcomp in
theorem exists_recentered_relaxation :
    ∃ η : ℝ, ∃ hη : 0 ≤ η, (0 < η → (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) ∧
    ∃ C > 0, ∃ κ > 0, ∃ δ > 0,
    ∀ u : BUC (ℝ^2) H, ∀ H₀ ≥ 0,
      (∀ t ∈ Icc 0 H₀, ‖h.perturbationBUC hp hw hgL u t‖ ≤ δ) →
      ∃ v : BUC (ℝ^2) H, ∀ t ∈ Icc 0 H₀,
        |‖h.perturbationBUC hp hw hgL v t‖ - ‖h.perturbationBUC hp hw hgL u t‖| ≤
          C * ‖u - h.profileBUC hw.smooth‖ ∧
        ‖BUC.scalarAction (BUC.radialWeight hη 0) (h.perturbationBUC hp hw hgL v t)‖ ≤
          C * Real.exp (-κ * t) * ‖u - h.profileBUC hw.smooth‖ := by
  obtain ⟨η, hη, hphase, C, hC, κ, hκ, δ, hδ, hrel⟩ :=
    h.exists_conditional_core_relaxation hp hw hc hgL hgD hcomp
  obtain ⟨B, hB, hsym⟩ := h.exists_referenceBUC_symmetryOrbit_bound hp hw.smooth
  let M := max (B * C) (Real.exp η * C)
  refine ⟨η, hη, hphase, M, (mul_pos (Real.exp_pos _) hC).trans_le (le_max_right _ _),
    κ, hκ, min δ (1 / C), by positivity, fun u H₀ hH hu ↦ ?_⟩
  obtain ⟨p, hp', hb⟩ := hrel u H₀ hH (fun t ht ↦ (hu t ht).trans (min_le_left _ _))
  have hp1 : ‖p‖ ≤ 1 := by
    have hu0 := (hu 0 ⟨le_rfl, hH⟩).trans (min_le_right _ _)
    rw [perturbationBUC_zero] at hu0
    exact hp'.trans (by rw [mul_comm]; exact (le_div_iff₀ hC).mp hu0)
  refine ⟨BUC.affinePullback (rotationIsometry (-p.1)) p.2 u, fun t ht ↦ ?_⟩
  rw [h.perturbationBUC_recentered hp hw hgL]
  constructor
  · rw [BUC.norm_affinePullback, perturbationBUC]
    apply (abs_norm_sub_norm_le _ _).trans
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    apply ((hsym t p hp1).trans (mul_le_mul_of_nonneg_left hp' hB)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · apply (BUC.norm_weighted_affinePullback_le hη _ _ _).trans
    have hpb : ‖p.2‖ ≤ 1 := (norm_snd_le p).trans hp1
    have he : Real.exp (η * ‖p.2‖) ≤ Real.exp η :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hη hpb)
    apply (mul_le_mul he (hb t ht) (norm_nonneg _) (Real.exp_pos _).le).trans
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (norm_nonneg _)

/-! Reduction to perturbations with weighted decay and observations beyond an expanding disk. -/

/-- Only observations beyond the cone where the radial weight cancels the time
decay require a separate nonlinear estimate. A fixed additional radius is allowed. -/
def HasExteriorEstimate (η κ : ℝ) (hη : 0 ≤ η) : Prop :=
  ∃ R : ℝ, ∃ B ≥ 0, ∃ δ > 0, ∃ ε > 0, ∀ E ∈ Icc 0 ε, ∀ u : BUC (ℝ^2) H,
    ‖u - h.profileBUC hw.smooth‖ ≤ E → ∀ H₀ ≥ 1,
    (∀ t ∈ Icc 0 H₀, ‖h.perturbationBUC hp hw hgL u t‖ ≤ δ) →
    (∀ t ∈ Icc 0 H₀, ‖BUC.scalarAction (BUC.radialWeight hη 0)
      (h.perturbationBUC hp hw hgL u t)‖ ≤ E * Real.exp (-κ * t)) →
    ∀ x : ℝ^2, R + κ * H₀ ≤ η * ‖x‖ → ‖h.perturbationBUC hp hw hgL u H₀ x‖ ≤ B * E

theorem estimate_of_exterior {η κ : ℝ} (hη : 0 ≤ η) (he : h.HasExteriorEstimate hp hw hgL η κ hη) :
    ∃ B ≥ 0, ∃ δ > 0, ∃ ε > 0, ∀ E ∈ Icc 0 ε, ∀ u : BUC (ℝ^2) H,
      ‖u - h.profileBUC hw.smooth‖ ≤ E → ∀ H₀ ≥ 1,
      (∀ t ∈ Icc 0 H₀, ‖h.perturbationBUC hp hw hgL u t‖ ≤ δ) →
      (∀ t ∈ Icc 0 H₀, ‖BUC.scalarAction (BUC.radialWeight hη 0)
        (h.perturbationBUC hp hw hgL u t)‖ ≤ E * Real.exp (-κ * t)) →
      ‖h.perturbationBUC hp hw hgL u H₀‖ ≤ B * E := by
  obtain ⟨R, B, hB, δ, hδ, ε, hε, hb⟩ := he
  refine ⟨max B (Real.exp R), hB.trans (le_max_left _ _), δ, hδ, ε, hε, fun E hE u hu H₀ hH hs hd ↦ ?_⟩
  apply (BUC.norm_le (mul_nonneg (hB.trans (le_max_left _ _)) hE.1)).mpr
  intro x
  rcases le_total (R + κ * H₀) (η * ‖x‖) with hx | hx
  · exact (hb E hE u hu H₀ hH hs hd x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE.1)
  apply (BUC.norm_apply_le_weighted hη 0 _ x).trans
  apply (mul_le_mul_of_nonneg_left (hd H₀ ⟨zero_le_one.trans hH, le_rfl⟩) (Real.exp_pos _).le).trans
  rw [dist_zero_right, mul_comm E, ← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    ((Real.exp_le_exp.mpr (by linarith : η * ‖x‖ + -κ * H₀ ≤ R)).trans (le_max_right _ _)) hE.1

include hc hgD in
theorem finite_interval_estimate_of_exterior
    (he : (fun θ ↦ realToComplex (deriv w θ)) ≠ 0 →
      h.HasLinearComparison hp hw ∧
      ∀ η : ℝ, ∀ hη : 0 < η, ∀ κ > 0, h.HasExteriorEstimate hp hw hgL η κ hη.le) :
    ∃ C : ℝ, ∃ δ > 0, ∃ ε > 0, ∀ u : BUC (ℝ^2) H,
      ‖u - h.profileBUC hw.smooth‖ ≤ ε → ∀ H₀ ≥ 1,
      (∀ t ∈ Icc 0 H₀, ‖h.perturbationBUC hp hw hgL u t‖ ≤ δ) →
      ‖h.perturbationBUC hp hw hgL u H₀‖ ≤ C * ‖u - h.profileBUC hw.smooth‖ := by
  obtain ⟨η, hη, hphase, C, hC, κ, hκ, δ, hδ, hrel⟩ :=
    h.exists_recentered_relaxation hp hw hc hgL hgD (fun hn ↦ (he hn).1)
  have hex : h.HasExteriorEstimate hp hw hgL η κ hη := by
    rcases hη.eq_or_lt with hz | hpos
    · -- For exponent zero the expanding core covers the whole plane.
      refine ⟨1, 1, zero_le_one, 1, zero_lt_one, 1, zero_lt_one, ?_⟩
      intro E _ u _ H₀ hH _ _ x hx
      rw [← hz, zero_mul] at hx
      have hH0 := zero_lt_one.trans_le hH
      exact False.elim ((not_le_of_gt (by positivity : 0 < 1 + κ * H₀)) hx)
    · exact (he (hphase hpos)).2 η hpos κ hκ
  obtain ⟨B, _, d, hd, ε, hε, hb⟩ := h.estimate_of_exterior hp hw hgL hη hex
  have hc' : 0 < 1 + C := by positivity
  refine ⟨B * (1 + C) + C, min δ (d / 2), by positivity,
    min (ε / (1 + C)) (d / 2 / C), by positivity, fun u hu H₀ hH hs ↦ ?_⟩
  let e := ‖u - h.profileBUC hw.smooth‖
  let E := (1 + C) * e
  have he0 : 0 ≤ e := norm_nonneg _
  have hE : E ∈ Icc 0 ε := ⟨by unfold E; positivity, by
    rw [show E = e * (1 + C) from mul_comm _ _]
    exact (le_div_iff₀ hc').mp (hu.trans (min_le_left _ _))⟩
  have hCe : C * e ≤ d / 2 := by rw [mul_comm]; exact (le_div_iff₀ hC).mp (hu.trans (min_le_right _ _))
  have hH0 := zero_le_one.trans hH
  obtain ⟨v, hv⟩ := hrel u H₀ hH0 (fun t ht ↦ (hs t ht).trans (min_le_left _ _))
  have hinit : ‖v - h.profileBUC hw.smooth‖ ≤ E := by
    have hh := (abs_le.mp (hv 0 ⟨le_rfl, hH0⟩).1).2
    rw [perturbationBUC_zero, perturbationBUC_zero] at hh
    dsimp only [E, e]
    linarith
  have htube (t : ℝ) (ht : t ∈ Icc 0 H₀) : ‖h.perturbationBUC hp hw hgL v t‖ ≤ d := by
    have hs' : ‖h.perturbationBUC hp hw hgL u t‖ ≤ d / 2 := (hs t ht).trans (min_le_right _ _)
    change C * ‖u - h.profileBUC hw.smooth‖ ≤ d / 2 at hCe
    linarith [(abs_le.mp (hv t ht).1).2]
  have hb' : ‖h.perturbationBUC hp hw hgL v H₀‖ ≤ B * E := by
    apply hb E hE v hinit H₀ hH htube
    intro t ht
    apply (hv t ht).2.trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) he0) (Real.exp_pos _).le
  dsimp only [E, e] at hb'
  linarith [(abs_le.mp (hv H₀ ⟨hH0, le_rfl⟩).1).1]
end IsSmoothSpiral
end SpiralWave
