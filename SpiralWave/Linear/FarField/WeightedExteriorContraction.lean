/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Linear.Reference.LinearEvolution
public import SpiralWave.Linear.FarField.PhaseTaylor

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

section
variable {f : H → H} {D : H →ₗ[ℝ] H} {K Ω : ℝ} {w : ℝ → H}
variable {h : IsStableOutgoingWaveTrain f D K Ω w} {hp : IsSmoothParabolic f D}

/-! Control by the incoming half-plane and a decaying contribution from the rest of the data. -/
theorem affine_bound_of_longitudinal_control {p b N d R : ℝ} (hb : 0 ≤ b) (hN : 0 ≤ N)
    (hR : 0 < R) (hp : p ≤ N) (hd : R / 2 ≤ d → p ≤ b) : p ≤ b + (2 * N / R) * |d - R| := by
  rcases le_total (R / 2) d with hy | hy
  · exact (hd hy).trans (le_add_of_nonneg_right (by positivity))
  have hdist : R / 2 ≤ |d - R| := le_trans (by linarith) (neg_le_abs _)
  apply hp.trans
  apply le_add_of_nonneg_of_le hb
  calc
    _ = (2 * N / R) * (R / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hdist (by positivity)

private theorem sqrt_transport_cost {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (N : ℝ) :
    2 * N / (c * t) * Real.sqrt t = 2 / c * (N / Real.sqrt t) := by
  have := Real.sqrt_pos.mpr ht
  field_simp
  rw [Real.sq_sqrt ht.le]

namespace BlochPhaseSplit
theorem exists_outgoing_planar_bound (s : BlochPhaseSplit h hp) :
    ∃ C > 0, ∀ t ≥ 1, ∀ r : ℝ, ∀ u : BUC (ℝ^2) H, ∀ x : ℝ^2, ∀ b ≥ 0,
      (∀ y : ℝ^2, s.phaseSpeed * t / 2 ≤ x 0 - y 0 → ‖u y‖ ≤ b) →
      ‖h.planarLaboratoryEvolution hp (t + r) r u x‖ ≤ C * (b + ‖u‖ / Real.sqrt t) := by
  obtain ⟨C, hC, hbound⟩ := s.exists_affine_planar_bound
  have hc := s.phaseSpeed_pos
  refine ⟨C * (1 + 2 / s.phaseSpeed), by positivity, fun t ht r u x b hb hu ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  apply (hbound t ht r u x b hb (2 * ‖u‖ / (s.phaseSpeed * t)) (by positivity)
    (fun y ↦ affine_bound_of_longitudinal_control hb (norm_nonneg u) (mul_pos hc ht0)
      (u.norm_apply_le y) (hu y))).trans
  rw [sqrt_transport_cost hc ht0, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  nlinarith [show 0 ≤ 2 / s.phaseSpeed * b by positivity, show 0 ≤ ‖u‖ / Real.sqrt t by positivity]
end BlochPhaseSplit

/-! Locally bounded period increments and approximate planar returns force a pure phase. -/

namespace IsStableOutgoingWaveTrain
variable (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)
open Topology

theorem planarReturn_transportMoment (s : BlochPhaseSplit h hp) :
    HasTransportMoment (h.planarReturn hp) (fun x ↦ x 0) s.phaseSpeed := by
  obtain ⟨C, hC, hb⟩ := s.exists_affine_planar_bound
  refine ⟨C, hC, fun t ht u x b hb' a ha hy ↦ ?_⟩
  rw [h.planarReturn_eq]
  exact hb t ht (-t) u x b hb' a ha hy

theorem planarReturn_rigidity (hne : (fun θ ↦ realToComplex (deriv w θ)) ≠ 0)
    {ι : Type*} {l : Filter ι} {u : ι → BUC (ℝ^2) H}
    (hu : BUC.HasExponentialBound l u) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ R : ℝ, ∀ᶠ i in l, ∀ x : ℝ^2, ‖x‖ ≤ R → |x 0| ≤ 2 * Real.pi / |K| → ‖u i x‖ ≤ M)
    (hd : BUC.LocallyBoundedBy l (fun i ↦ BUC.translate !₂[2 * Real.pi / |K|, 0] (u i) - u i) M)
    (hret : ∃ᶠ t in atTop, h.planarReturn hp t h.planarPhaseBUC = h.planarPhaseBUC ∧
      (∀ v, h.planarReturn hp t (BUC.translate !₂[2 * Real.pi / |K|, 0] v) =
        BUC.translate !₂[2 * Real.pi / |K|, 0] (h.planarReturn hp t v)) ∧
      BUC.LocallyVanishes l (fun i ↦ u i - h.planarReturn hp t (u i))) :
    ∃ b : ι → ℝ, (∃ B ≥ 0, ∀ᶠ i in l, |b i| ≤ B) ∧
      BUC.LocallyVanishes l (fun i ↦ u i - b i • h.planarPhaseBUC) := by
  obtain ⟨s⟩ := h.exists_phaseSplit hp hne
  obtain ⟨x, q, hq⟩ := h.exists_planarPhaseBUC_coordinate hne
  have hL : 0 < 2 * Real.pi / |K| := div_pos Real.two_pi_pos (abs_pos.mpr h.wavenumber)
  refine ⟨fun i ↦ q (u i x), ?_, phase_rigidity_of_bounded_increment
    (h.planarReturn_transportMoment hp s) (fun y ↦ PiLp.norm_apply_le y 0) s.phaseSpeed_pos
    (h.planarReturn_localization hp) s.planarReturn_approachesLocalSpan hL (fun _ ↦ rfl)
    h.planarPhaseBUC_periodic x q hq hu hM hb hd hret⟩
  obtain ⟨B, hB, hbound⟩ := hu.pointwise
  refine ⟨‖q‖ * (Real.exp ‖x‖ * B), by positivity, ?_⟩
  filter_upwards [hbound] with i hi
  exact (q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hi x) (norm_nonneg _))
end IsStableOutgoingWaveTrain

end

/-! Planar evolution with arbitrary phase, orientation, and initial laboratory time. -/

namespace IsStableOutgoingWaveTrain
variable {f : H → H} {D : H →ₗ[ℝ] H} {K Ω : ℝ} {w : ℝ → H} (h : IsStableOutgoingWaveTrain f D K Ω w)

def orientedReactionCoefficient (hf : ContDiff ℝ ∞ f) (φ θ r τ : ℝ) : BUC (ℝ^2) (H →L[ℝ] H) :=
  BUC.affinePullback (rotationIsometry (-θ)) (planePhaseShift K φ)
    (BUC.translate ((-(r + τ)) • waveTransportVelocity K Ω) (h.planarReactionCoefficient hf))

omit [FiniteDimensional ℝ H] in
@[simp] theorem orientedReactionCoefficient_apply (hf : ContDiff ℝ ∞ f) (φ θ r τ : ℝ) (x : ℝ^2) :
    h.orientedReactionCoefficient hf φ θ r τ x =
      fderiv ℝ f (w (φ + K * ⟪polarPoint 1 θ, x⟫_ℝ - Ω * (r + τ))) := by
  change fderiv ℝ f (w (wavePhaseCoordinate K
    ((rotationIsometry (-θ) x + planePhaseShift K φ) +
      (-(r + τ)) • waveTransportVelocity K Ω))) = _
  rw [wavePhaseCoordinate_translate h.wavenumber, oriented_plane_phase h.wavenumber]

omit [FiniteDimensional ℝ H] in
theorem continuous_orientedReactionCoefficient (hf : ContDiff ℝ ∞ f) (φ θ r : ℝ) :
    Continuous (h.orientedReactionCoefficient hf φ θ r) :=
  (BUC.affinePullback (rotationIsometry (-θ)) (planePhaseShift K φ)).continuous.comp
    ((BUC.continuous_translate (h.planarReactionCoefficient hf)).comp
      ((continuous_const.add continuous_id).neg.smul continuous_const))

omit [FiniteDimensional ℝ H] in
theorem norm_orientedReactionCoefficient (hf : ContDiff ℝ ∞ f) (φ θ r τ : ℝ) :
    ‖h.orientedReactionCoefficient hf φ θ r τ‖ = ‖h.planarReactionCoefficient hf‖ := by
  simp only [orientedReactionCoefficient, BUC.norm_affinePullback, BUC.norm_translate]

variable (hp : IsSmoothParabolic f D)

/-- Elapsed time is clamped at zero before the chosen initial laboratory time. -/
def orientedEvolution (φ θ r τ : ℝ) : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H :=
  (BUC.affinePullback (rotationIsometry (-θ)) (planePhaseShift K φ)).comp
    ((h.planarLaboratoryEvolution hp (r + max τ 0) r).comp
      (BUC.affinePullbackInv (rotationIsometry (-θ)) (planePhaseShift K φ)))

theorem orientedEvolution_apply (φ θ r τ : ℝ) (u : BUC (ℝ^2) H) :
    h.orientedEvolution hp φ θ r τ u =
      BUC.affinePullback (rotationIsometry (-θ)) (planePhaseShift K φ)
        (h.planarLaboratoryEvolution hp (r + max τ 0) r
          (BUC.affinePullbackInv (rotationIsometry (-θ)) (planePhaseShift K φ) u)) := rfl

theorem orientedEvolution_mild (φ θ r : ℝ) (u : BUC (ℝ^2) H) :
    hp.diffusionSemigroup.IsTimeDependentMild
      (fun τ ↦ BUC.actionL (h.orientedReactionCoefficient hp.smooth φ θ r τ)) u
      (fun τ ↦ h.orientedEvolution hp φ θ r τ u) := by
  let e := rotationIsometry (-θ)
  let b := planePhaseShift K φ
  let A (t : ℝ) := BUC.translate ((-(r + t)) • waveTransportVelocity K Ω)
    (h.planarReactionCoefficient hp.smooth)
  have hA : Continuous A := (BUC.continuous_translate (h.planarReactionCoefficient hp.smooth)).comp
    ((continuous_const.add continuous_id).neg.smul continuous_const)
  have hm := hp.affinePullback_mild A hA e b
    (h.planarLaboratoryEvolution_mild hp r (BUC.affinePullbackInv e b u))
  simpa only [BUC.affinePullback_inverse, orientedEvolution_apply,
    orientedReactionCoefficient, e, b, A] using hm

end IsStableOutgoingWaveTrain

variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

/-! Finite-time local operator comparison between the actual spiral and its planar far field. -/
theorem IsSmoothSpiral.uniform_local_planar_evolution
    (h : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)
    (hw : IsStableOutgoingWaveTrain f D K ((m : ℝ) * ω₀) w) :
    ∃ Φ : ℝ → ℝ,
      ∀ T ≥ 0, ∀ ε > 0, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ θ r t : ℝ, t ∈ Icc 0 T →
        ∀ u : BUC (ℝ^2) H, let x := polarPoint R θ
        ‖h.laboratoryEvolution hp hw.smooth (r + t) r u x -
            hw.orientedEvolution hp (Φ R + (m : ℝ) * θ) θ r t (BUC.translate x u) 0‖ ≤ ε * ‖u‖ := by
  obtain ⟨Φ, hc⟩ := h.uniform_local_planar_coefficient hp.smooth hw.smooth
  refine ⟨Φ, fun T hT ↦ ?_⟩
  let I := ℝ × ℝ × {u : BUC (ℝ^2) H // ‖u‖ ≤ 1}
  let A (R : ℝ) (i : I) := h.localizedReactionCoefficient hp hw.smooth (polarPoint R i.1) i.2.1
  let B (R : ℝ) (i : I) := hw.orientedReactionCoefficient hp.smooth (Φ R + (m : ℝ) * i.1) i.1 i.2.1
  let u₀ (_ : ℝ) (i : I) := i.2.2.val
  let u (R : ℝ) (i : I) (t : ℝ) := h.localizedEvolution hp hw.smooth (polarPoint R i.1) i.2.1 t i.2.2.val
  let v (R : ℝ) (i : I) (t : ℝ) := hw.orientedEvolution hp (Φ R + (m : ℝ) * i.1) i.1 i.2.1 t i.2.2.val
  let M := max ‖h.referenceReactionCoefficient hp.smooth hw.smooth 0‖ ‖hw.planarReactionCoefficient hp.smooth‖
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  have hcoef : ∀ S ≥ 0, ∀ δ > 0, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ i t, t ∈ Icc 0 T →
      ∀ y : ℝ^2, ‖y‖ ≤ S → ‖A R i t y - B R i t y‖ ≤ δ := by
    intro S hS δ hδ
    obtain ⟨R₀, hR₀, hh⟩ := hc S hS δ hδ
    refine ⟨R₀, hR₀, fun R hR i t _ y hy ↦ ?_⟩
    simpa only [A, B, IsSmoothSpiral.localizedReactionCoefficient_apply,
      IsStableOutgoingWaveTrain.orientedReactionCoefficient_apply, add_comm y (polarPoint R i.1)] using
        (hh R hR i.1 (i.2.1 + t) y hy).le
  have he := hp.local_linear_convergence A B
    (fun R i ↦ h.continuous_localizedReactionCoefficient hp hw.smooth (polarPoint R i.1) i.2.1)
    (fun R i ↦ hw.continuous_orientedReactionCoefficient hp.smooth (Φ R + (m : ℝ) * i.1) i.1 i.2.1)
    u₀ u v
    (fun R i ↦ h.localizedEvolution_mild hp hw.smooth (polarPoint R i.1) i.2.1 i.2.2.val)
    (fun R i ↦ hw.orientedEvolution_mild hp (Φ R + (m : ℝ) * i.1) i.1 i.2.1 i.2.2.val)
    hT hM
    (fun R i t _ ↦ (h.norm_localizedReactionCoefficient_le hp hw.smooth _ _ _).trans (le_max_left _ _))
    (fun R i t _ ↦ (hw.norm_orientedReactionCoefficient hp.smooth _ _ _ _).le.trans (le_max_right _ _))
    (fun _ i ↦ i.2.2.property) hcoef
  intro ε hε
  obtain ⟨R₀, hR₀, hh⟩ := he 0 le_rfl ε hε
  refine ⟨R₀, hR₀, fun R hR θ r t ht z ↦ ?_⟩
  intro x
  let L : BUC (ℝ^2) H →L[ℝ] H := (BUC.evaluation 0).comp
    (h.localizedEvolution hp hw.smooth x r t - hw.orientedEvolution hp (Φ R + (m : ℝ) * θ) θ r t)
  have hL : ‖L‖ ≤ ε := ContinuousLinearMap.opNorm_le_of_unit_norm hε.le
    (fun q hq ↦ (hh R hR ⟨θ, r, ⟨q, hq.le⟩⟩ t ht 0 (by simp)).le)
  simpa only [L, ContinuousLinearMap.comp_apply, _root_.sub_apply,
    BUC.evaluation_apply, BUC.sub_apply, localizedEvolution_apply, BUC.translate_add,
    neg_add_cancel, BUC.translate_zero, BUC.translate_apply, zero_add, BUC.norm_translate] using
      L.le_of_opNorm_le hL (BUC.translate x z)

/-! A planar uniform bound transfers to the exterior of a time-dependent compact region. -/
theorem IsSmoothSpiral.exterior_evolution_bound_of_planar_bounds
    (h : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)
    (hw : IsStableOutgoingWaveTrain f D K ((m : ℝ) * ω₀) w)
    {b : ℝ → ℝ}
    (hb : ∀ t ≥ 0, ∀ r : ℝ, ∀ u : BUC (ℝ^2) H,
      ‖hw.planarLaboratoryEvolution hp (r + t) r u‖ ≤ b t * ‖u‖) :
    ∀ T ≥ 0, ∀ ε > 0, ∃ R₀ > 0, ∀ r t : ℝ, t ∈ Icc 0 T →
      ∀ u : BUC (ℝ^2) H, ∀ x : ℝ^2, R₀ ≤ ‖x‖ →
        ‖h.laboratoryEvolution hp hw.smooth (r + t) r u x‖ ≤ (b t + ε) * ‖u‖ := by
  obtain ⟨Φ, hlocal⟩ := h.uniform_local_planar_evolution hp hw
  intro T hT ε hε
  obtain ⟨R₀, hR₀, hc⟩ := hlocal T hT ε hε
  refine ⟨R₀, hR₀, fun r t ht u x hx ↦ ?_⟩
  obtain ⟨R, hR, θ, rfl⟩ := exists_polarPoint x
  rw [norm_polarPoint, abs_of_nonneg hR] at hx
  let q := BUC.translate (polarPoint R θ) u
  let v := hw.orientedEvolution hp (Φ R + (m : ℝ) * θ) θ r t q
  apply (norm_le_norm_sub_add _ (v 0)).trans
  rw [add_comm (b t), add_mul]
  refine add_le_add (hc R hx θ r t ht u) ((v.norm_apply_le 0).trans ?_)
  unfold v
  rw [IsStableOutgoingWaveTrain.orientedEvolution_apply,
    BUC.norm_affinePullback, max_eq_left ht.1]
  apply (hb t ht.1 r _).trans_eq
  rw [BUC.norm_affinePullbackInv, show ‖q‖ = ‖u‖ from BUC.norm_translate _ _]

/-! The upstream half-plane estimate at an arbitrary orientation and phase. -/

namespace BlochPhaseSplit
variable {f : H → H} {D : H →ₗ[ℝ] H} {K Ω : ℝ} {w : ℝ → H}
variable {h : IsStableOutgoingWaveTrain f D K Ω w} {hp : IsSmoothParabolic f D}

theorem exists_outgoing_oriented_bound (s : BlochPhaseSplit h hp) :
    ∃ C > 0, ∀ t ≥ 1, ∀ φ θ r : ℝ, ∀ u : BUC (ℝ^2) H, ∀ b ≥ 0,
      (∀ y : ℝ^2, ⟪polarPoint 1 θ, y⟫_ℝ ≤ -(s.phaseSpeed * t / 2) → ‖u y‖ ≤ b) →
      ‖h.orientedEvolution hp φ θ r t u 0‖ ≤ C * (b + ‖u‖ / Real.sqrt t) := by
  obtain ⟨C, hC, hbound⟩ := s.exists_outgoing_planar_bound
  refine ⟨C, hC, fun t ht φ θ r u b hb hu ↦ ?_⟩
  let e := rotationIsometry (-θ)
  let d := planePhaseShift K φ
  let v := BUC.affinePullbackInv e d u
  have hv (y : ℝ^2) (hy : s.phaseSpeed * t / 2 ≤ d 0 - y 0) : ‖v y‖ ≤ b := by
    unfold v
    rw [BUC.affinePullbackInv_apply]
    apply hu
    have he : ⟪polarPoint 1 θ, e.symm (y - d)⟫_ℝ = y 0 - d 0 := by
      rw [← rotate_neg_first_coordinate]
      change e (e.symm (y - d)) 0 = _
      rw [LinearIsometryEquiv.apply_symm_apply, PiLp.sub_apply]
    rw [he]
    linarith
  rw [IsStableOutgoingWaveTrain.orientedEvolution_apply, BUC.affinePullback_apply, map_zero,
    zero_add, max_eq_left (zero_le_one.trans ht), add_comm r t]
  have hh := hbound t ht r v d b hb hv
  simpa only [v, BUC.norm_affinePullbackInv] using hh
end BlochPhaseSplit

namespace IsSmoothSpiral
variable (h : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)
variable (hw : IsStableOutgoingWaveTrain f D K ((m : ℝ) * ω₀) w)

/-! A half-plane estimate for the actual spiral outside a time-dependent radius. -/
theorem exists_outgoing_exterior_bound (s : BlochPhaseSplit hw hp) :
    ∃ C > 0, ∀ t ≥ 1, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ θ r : ℝ, ∀ u : BUC (ℝ^2) H, ∀ b ≥ 0,
      (∀ y : ℝ^2, ⟪polarPoint 1 θ, y⟫_ℝ ≤ -(s.phaseSpeed * t / 2) →
        ‖u (y + polarPoint R θ)‖ ≤ b) →
      ‖h.laboratoryEvolution hp hw.smooth (r + t) r u (polarPoint R θ)‖ ≤
        C * (b + ‖u‖ / Real.sqrt t) := by
  obtain ⟨C, hC, hplanar⟩ := s.exists_outgoing_oriented_bound
  obtain ⟨Φ, hlocal⟩ := h.uniform_local_planar_evolution hp hw
  refine ⟨C + 1, by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hε : 0 < 1 / Real.sqrt t := by positivity
  obtain ⟨R₀, hR₀, hcompare⟩ := hlocal t ht0.le _ hε
  refine ⟨R₀, hR₀, fun R hR θ r u b hb hu ↦ ?_⟩
  let x := polarPoint R θ
  let v := BUC.translate x u
  let V := hw.orientedEvolution hp (Φ R + (m : ℝ) * θ) θ r t
  have hdiff := hcompare R hR θ r t ⟨ht0.le, le_rfl⟩ u
  rw [one_div, inv_mul_eq_div] at hdiff
  have hv : ‖V v 0‖ ≤ C * (b + ‖v‖ / Real.sqrt t) := hplanar t ht _ θ r v b hb hu
  apply (norm_le_norm_sub_add _ (V v 0)).trans
  apply (add_le_add hdiff hv).trans
  rw [show ‖v‖ = ‖u‖ from BUC.norm_translate _ _]
  linarith only [hb]

/-! Exterior bound with separate contributions from nearby and distant initial data. -/
theorem norm_laboratoryEvolution_ballCutoff_error_le (r : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (u : BUC (ℝ^2) H) (x : ℝ^2) (S : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    let a := BUC.radialWeight hη (0 : ℝ^2)
    ‖a x • h.laboratoryEvolution hp hw.smooth (r + t) r u x -
      a x • h.laboratoryEvolution hp hw.smooth (r + t) r (BUC.ballCutoff x S u) x‖ ≤
      (hp.heatBound : ℝ) * Real.exp ((2 * (η + 1) ^ 2 * ↑hp.heatSpread +
        ↑hp.heatBound * ‖h.periodicReactionOperator hp.smooth hw.smooth‖) * t - S) *
          ‖BUC.scalarAction a u‖ := by
  intro a
  let v := u - BUC.ballCutoff x S u
  have hz (y : ℝ^2) (hy : dist y x < S) : v y = 0 := by
    unfold v
    rw [BUC.sub_apply, BUC.ballCutoff_eq_self x S u hy.le, sub_self]
  have hh := h.norm_weighted_laboratoryEvolution_tail hp hw.smooth (r := r)
    (le_add_of_nonneg_right ht) v x hz hη
  dsimp only at hh
  rw [add_sub_cancel_left] at hh
  unfold v at hh
  rw [map_sub, BUC.sub_apply, smul_sub] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (BUC.norm_scalarAction_sub_ballCutoff_le x S u a)
    (by positivity))

theorem exists_weighted_exterior_bound (s : BlochPhaseSplit hw hp) :
    ∃ C > 0, ∀ t ≥ 1, ∀ S : ℝ, ∃ R₀ > 0, ∀ r : ℝ, ∀ u : BUC (ℝ^2) H,
      ∀ x : ℝ^2, R₀ ≤ ‖x‖ → ∀ {η : ℝ} (hη : 0 ≤ η),
      let a := BUC.radialWeight hη (0 : ℝ^2)
      ‖a x • h.laboratoryEvolution hp hw.smooth (r + t) r u x‖ ≤
        ((hp.heatBound : ℝ) * Real.exp ((2 * (η + 1) ^ 2 * ↑hp.heatSpread +
          ↑hp.heatBound * ‖h.periodicReactionOperator hp.smooth hw.smooth‖) * t - S) +
          C * (Real.exp (-(η * (s.phaseSpeed * t / 4))) + Real.exp (η * (S + 1)) / Real.sqrt t)) *
            ‖BUC.scalarAction a u‖ := by
  obtain ⟨C, hC, hlocal⟩ := h.exists_outgoing_exterior_bound hp hw s
  refine ⟨C, hC, fun t ht S ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨R₁, hR₁, he⟩ := hlocal t ht
  obtain ⟨R₂, _, hgeom⟩ := BUC.exists_radialWeight_ballCutoff_inward_bound (E := H)
    (half_pos (mul_pos s.phaseSpeed_pos ht0)) S
  refine ⟨max R₁ R₂, hR₁.trans_le (le_max_left _ _), fun r u x hx η hη ↦ ?_⟩
  intro a
  obtain ⟨R, hR, θ, rfl⟩ := exists_polarPoint x
  rw [norm_polarPoint, abs_of_nonneg hR] at hx
  let x := polarPoint R θ
  let v := a x • BUC.ballCutoff x S u
  let N := ‖BUC.scalarAction a u‖
  let b := Real.exp (-(η * (s.phaseSpeed * t / 4))) * N
  have hb : 0 ≤ b := by unfold b N; positivity
  have hv (y : ℝ^2) (hy : ⟪polarPoint 1 θ, y⟫_ℝ ≤ -(s.phaseSpeed * t / 2)) : ‖v (y + x)‖ ≤ b := by
    have hh := hgeom R ((le_max_right _ _).trans hx) θ u hη y hy
    rw [show s.phaseSpeed * t / 2 / 2 = s.phaseSpeed * t / 4 by ring] at hh
    exact hh
  have hnear := he R ((le_max_left _ _).trans hx) θ r v b hb hv
  have hvb : ‖v‖ ≤ Real.exp (η * (S + 1)) * N := BUC.norm_radialWeight_ballCutoff_le x S u hη
  have hnear' : ‖a x • h.laboratoryEvolution hp hw.smooth (r + t) r (BUC.ballCutoff x S u) x‖ ≤
      C * (Real.exp (-(η * (s.phaseSpeed * t / 4))) + Real.exp (η * (S + 1)) / Real.sqrt t) * N := by
    unfold v at hnear
    rw [map_smul, BUC.smul_apply] at hnear
    apply hnear.trans
    apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right hvb (Real.sqrt_nonneg t))) hC.le).trans_eq
    unfold b
    ring
  have hfar := h.norm_laboratoryEvolution_ballCutoff_error_le hp hw r ht0.le u x S hη
  rw [add_mul _ _ ‖BUC.scalarAction a u‖]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hfar hnear')

/-! Exterior contraction at a multiple of the rotation period in a small exponential weight. -/
theorem eventually_weighted_exterior_contraction (hne : (fun θ ↦ realToComplex (deriv w θ)) ≠ 0)
    {η₀ ε : ℝ} (hη₀ : 0 < η₀) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∃ η : ℝ, ∃ hη : 0 < η, η ≤ η₀ ∧ ∃ R > 0, ∀ r : ℝ,
      ∀ u : BUC (ℝ^2) H, ∀ x : ℝ^2, R ≤ ‖x‖ →
      let a := BUC.radialWeight hη.le (0 : ℝ^2)
      ‖a x • h.laboratoryEvolution hp hw.smooth (r + t) r u x‖ ≤ ε * ‖BUC.scalarAction a u‖ := by
  obtain ⟨s⟩ := hw.exists_phaseSplit hp hne
  obtain ⟨C, _, hb⟩ := h.exists_weighted_exterior_bound hp hw s
  have hparams := eventually_exists_exponential_weight (A := ↑hp.heatBound)
    (B := ↑hp.heatBound * ‖h.periodicReactionOperator hp.smooth hw.smooth‖)
    (D := ↑hp.heatSpread) (C := C) s.phaseSpeed_pos hη₀ hε
  filter_upwards [eventually_ge_atTop 1, hparams] with t ht ht'
  obtain ⟨S, η, ⟨hη, hsmall⟩, hbound⟩ := ht'
  obtain ⟨R, hR, hnear⟩ := hb t ht S
  refine ⟨η, hη, hsmall, R, hR, fun r u x hx ↦ ?_⟩
  exact (hnear r u x hx hη.le).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))

theorem exists_weighted_realPeriodMap_exterior_contraction
    {η₀ ε : ℝ} (hη₀ : 0 < η₀) (hε : 0 < ε) :
    ∃ j : ℕ, 0 < j ∧ ∃ η : ℝ, ∃ hη : 0 ≤ η, η ≤ η₀ ∧
      (0 < η → (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) ∧ ∃ R > 0,
      ∀ u : BUC (ℝ^2) H, ∀ x : ℝ^2, R ≤ ‖x‖ →
        let a := BUC.radialWeight hη (0 : ℝ^2)
        ‖a x • (h.realPeriodMap hp hw.smooth ^ j) u x‖ ≤ ε * ‖BUC.scalarAction a u‖ := by
  have ht : Tendsto (fun j : ℕ ↦ (j : ℝ) * rotationPeriod ω₀) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (rotationPeriod_pos ω₀)
  by_cases hne : (fun θ ↦ realToComplex (deriv w θ)) = 0
  · obtain ⟨a, rfl⟩ := hw.exists_constant_profile_of_zero_phase hne
    obtain ⟨C, hC, d, hd, hb⟩ := hw.exists_constant_planarLaboratoryEvolution_decay hp
    let b (t : ℝ) := C * Real.exp (-d * t)
    have hlim : Tendsto b atTop (𝓝 0) := by
      simpa only [b, Function.comp_def, id_eq, mul_zero] using
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hd))).const_mul C
    obtain ⟨j, hj, hsmall⟩ := ((eventually_gt_atTop 0).and
      ((hlim.comp ht).eventually (gt_mem_nhds (half_pos hε)))).exists
    let t := (j : ℝ) * rotationPeriod ω₀
    have ht' := (mul_pos (Nat.cast_pos.mpr hj) (rotationPeriod_pos ω₀)).le
    obtain ⟨R, hR, he⟩ := h.exterior_evolution_bound_of_planar_bounds hp hw
      (b := b) (fun s hs r u ↦ by
        simpa only [b, add_sub_cancel_left] using hb (r + s) r (le_add_of_nonneg_right hs) u)
      t ht' _ (half_pos hε)
    refine ⟨j, hj, 0, le_rfl, hη₀.le, fun h ↦ (lt_irrefl _ h).elim, R, hR, fun u x hx ↦ ?_⟩
    have hs : b t < ε / 2 := hsmall
    have hh := he 0 t ⟨ht', le_rfl⟩ u x hx
    rw [zero_add] at hh
    simp only [BUC.scalarAction_radialWeight_zero, h.realPeriodMap_pow hp hw.smooth,
      BUC.radialWeight_apply, neg_zero, zero_mul, Real.exp_zero, one_smul]
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hs]) (norm_nonneg u))
  obtain ⟨j, hj, η, hη, hsmall, R, hR, hb⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (h.eventually_weighted_exterior_contraction hp hw hne hη₀ hε))).exists
  refine ⟨j, hj, η, hη.le, hsmall, fun _ ↦ hne, R, hR, fun u x hx ↦ ?_⟩
  rw [h.realPeriodMap_pow hp hw.smooth]
  simpa only [zero_add] using hb 0 u x hx
end IsSmoothSpiral
end SpiralWave
