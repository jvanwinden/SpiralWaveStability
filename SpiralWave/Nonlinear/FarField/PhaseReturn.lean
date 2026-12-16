/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Nonlinear.CoreRelaxation
public import SpiralWave.Nonlinear.FarField.ExpansionComparison

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

section
namespace IsStableOutgoingWaveTrain
variable {f : H → H} {D : H →ₗ[ℝ] H}

/-! The exact planar trajectory and the quadratic error at its returns. -/

section
variable {K Ω : ℝ} {w : ℝ → H} (h : IsStableOutgoingWaveTrain f D K Ω w)
variable (hp : IsSmoothParabolic f D)
variable {L Q : ℝ≥0} (hL : LipschitzWith L f) (hD : LipschitzWith Q (fderiv ℝ f))

theorem nonlinearEvolution_planarProfile (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    hp.nonlinearEvolution hL t (h.planarProfile r) = h.planarProfile (r + t) :=
  hp.nonlinearEvolution_eq hL (u := fun s ↦ h.planarProfile (r + s))
    (h.planarProfile_isRDESolution r) (by rw [add_zero]) ht

include hD in
theorem exists_planar_linearization_bound {T η : ℝ} (hT : 0 ≤ T) (hη : 0 ≤ η) :
    ∃ C ≥ 0, ∀ (c : ℝ^2) (r : ℝ) (u v : BUC (ℝ^2) H), ∀ t ∈ Icc 0 T,
      ‖BUC.scalarAction (BUC.radialWeight (add_nonneg hη hη) c)
          (hp.nonlinearEvolution hL t u - hp.nonlinearEvolution hL t v -
            h.planarLaboratoryEvolution hp (r + t) r (u - v))‖ ≤
        C * (‖BUC.scalarAction (BUC.radialWeight hη c) (v - h.planarProfile r)‖ +
          ‖BUC.scalarAction (BUC.radialWeight hη c) (u - v)‖) *
            ‖BUC.scalarAction (BUC.radialWeight hη c) (u - v)‖ := by
  obtain ⟨C, hC, hb⟩ := hp.exists_double_weighted_remainder_bound hL hD hη hη hT
    (norm_nonneg (h.planarReactionCoefficient hp.smooth))
  refine ⟨C, hC, fun c r u v t ht ↦ ?_⟩
  let A := fun s ↦ h.planarLaboratoryReactionCoefficient hp.smooth (r + s)
  have he (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ^2) :
      A s x = fderiv ℝ f (hp.nonlinearEvolution hL s (h.planarProfile r) x) := by
    rw [h.nonlinearEvolution_planarProfile hp hL r hs.1]
    exact h.planarLaboratoryReactionCoefficient_apply _ _ _
  have hh := hb c (h.planarProfile r) u v A _
    ((h.continuous_planarLaboratoryReactionCoefficient hp.smooth).comp
      (continuous_const.add continuous_id))
    (fun s _ ↦ h.norm_planarLaboratoryReactionOperator_le hp (r + s)) he
    (h.planarLaboratoryEvolution_mild hp r (u - v)) t ht
  rwa [max_eq_left ht.1] at hh

variable {ω₀ : ℝ} {m : ℤ} (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)

theorem nonlinearEvolution_planarProfile_period (j : ℕ) :
    hp.nonlinearEvolution hL (j * rotationPeriod ω₀) (hw.planarProfile 0) = hw.planarProfile 0 := by
  rw [hw.nonlinearEvolution_planarProfile hp hL 0
    (mul_nonneg (Nat.cast_nonneg _) (rotationPeriod_pos ω₀).le)]
  simpa only [nsmul_eq_mul] using hw.planarProfile_time_periodic.nsmul j 0

include hD in
theorem exists_planarReturn_error_bound (j : ℕ) :
    ∃ C ≥ 0, ∀ u : BUC (ℝ^2) H,
      hp.nonlinearEvolution hL (j * rotationPeriod ω₀) u = u →
      ‖BUC.scalarAction (BUC.radialWeight (add_nonneg (zero_le_one : (0 : ℝ) ≤ 1) zero_le_one) 0)
          (u - hw.planarProfile 0 - hw.planarReturn hp (j * rotationPeriod ω₀)
            (u - hw.planarProfile 0))‖ ≤
        C * ‖BUC.scalarAction (BUC.radialWeight zero_le_one 0) (u - hw.planarProfile 0)‖ ^ 2 := by
  have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (rotationPeriod_pos ω₀).le
  obtain ⟨C, hC, hb⟩ := hw.exists_planar_linearization_bound hp hL hD ht zero_le_one
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have hh := hb 0 (-(j * rotationPeriod ω₀)) u (hw.planarProfile 0) _ ⟨ht, le_rfl⟩
  rw [hu, hw.nonlinearEvolution_planarProfile_period hp hL, neg_add_cancel,
    hw.planarProfile_neg_period, sub_self, map_zero, norm_zero, zero_add, mul_assoc, ← sq] at hh
  exact hh
end

/-! Local rigidity at the planar wave for exact nonlinear returns.
The normalization can be much smaller than the global distance to the wave. -/
variable {K ω₀ : ℝ} {m : ℤ} {w : ℝ → H} (h : IsStableOutgoingWaveTrain f D K (m * ω₀) w)
variable (hp : IsSmoothParabolic f D)
variable {L Q : ℝ≥0} (hL : LipschitzWith L f) (hD : LipschitzWith Q (fderiv ℝ f))
open Topology

variable {ι : Type*} {l : Filter ι} {d : ι → ℝ} {v u : ι → BUC (ℝ^2) H}
include hD in
theorem rescaled_planarReturn_error (j : ℕ) (hd : Tendsto d l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < d i) (hu : BUC.HasExponentialBound l u)
    (he : ∀ᶠ i in l, d i • u i = v i - h.planarProfile 0)
    (hv : ∀ i, hp.nonlinearEvolution hL (j * rotationPeriod ω₀) (v i) = v i) :
    BUC.LocallyVanishes l (fun i ↦ u i - h.planarReturn hp (j * rotationPeriod ω₀) (u i)) := by
  obtain ⟨C, hC, hb⟩ := h.exists_planarReturn_error_bound hp hL hD j
  apply BUC.locallyVanishes_of_rescaled_quadratic hd hpos hu hC
  filter_upwards [he] with i hi
  rw [hi]
  exact hb _ (hv i)

include hD in
theorem nonlinear_planar_rigidity (hne : (fun θ ↦ realToComplex (deriv w θ)) ≠ 0)
    (hd : Tendsto d l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < d i)
    (he : ∀ᶠ i in l, d i • u i = v i - h.planarProfile 0)
    (hv : ∀ j : ℕ, ∀ i, hp.nonlinearEvolution hL (j * rotationPeriod ω₀) (v i) = v i)
    (hu : BUC.HasExponentialBound l u) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ R : ℝ, ∀ᶠ i in l, ∀ x : ℝ^2, ‖x‖ ≤ R → |x 0| ≤ 2 * Real.pi / |K| → ‖u i x‖ ≤ M)
    (hinc : BUC.LocallyBoundedBy l (fun i ↦ BUC.translate !₂[2 * Real.pi / |K|, 0] (u i) - u i) M) :
    ∃ b : ι → ℝ, (∃ B ≥ 0, ∀ᶠ i in l, |b i| ≤ B) ∧
      BUC.LocallyVanishes l (fun i ↦ u i - b i • h.planarPhaseBUC) := by
  apply h.planarReturn_rigidity hp hne hu hM hb hinc
  apply frequently_atTop.mpr
  intro T
  have ht : Tendsto (fun j : ℕ ↦ (j : ℝ) * rotationPeriod ω₀) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (rotationPeriod_pos ω₀)
  obtain ⟨j, hj⟩ := (ht.eventually (eventually_ge_atTop T)).exists
  have htj := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (rotationPeriod_pos ω₀).le
  exact ⟨_, hj, h.planarReturn_phase hp htj (h.rotationPeriod_phase j),
    h.planarReturn_translate_period hp htj,
    h.rescaled_planarReturn_error hp hL hD j hd hpos hu he (hv j)⟩
end IsStableOutgoingWaveTrain

namespace IsSmoothSpiral
variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}
variable (h : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)
variable (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)
open Topology

variable {L Q : ℝ≥0} (hL : LipschitzWith L f) (hD : LipschitzWith Q (fderiv ℝ f))

/-! Inverse-radius control of the best radial phase fit. The proof uses
outgoing planar dynamics and the exact rotation period of the spiral. -/
theorem profileBUC_nat_mul (j : ℕ) :
    hp.nonlinearEvolution hL (j * rotationPeriod ω₀) (h.profileBUC hw.smooth) =
      h.profileBUC hw.smooth := by
  rw [h.nonlinearEvolution_reference hp hw.smooth hL
    (mul_nonneg (Nat.cast_nonneg _) (rotationPeriod_pos ω₀).le), h.referenceBUC_nat_mul]

theorem nonlinearEvolution_radialFrame_period (j : ℕ) (r θ : ℝ) :
    hp.nonlinearEvolution hL (j * rotationPeriod ω₀) (h.radialFrame hw r θ) =
      h.radialFrame hw r θ := by
  rw [radialFrame, ← hp.affinePullback_nonlinearEvolution, h.profileBUC_nat_mul hp hw hL]

include h hp hw hL hD in
theorem radialFitError_rate (hne : (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) :
    ∃ C ≥ 0, ∀ r ≥ 0, ∀ θ, r * radialFitError U w K r θ ≤ C := by
  by_contra hbad
  obtain ⟨p⟩ := h.exists_radialFitSequence hw hbad
  obtain ⟨hu, hb, hi⟩ := h.normalizedFrame_bounds hp hw p
  obtain ⟨b, hbound, hphase⟩ := hw.nonlinear_planar_rigidity hp hL hD hne p.error_tendsto
    (Eventually.of_forall p.error_pos)
    (Eventually.of_forall fun i ↦ h.smul_normalizedFrame hw (p.center i) (p.θ i) (p.error_pos i))
    (fun j i ↦ h.nonlinearEvolution_radialFrame_period hp hw hL j _ _) hu (by norm_num) hb hi
  exact h.normalizedFrame_not_phase hw p b hbound hphase

/-! Quantitative local comparison with a planar solution, uniform in time.
A single phase is used throughout each space-time window. -/
theorem nonlinearEvolution_radialFrame_apply (r θ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ^2) :
    hp.nonlinearEvolution hL t (h.radialFrame hw r θ) x =
      U (rotate (-ω₀ * t) (rotate θ x + polarPoint r θ)) := by
  rw [radialFrame, ← hp.affinePullback_nonlinearEvolution,
    h.nonlinearEvolution_reference hp hw.smooth hL ht]
  rfl

theorem nonlinearEvolution_shiftedPlanarProfile_apply (β : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ^2) :
    hp.nonlinearEvolution hL t (hw.shiftedPlanarProfile β) x = w (K * x 0 + β - m * ω₀ * t) := by
  rw [IsStableOutgoingWaveTrain.shiftedPlanarProfile, ← hp.affinePullback_nonlinearEvolution,
    hw.nonlinearEvolution_planarProfile hp hL 0 ht, zero_add]
  change w (K * (x 0 + β / K) - m * ω₀ * t) = _
  rw [mul_add, mul_div_cancel₀ _ hw.wavenumber]

include hD in
theorem weighted_planar_rate (hne : (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) (T : ℝ) :
    ∃ B ≥ 0, ∀ r > 0, ∀ θ, ∃ β : ℝ, |β| ≤ 2 * Real.pi ∧ ∀ t ∈ Icc 0 T,
      ‖BUC.scalarAction (BUC.radialWeight zero_le_one 0)
        (hp.nonlinearEvolution hL t (h.radialFrame hw r θ) -
          hp.nonlinearEvolution hL t (hw.shiftedPlanarProfile β))‖ ≤ B / r := by
  obtain ⟨C, hC, hfit⟩ := h.radialFitError_rate hp hw hL hD hne
  obtain ⟨B, hB, hinit⟩ := h.weighted_radialFrame_rate_of_fit hp hw hC hfit
  have hM := hp.weightedGrowthBound_nonneg L T 1
  refine ⟨hp.weightedGrowthBound L T 1 * B, mul_nonneg hM hB, fun r hr θ ↦ ?_⟩
  obtain ⟨β, hβ, hb⟩ := hinit r hr θ
  refine ⟨β, hβ, fun t ht ↦ ?_⟩
  rw [mul_div_assoc]
  exact (hp.norm_weighted_nonlinearEvolution_sub_le hL zero_le_one 0 ht _ _).trans
    (mul_le_mul_of_nonneg_left hb hM)

include h hp hw hL hD in
/-- The same phase controls the value and gradient at inverse-radius order.
Both solutions return after one period, so smoothing applies to their initial difference. -/
theorem exists_planarComparison (hne : (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) :
    Nonempty (PlanarComparison U w ω₀ m K) := by
  have hT := rotationPeriod_pos ω₀
  obtain ⟨A, hA, hfit⟩ := h.weighted_planar_rate hp hw hL hD hne (rotationPeriod ω₀)
  obtain ⟨B, hB, hd⟩ := hp.exists_return_gradient_bound hT hL
  choose β hβ hb using fun r θ ↦ hfit (max 1 r) (zero_lt_one.trans_le (le_max_left _ _)) θ
  refine ⟨⟨β, max A (B * A), le_max_of_le_left hA, hβ, fun r hr θ t x ↦ ?_,
    fun r hr θ x ↦ ?_⟩⟩
  · have hper : Function.Periodic (fun s ↦ planarDiscrepancy U w ω₀ m K r θ (β r θ) s x)
        (rotationPeriod ω₀) := by
      intro s
      dsimp only [planarDiscrepancy]
      simp only [sub_add_eq_add_sub]
      exact congrArg₂ (· - ·) (congrArg U (rotate_time_periodic ω₀ _ s))
        (hw.planarPhase_time_periodic _ s)
    obtain ⟨s, hs, he⟩ := hper.exists_mem_Ico hT t 0
    rw [zero_add] at hs
    have hh := (BUC.norm_apply_le_weighted zero_le_one 0 _ x).trans
      (mul_le_mul_of_nonneg_left (hb r θ s ⟨hs.1, hs.2.le⟩) (Real.exp_pos _).le)
    rw [BUC.sub_apply, h.nonlinearEvolution_radialFrame_apply hp hw hL _ _ hs.1,
      nonlinearEvolution_shiftedPlanarProfile_apply hp hw hL _ hs.1, dist_zero_right, one_mul,
      max_eq_right hr] at hh
    rw [he, planarDiscrepancy, sub_add_eq_add_sub]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hr)) (Real.exp_pos _).le)
  · have hu := h.nonlinearEvolution_radialFrame_period hp hw hL 1 r θ
    have hv := hw.nonlinearEvolution_planarProfile_period hp hL 1
    simp only [Nat.cast_one, one_mul] at hu hv
    have hw' : hp.nonlinearEvolution hL (rotationPeriod ω₀) (hw.shiftedPlanarProfile (β r θ)) =
        hw.shiftedPlanarProfile (β r θ) := by
      rw [IsStableOutgoingWaveTrain.shiftedPlanarProfile, ← hp.affinePullback_nonlinearEvolution, hv]
    have he : planarDiscrepancy U w ω₀ m K r θ (β r θ) 0 =
        ⇑(h.radialFrame hw r θ - hw.shiftedPlanarProfile (β r θ)) := by
      funext y
      rw [planarDiscrepancy, mul_zero, rotate_zero, mul_zero, sub_zero, BUC.sub_apply,
        h.radialFrame_apply, hw.shiftedPlanarProfile_apply]
    rw [he]
    specialize hb r θ
    rw [max_eq_right hr] at hb
    have hh := hd _ _ hu hw' _ hb x
    rw [← mul_div_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hr)) (Real.exp_pos _).le)
end IsSmoothSpiral

variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

/-! Reduction of the exterior estimate to discrete return times with
a small perturbation on a linearly expanding disk. -/

namespace IsSmoothSpiral
variable (hs : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)
variable (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)
variable {L : ℝ≥0} (hf : LipschitzWith L f)

def IsReturnOrbit (v : ℕ → BUC (ℝ^2) H) : Prop :=
  ∀ k j : ℕ, v (k + j) = hp.nonlinearEvolution hf (j * rotationPeriod ω₀)
    (v k + hs.profileBUC hw.smooth) - hs.profileBUC hw.smooth

def HasDiscreteExteriorEstimate (c : ℝ) : Prop :=
  ∃ B ≥ 0, ∃ δ > 0, ∀ E ≥ 0, ∀ v, hs.IsReturnOrbit hp hw hf v → ‖v 0‖ ≤ E →
    ∀ N : ℕ, (∀ k ≤ N, ‖v k‖ ≤ δ) →
    (∀ k ≤ N, ∀ x : ℝ^2, ‖x‖ ≤ c * k → ‖v k x‖ ≤ E) → ‖v N‖ ≤ B * E

theorem perturbationBUC_nat_mul (u : BUC (ℝ^2) H) (k : ℕ) :
    hs.perturbationBUC hp hw hf u (k * rotationPeriod ω₀) =
      hp.nonlinearEvolution hf (k * rotationPeriod ω₀) u - hs.profileBUC hw.smooth := by
  rw [perturbationBUC, hs.referenceBUC_nat_mul]

theorem perturbationBUC_isReturnOrbit (u : BUC (ℝ^2) H) :
    hs.IsReturnOrbit hp hw hf (fun k ↦ hs.perturbationBUC hp hw hf u (k * rotationPeriod ω₀)) := by
  intro k j
  have hT := (rotationPeriod_pos ω₀).le
  dsimp only
  rw [hs.perturbationBUC_nat_mul, hs.perturbationBUC_nat_mul, sub_add_cancel, Nat.cast_add, add_mul]
  rw [hp.nonlinearEvolution_add hf _ (mul_nonneg (Nat.cast_nonneg k) hT)
    (mul_nonneg (Nat.cast_nonneg j) hT)]

theorem IsReturnOrbit.early_bound {hs : IsSmoothSpiral f D ω₀ m U K w}
    {hp : IsSmoothParabolic f D} {hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w}
    {hf : LipschitzWith L f} {v : ℕ → BUC (ℝ^2) H}
    (hv : hs.IsReturnOrbit hp hw hf v) {j J : ℕ} (hj : j ≤ J) :
    ‖v j‖ ≤ hp.diffusionSemigroup.growthBound L (J * rotationPeriod ω₀) * ‖v 0‖ := by
  have hh := hv 0 j
  rw [zero_add] at hh
  have he := hp.nonlinearEvolution_norm_sub_le_of_le hf
    (v 0 + hs.profileBUC hw.smooth) (hs.profileBUC hw.smooth)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (rotationPeriod_pos ω₀).le)
  rw [hs.profileBUC_nat_mul hp hw hf, add_sub_cancel_right, ← hh] at he
  exact he

theorem perturbationBUC_remainder (u : BUC (ℝ^2) H) (N : ℕ) {H₀ : ℝ}
    (hN : N * rotationPeriod ω₀ ≤ H₀) (hN' : H₀ < ((N : ℝ) + 1) * rotationPeriod ω₀) :
    ‖hs.perturbationBUC hp hw hf u H₀‖ ≤ hp.diffusionSemigroup.growthBound L (rotationPeriod ω₀) *
      ‖hs.perturbationBUC hp hw hf u (N * rotationPeriod ω₀)‖ := by
  let T := rotationPeriod ω₀
  let t := H₀ - N * T
  have ht : 0 ≤ t := sub_nonneg.mpr hN
  have ht' : t ≤ T := by unfold t T; nlinarith
  have h0 := mul_nonneg (Nat.cast_nonneg N) (rotationPeriod_pos ω₀).le
  have he : N * T + t = H₀ := add_sub_cancel _ _
  have hn := hp.nonlinearEvolution_norm_sub_le_of_le hf
    (hp.nonlinearEvolution hf (N * T) u) (hs.profileBUC hw.smooth) ht'
  have heq : hp.nonlinearEvolution hf t (hs.profileBUC hw.smooth) = hs.referenceBUC hw.smooth H₀ := by
    rw [hs.nonlinearEvolution_reference hp hw.smooth hf ht]
    have hper := (hs.referenceBUC_periodic hw.smooth).nsmul N t
    rw [nsmul_eq_mul, add_comm, he] at hper
    exact hper.symm
  rw [← hp.nonlinearEvolution_add hf _ h0 ht, he, heq] at hn
  rw [hs.perturbationBUC_nat_mul]
  exact hn

theorem exteriorEstimate_of_discrete {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (he : ∀ c > 0, hs.HasDiscreteExteriorEstimate hp hw hf c) :
    hs.HasExteriorEstimate hp hw hf η κ hη.le := by
  let T := rotationPeriod ω₀
  have hT := rotationPeriod_pos ω₀
  let c := κ * T / η
  have hc : 0 < c := div_pos (mul_pos hκ hT) hη
  obtain ⟨B, hB, δ, hδ, hb⟩ := he c hc
  let M := hp.diffusionSemigroup.growthBound L T
  have hM : 0 ≤ M := zero_le_one.trans (hp.diffusionSemigroup.one_le_growthBound L T)
  refine ⟨0, M * B, mul_nonneg hM hB, δ, hδ, 1, zero_lt_one,
    fun E hE u hu H₀ hH hs' hd x _ ↦ ?_⟩
  let N := ⌊H₀ / T⌋₊
  have hH0 := zero_le_one.trans hH
  have hN : (N : ℝ) * T ≤ H₀ := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg hH0 hT.le))
  have hN' : H₀ < ((N : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (H₀ / T))
  have hk (k : ℕ) (h : k ≤ N) : (k : ℝ) * T ∈ Icc 0 H₀ :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hT.le, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hT.le).trans hN⟩
  let v := fun k : ℕ ↦ hs.perturbationBUC hp hw hf u (k * T)
  have hi : ‖v 0‖ ≤ E := by
    unfold v
    rw [Nat.cast_zero, zero_mul, perturbationBUC_zero]
    exact hu
  have hv : ‖v N‖ ≤ B * E := by
    refine hb E hE.1 v (hs.perturbationBUC_isReturnOrbit hp hw hf u) hi N
      (fun k h ↦ hs' _ (hk k h)) (fun k h y hy ↦ ?_)
    apply (BUC.norm_apply_le_weighted hη.le 0 _ y).trans
    apply (mul_le_mul_of_nonneg_left (hd _ (hk k h)) (Real.exp_pos _).le).trans
    rw [dist_zero_right, mul_comm E, ← mul_assoc, ← Real.exp_add]
    apply mul_le_of_le_one_left hE.1
    apply Real.exp_le_one_iff.mpr
    have hh := mul_le_mul_of_nonneg_left hy hη.le
    rw [← mul_assoc, show η * c = κ * T from mul_div_cancel₀ _ hη.ne'] at hh
    linarith
  have hn := hs.perturbationBUC_remainder hp hw hf u N hN hN'
  exact ((hs.perturbationBUC hp hw hf u H₀).norm_apply_le x).trans
    (hn.trans ((mul_le_mul_of_nonneg_left hv hM).trans_eq (mul_assoc _ _ _).symm))
end IsSmoothSpiral

variable {L : ℝ≥0} (hf : LipschitzWith L f)

namespace PlanarComparison
variable (q : PlanarComparison U w ω₀ m K) (hs : IsSmoothSpiral f D ω₀ m U K w)
variable (hp : IsSmoothParabolic f D)
variable (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)

theorem radialFrame_evolution_bound {r a : ℝ} (hr : 1 ≤ r) (ha : r⁻¹ ≤ a ^ 2)
    (θ : ℝ) {b : ℝ} (hb : ‖b‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (x : ℝ^2) :
    ‖hp.nonlinearEvolution hf t (hs.radialFrame hw r θ) (x + planePhaseShift K b) -
      w (K * x 0 - (m * ω₀) * t + (q.phase r θ + b))‖ ≤
      Real.exp (1 / |K|) * q.bound * a ^ 2 * Real.exp (2 * ‖x‖) := by
  have hh := q.profile r hr θ t (x + planePhaseShift K b)
  rw [planarDiscrepancy, PiLp.add_apply, planePhaseShift_zero, mul_add,
    mul_div_cancel₀ _ hw.wavenumber, div_eq_mul_inv,
    show K * x 0 + b - m * ω₀ * t + q.phase r θ =
      K * x 0 - m * ω₀ * t + (q.phase r θ + b) by ring] at hh
  rw [hs.nonlinearEvolution_radialFrame_apply hp hw hf _ _ ht]
  apply hh.trans
  have hx : ‖x + planePhaseShift K b‖ ≤ 1 / |K| + 2 * ‖x‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_planePhaseShift]
    linarith [div_le_div_of_nonneg_right hb (abs_nonneg K), norm_nonneg x]
  have hq := q.bound_nonneg
  apply (mul_le_mul (Real.exp_le_exp.mpr hx) (mul_le_mul_of_nonneg_left ha hq)
    (by positivity) (Real.exp_pos _).le).trans_eq
  rw [Real.exp_add]
  ring
end PlanarComparison

/-! Linear propagation of localized errors about the actual initial state
of a nonlinear return, expressed in phase-aligned coordinates. -/

namespace PlanarComparison
variable (q : PlanarComparison U w ω₀ m K) {hs : IsSmoothSpiral f D ω₀ m U K w}
variable {hp : IsSmoothParabolic f D} {hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w}
variable {L Q : ℝ≥0} (hf : LipschitzWith L f) (hD : LipschitzWith Q (fderiv ℝ f))

def alignedState
    (hs : IsSmoothSpiral f D ω₀ m U K w) (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)
    (r θ : ℝ) (u : BUC (ℝ^2) H) : BUC (ℝ^2) H :=
  q.alignedFrame r θ (u + hs.profileBUC hw.smooth)

omit [FiniteDimensional ℝ H] in
theorem alignedState_apply (r θ : ℝ) (u : BUC (ℝ^2) H) (x : ℝ^2) :
    q.alignedState hs hw r θ u (x + q.offset r θ) =
      u (rotate θ x + polarPoint r θ) + hs.radialFrame hw r θ x := q.alignedFrame_add _ _ _ _

theorem alignedState_return {v : ℕ → BUC (ℝ^2) H} (hv : hs.IsReturnOrbit hp hw hf v)
    (k j : ℕ) (r θ : ℝ) :
    hp.nonlinearEvolution hf (j * rotationPeriod ω₀) (q.alignedState hs hw r θ (v k)) =
      q.alignedState hs hw r θ (v (k + j)) := by
  rw [alignedState, alignedState, hv, sub_add_cancel, alignedFrame,
    hp.affinePullback_nonlinearEvolution]

omit [FiniteDimensional ℝ H] in
theorem alignedState_bound {r : ℝ} (hr : 1 ≤ r) (θ : ℝ) (u : BUC (ℝ^2) H) :
    ‖BUC.scalarAction (BUC.radialWeight zero_le_one 0)
      (q.alignedState hs hw r θ u - hw.planarProfile 0)‖ ≤
      ‖u‖ + Real.exp (2 * Real.pi / |K|) * (q.bound / r) := by
  rw [alignedState, map_add, add_sub_assoc, map_add]
  apply (norm_add_le _ _).trans
  exact add_le_add ((BUC.norm_radialWeight_smul_le _ _ _).trans_eq (q.norm_alignedFrame _ _ _))
    (q.norm_weighted_alignedFrame_sub hs hw hr θ)

include hD in
theorem exists_aligned_difference_bound (j : ℕ) (R : ℝ) :
    ∃ C ≥ 0, ∀ v, hs.IsReturnOrbit hp hw hf v → ∀ k : ℕ, ∀ r ≥ 1, ∀ θ,
    ∀ e : BUC (ℝ^2) H, ∀ x : ℝ^2, ‖x‖ ≤ R →
      let t := (j : ℝ) * rotationPeriod ω₀
      let y := x + q.offset r θ
      let U₀ := q.alignedState hs hw r θ (v k)
      let E := ‖BUC.scalarAction (BUC.radialWeight zero_le_one 0) e‖
      ‖q.alignedState hs hw r θ (v (k + j)) y -
        hp.nonlinearEvolution hf t (U₀ - e) y - hw.planarReturn hp t e y‖ ≤
        C * (‖v k‖ + Real.exp (2 * Real.pi / |K|) * (q.bound / r) + E) * E := by
  have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (rotationPeriod_pos ω₀).le
  obtain ⟨C, hC, hc⟩ := hw.exists_planar_linearization_bound hp hf hD ht zero_le_one
  let A := Real.exp ((1 + 1) * (R + 2 * Real.pi / |K|))
  have hA : 0 ≤ A := (Real.exp_pos _).le
  refine ⟨A * C, by positivity, fun v hv k r hr θ e x hx ↦ ?_⟩
  let t := (j : ℝ) * rotationPeriod ω₀
  let y := x + q.offset r θ
  let U₀ := q.alignedState hs hw r θ (v k)
  have he := hc 0 (-t) (U₀ - e) U₀ t ⟨ht, le_rfl⟩
  rw [neg_add_cancel, hw.planarProfile_neg_period, sub_right_comm U₀ e, sub_self, zero_sub,
    map_neg, map_neg, norm_neg, show ∀ a b c : BUC (ℝ^2) H, a - b - -c = -(b - a - c) from
      fun a b c ↦ by abel, map_neg, norm_neg] at he
  have hy : Real.exp ((1 + 1) * dist y 0) ≤ A := by
    rw [dist_zero_right]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add hx (q.norm_offset_le r θ))) (by norm_num))
  let V := hp.nonlinearEvolution hf t U₀ - hp.nonlinearEvolution hf t (U₀ - e)
  have hb := BUC.norm_apply_le_weighted (add_nonneg zero_le_one zero_le_one) 0
    (V - hw.planarReturn hp t e) y
  dsimp only [V, U₀, t] at hb
  rw [BUC.sub_apply, BUC.sub_apply, q.alignedState_return hf hv] at hb
  apply hb.trans
  rw [mul_assoc A, mul_assoc A]
  apply mul_le_mul hy _ (norm_nonneg _) hA
  dsimp only [U₀, t] at he
  rw [q.alignedState_return hf hv] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left (q.alignedState_bound hr θ (v k)) _) hC)
    (norm_nonneg _))
end PlanarComparison
end

variable {f : H → H} {D : H →ₗ[ℝ] H}

namespace BlochPhaseSplit.GradientCorrectors
variable {K Ω : ℝ} {w : ℝ → H} {h : IsStableOutgoingWaveTrain f D K Ω w}
variable {hp : IsSmoothParabolic f D}
variable {s : BlochPhaseSplit h hp} (g : s.GradientCorrectors)

/-! Uniform first-order comparison of local nonlinear planar fits. -/
theorem planarFit_deriv_smul (θ : ℝ) (z : ℝ × ℝ) (P : PlanarQuadratic) :
    HasDerivAt (fun t : ℝ ↦ g.planarFit θ z (t • P))
      (s.phaseJet θ (P.eval z) (P.first z) P.dxx P.dyy) 0 := by
  let a := fun t : ℝ ↦ θ + t * P.value
  have ha : HasDerivAt a P.value 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0 : ℝ)).mul_const P.value).const_add θ)
  have hc : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have h₀ : a 0 = θ := by simp [a]
  have hw := ((h.smooth.differentiable (by simp) _).hasDerivAt.scomp 0 ha).sub_const (w θ)
  let l := fun t ↦ linearIncrement s (a t) P z
  let q := fun t ↦ g.correction (a t) P (P.linearPart.eval z)
  have hl : ContDiff ℝ ∞ l := linearIncrement_contDiff s hc contDiff_const contDiff_const
  have hq : ContDiff ℝ ∞ q := g.correction_contDiff hc contDiff_const contDiff_const
  have h₁ := (hasDerivAt_id' (0 : ℝ)).smul (hl.differentiable (by simp) 0).hasDerivAt
  have h₂ := ((hasDerivAt_id' (0 : ℝ)).pow 2).smul (hq.differentiable (by simp) 0).hasDerivAt
  have he (t : ℝ) : g.planarFit θ z (t • P) = w (a t) - w θ + (t • l t + t ^ 2 • q t) := by
    rw [planarFit, PlanarQuadratic.value_smul, increment_smul]
  simp only [he]
  apply (hw.add (h₁.add h₂)).congr_deriv
  norm_num [l, h₀, linearIncrement, phaseJet]
  module

theorem planarFit_fderiv (θ : ℝ) (z : ℝ × ℝ) (P : PlanarQuadratic) :
    fderiv ℝ (g.planarFit θ z) 0 P = s.phaseJet θ (P.eval z) (P.first z) P.dxx P.dyy := by
  have hd : ContDiff ℝ ∞ (g.planarFit θ z) :=
    g.planarFit_contDiff contDiff_const contDiff_const contDiff_id
  apply ((hd.differentiable (by simp) 0).hasFDerivAt.hasLineDerivAt P).unique
  simpa only [HasLineDerivAt, zero_add] using g.planarFit_deriv_smul θ z P

theorem planarFit_period {d : ℝ} (hd : Periodic w d) (z : ℝ × ℝ) :
    Periodic (fun θ ↦ g.planarFit θ z) d := by
  intro θ
  funext P
  change g.planarFit (θ + d) z P = g.planarFit θ z P
  rw [planarFit, planarFit, add_right_comm θ d, hd, hd, g.increment_period hd]

theorem exists_planarFit_quadratic_difference (R : ℝ) :
    ∃ C ≥ 1, ∀ θ z, ‖z‖ ≤ R → ∀ r ≤ (1 : ℝ), ∀ P Q : PlanarQuadratic, ‖P‖ ≤ r → ‖Q‖ ≤ r →
      ‖g.planarFit θ z P - g.planarFit θ z Q -
        s.phaseJet θ ((P - Q).eval z) ((P - Q).first z) (P - Q).dxx (P - Q).dyy‖ ≤
        C * r * ‖P - Q‖ := by
  let F := fun x : ℝ × ℝ × ℝ ↦ g.planarFit x.1 x.2
  have hf : ContDiff ℝ ∞ (uncurry F) :=
    g.planarFit_contDiff contDiff_fst.fst contDiff_fst.snd contDiff_snd
  obtain ⟨C, hC, hc⟩ := uniform_quadratic_difference hf
    ((isCompact_Icc (a := 0) (b := 2 * Real.pi)).prod (isCompact_closedBall 0 R))
  refine ⟨C, hC, fun θ z hz r hr P Q hP hQ ↦ ?_⟩
  obtain ⟨φ, hφ, he⟩ := (g.planarFit_period h.periodic z).exists_mem_Ico Real.two_pi_pos θ 0
  rw [zero_add] at hφ
  change g.planarFit θ z = g.planarFit φ z at he
  rw [← g.planarFit_fderiv, he]
  exact hc (φ, z) ⟨Ico_subset_Icc_self hφ, by simpa using hz⟩ r hr _ _ hP hQ

/-! A planar profile evaluated at the full phase, gradient and Hessian
at a single point. -/
def pointModel (θ : ℝ) (P : PlanarQuadratic) := g.planarFit θ 0 P

theorem pointModel_apply (θ : ℝ) (P : PlanarQuadratic) :
    g.pointModel θ P = w (θ + P.value) - w θ +
      (P.dx • s.firstProfile (θ + P.value) - P.dxx • s.longitudinalProfile (θ + P.value) -
        P.dyy • s.transverseProfile (θ + P.value) +
        (P.dx ^ 2 • g.nx (θ + P.value) + P.dy ^ 2 • g.ny (θ + P.value))) := by
  simp only [pointModel, planarFit, increment, phaseJet, PlanarQuadratic.eval_zero,
    PlanarQuadratic.first_zero, correction, PlanarQuadratic.linearPart, sub_self, zero_smul,
    zero_add, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
  rfl

theorem pointModel_contDiff : ContDiff ℝ ∞ (uncurry g.pointModel) :=
  g.planarFit_contDiff contDiff_fst contDiff_const contDiff_snd

theorem pointModel_period {d : ℝ} (hd : Periodic w d) : Periodic g.pointModel d :=
  g.planarFit_period hd 0

theorem exists_pointModel_bounds :
    ∃ C ≥ 0, ∀ θ (P Q : PlanarQuadratic), ‖P‖ ≤ 1 → ‖Q‖ ≤ 1 →
      ‖g.pointModel θ P - g.pointModel θ Q‖ ≤ C * ‖P - Q‖ := by
  obtain ⟨C, hC, hc⟩ := uniform_difference_bound g.pointModel_contDiff
    (isCompact_Icc (a := 0) (b := 2 * Real.pi)) 1
  refine ⟨C, hC, fun θ P Q hP hQ ↦ ?_⟩
  obtain ⟨φ, hφ, he⟩ := (g.pointModel_period h.periodic).exists_mem_Ico Real.two_pi_pos θ 0
  rw [zero_add] at hφ
  rw [he]
  exact hc φ (Ico_subset_Icc_self hφ) _ _ hP hQ

theorem exists_pointModel_phase_bound :
    ∃ C ≥ 0, ∀ P : PlanarQuadratic, ‖P‖ ≤ 1 → ∀ θ φ,
      ‖g.pointModel θ P - g.pointModel φ P‖ ≤ C * ‖P‖ * |θ - φ| := by
  let F : ℝ → ℝ → PlanarQuadratic → H := fun θ _ ↦ g.pointModel θ
  have hc : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × PlanarQuadratic ↦ F z.1.1 z.1.2 z.2) :=
    g.pointModel_contDiff.comp (contDiff_fst.fst.prodMk contDiff_snd)
  obtain ⟨C, hC, hb⟩ := periodic_family_difference (F := F) Real.two_pi_pos hc
    (fun _ P θ ↦ congrFun (g.pointModel_period h.periodic θ) P)
    (fun θ x ↦ by simp [F, pointModel, planarFit]) (isCompact_singleton (x := (0 : ℝ)))
  exact ⟨C, hC, hb 0 (mem_singleton _)⟩

theorem exists_pointModel_quadratic_difference :
    ∃ C ≥ 0, ∀ θ (A B : PlanarQuadratic), ‖A‖ + ‖B‖ ≤ 1 →
      ‖g.pointModel θ (A + B) - g.pointModel θ A -
        s.phaseJet θ B.value B.dx B.dxx B.dyy‖ ≤ C * (‖A‖ + ‖B‖) * ‖B‖ := by
  obtain ⟨C, hC, hc⟩ := g.exists_planarFit_quadratic_difference 0
  refine ⟨C, zero_le_one.trans hC, fun θ A B hAB ↦ ?_⟩
  have hh := hc θ 0 (by simp) _ hAB (A + B) A (norm_add_le _ _)
    (le_add_of_nonneg_right (norm_nonneg B))
  simpa only [pointModel, add_sub_cancel_left, PlanarQuadratic.eval_zero,
    PlanarQuadratic.first_zero] using hh
end BlochPhaseSplit.GradientCorrectors

namespace PlanarComparison
variable {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H} (q : PlanarComparison U w ω₀ m K)

section
variable (hs : IsSmoothSpiral f D ω₀ m U K w) {hp : IsSmoothParabolic f D}
variable {hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w} {s : BlochPhaseSplit hw hp}
variable (g : s.GradientCorrectors)

/-! Local modulation around a translated copy of the exact spiral.
The fitted amplitude shifts the spiral. Only the derivative terms
of the phase use planar profiles. -/
def spiralFit (r θ : ℝ) (P : PlanarQuadratic) (x : ℝ^2) : H :=
  hs.radialFrame hw r θ (x + planePhaseShift K P.value) - hs.radialFrame hw r θ x +
    g.increment (K * x 0 + q.phase r θ + P.value) P (euclideanPlaneCoordinates x)

@[simp] theorem spiralFit_zero (r θ : ℝ) : q.spiralFit hs g r θ 0 = 0 := by
  funext x
  simp [spiralFit, planePhaseShift]

theorem spiralFit_sub_planarFit {r : ℝ} (hr : 1 ≤ r) (θ R : ℝ) (x : ℝ^2) (hx : ‖x‖ ≤ R)
    (P Q : PlanarQuadratic) (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) :
    let F := g.planarFit (K * x 0 + q.phase r θ) (euclideanPlaneCoordinates x)
    ‖q.spiralFit hs g r θ P x - q.spiralFit hs g r θ Q x - (F P - F Q)‖ ≤
      (Real.exp (R + 1 / |K|) * (q.bound / r) / |K|) * ‖P - Q‖ := by
  have hh := q.shifted_comparison hs hw hr θ R x hx P.value Q.value
    (P.norm_value_le.trans hP) (Q.norm_value_le.trans hQ)
  have hc := q.bound_nonneg
  have hv : ‖P.value - Q.value‖ ≤ ‖P - Q‖ := (P - Q).norm_value_le
  apply le_trans _ (hh.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
  dsimp only [spiralFit, BlochPhaseSplit.GradientCorrectors.planarFit]
  exact le_of_eq (congrArg norm (by abel))

theorem eventually_spiralFit_linearization (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ᶠ r in atTop, ∀ θ : ℝ, ∀ P Q : PlanarQuadratic, ‖P‖ ≤ δ → ‖Q‖ ≤ δ →
      ∀ x : ℝ^2, ‖x‖ ≤ R →
        ‖q.spiralFit hs g r θ P x - q.spiralFit hs g r θ Q x -
          s.quadraticPhase (q.phase r θ) (P - Q) x‖ ≤ ε * ‖P - Q‖ := by
  obtain ⟨C, hC, h⟩ := g.exists_planarFit_quadratic_difference R
  have hC₀ := zero_lt_one.trans_le hC
  let δ := min (ε / 2 / C) 1
  have hδ : δ ≤ 1 := min_le_right _ _
  have hsmall : C * δ ≤ ε / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC₀).mp (min_le_left _ _)
  have ht : Tendsto (fun r : ℝ ↦
      Real.exp (R + 1 / |K|) * (q.bound / r) / |K|) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul
      q.bound).const_mul (Real.exp (R + 1 / |K|))).div_const |K|
  refine ⟨δ, by unfold δ; positivity, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds (half_pos hε))] with r hr he
  intro θ P Q hP hQ x hx
  have h₁ := q.spiralFit_sub_planarFit hs g hr θ R x hx P Q (hP.trans hδ) (hQ.trans hδ)
  have h₂ := (h (K * x 0 + q.phase r θ) _ ((norm_plane_coordinates_le x).trans hx) δ hδ P Q hP hQ).trans
    (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
    (h₁.trans (mul_le_mul_of_nonneg_right he.le (norm_nonneg _))) h₂).trans_eq (by ring))

/-! Uniform recovery of a nonlinear phase polynomial on each sufficiently
distant window. The coefficients depend only on the data in a fixed ball. -/
structure FitChart where
  reconstruction : LocalReconstruction s.quadraticPhase
  radius : ℝ
  radius_ge : 1 ≤ radius
  size : ℝ
  size_pos : 0 < size
  size_le : size ≤ 1
  close : ∀ r ≥ radius, ∀ θ,
    reconstruction.IsClose (q.phase r θ) (q.spiralFit hs g r θ) size

theorem exists_fitChart (hne : (fun θ ↦ realToComplex (deriv w θ)) ≠ 0) :
    Nonempty (q.FitChart hs g) := by
  obtain ⟨T⟩ := s.exists_quadraticPhase_reconstruction hne
  obtain ⟨δ, hδ, hδ', hr⟩ := q.eventually_spiralFit_linearization hs g T.radius T.tolerance_pos
  obtain ⟨R, hR⟩ := eventually_atTop.1 hr
  exact ⟨⟨T, max 1 R, le_max_left _ _, δ, hδ, hδ', fun r hr θ ↦
    hR r ((le_max_right _ _).trans hr) θ⟩⟩

namespace FitChart
variable {q hs g} (T : q.FitChart hs g)

def threshold : ℝ := T.size / 2 / (T.reconstruction.bound + 1)

theorem threshold_pos : 0 < T.threshold := by
  have := T.size_pos
  have := T.reconstruction.bound_nonneg
  unfold threshold
  positivity

def Fits (r θ : ℝ) (u : ℝ^2 → H) (P : PlanarQuadratic) : Prop :=
  ‖P‖ ≤ T.size ∧ T.reconstruction.read (q.phase r θ) (u - q.spiralFit hs g r θ P) = 0

theorem exists_fit {r : ℝ} (hr : T.radius ≤ r) (θ : ℝ) {u : ℝ^2 → H}
    (hu : ∀ x, ‖x‖ ≤ T.reconstruction.radius → ‖u x‖ ≤ T.threshold) : ∃ P, T.Fits r θ u P := by
  apply (T.close r hr θ).exists_fit T.size_pos.le
  rw [spiralFit_zero, sub_zero]
  have hc := T.reconstruction.bound_nonneg
  exact (T.reconstruction.read_le _ u _ hu).trans ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) T.threshold_pos.le).trans_eq
      (mul_div_cancel₀ _ (by positivity)))

theorem Fits.compare {T : q.FitChart hs g} {r θ : ℝ} {u : ℝ^2 → H} {P Q : PlanarQuadratic}
    (h : T.Fits r θ u P) (hr : T.radius ≤ r) (hQ : ‖Q‖ ≤ T.size) {B : ℝ}
    (hu : ∀ x, ‖x‖ ≤ T.reconstruction.radius → ‖u x - q.spiralFit hs g r θ Q x‖ ≤ B) :
    ‖P - Q‖ ≤ 2 * T.reconstruction.bound * B := (T.close r hr θ).fit_le h.1 hQ h.2 hu

theorem Fits.norm_le {T : q.FitChart hs g} {r θ : ℝ} {u : ℝ^2 → H} {P : PlanarQuadratic}
    (h : T.Fits r θ u P) (hr : T.radius ≤ r) {B : ℝ}
    (hu : ∀ x, ‖x‖ ≤ T.reconstruction.radius → ‖u x‖ ≤ B) :
    ‖P‖ ≤ 2 * T.reconstruction.bound * B := by
  simpa only [sub_zero] using h.compare hr (Q := 0) (by rw [norm_zero]; exact T.size_pos.le)
    (B := B) (by simpa only [spiralFit_zero, Pi.zero_apply, sub_zero] using hu)

open Classical in
def fit (r θ : ℝ) (u : ℝ^2 → H) : PlanarQuadratic :=
  if h : ∃ P, T.Fits r θ u P then h.choose else 0

theorem fits_fit {r : ℝ} (hr : T.radius ≤ r) (θ : ℝ) {u : ℝ^2 → H}
    (hu : ∀ x, ‖x‖ ≤ T.reconstruction.radius → ‖u x‖ ≤ T.threshold) :
    T.Fits r θ u (T.fit r θ u) := by
  have he := T.exists_fit hr θ hu
  rw [fit, dite_eq_left he]
  exact he.choose_spec
end FitChart

/-! Advancing the local spiral approximation by an integral number of
returns. Estimates are uniform in the window center and the fitted phase. -/
def advancedFit (r θ : ℝ) (P : PlanarQuadratic) (t : ℝ) (x : ℝ^2) : H :=
  hs.radialFrame hw r θ (x + planePhaseShift K P.value) - hs.radialFrame hw r θ x +
    g.expansion (q.phase r θ + P.value) P t x

theorem advancedFit_zero (r θ : ℝ) (P : PlanarQuadratic) (x : ℝ^2) :
    q.advancedFit hs g r θ P 0 x = q.spiralFit hs g r θ P x := by
  rw [advancedFit, g.expansion_zero, spiralFit, add_assoc]

variable {L Q H₀ : ℝ≥0} (hf : LipschitzWith L f) (hD : LipschitzWith Q (fderiv ℝ f))
  (hH : LipschitzWith H₀ (fderiv ℝ (fderiv ℝ f)))

include hD hH in
theorem exists_advancedFit_bound {j : ℕ} (hj : 0 < j) (R : ℝ) :
    ∃ C ≥ 0, ∀ r ≥ 1, ∀ θ (P : PlanarQuadratic) M a, P.Scaled M a → ‖P.value‖ ≤ 1 →
    r⁻¹ ≤ a ^ 2 → ∀ d ≥ 0, ∀ (v : BUC (ℝ^2) H) (b : ℝ^2),
    (∀ x, ‖v (x + b) - hs.radialFrame hw r θ x - q.spiralFit hs g r θ P x‖ ≤
      d * Real.exp (6 * ‖x‖)) →
    ∀ x, ‖x‖ ≤ R →
      let t := (j : ℝ) * rotationPeriod ω₀
      ‖hp.nonlinearEvolution hf t v (x + b) - hs.radialFrame hw r θ x -
        q.advancedFit hs g r θ P t x‖ ≤ C * (M * a ^ 3 + d) := by
  have ht := mul_pos (Nat.cast_pos.mpr hj : (0 : ℝ) < j) (rotationPeriod_pos ω₀)
  obtain ⟨C, hC, hc⟩ := g.exists_expansion_comparison hf hD hH ht R
    (mul_nonneg (Real.exp_pos (1 / |K|)).le q.bound_nonneg)
  refine ⟨C, hC, fun r hr θ P M a hP hval ha d hd v b hv x hx ↦ ?_⟩
  let u := hs.radialFrame hw r θ
  have he := hc (q.phase r θ + P.value) P M a hP d hd _ _
    (hp.translated_nonlinearEvolution_solution hf u (planePhaseShift K P.value))
    (hp.translated_nonlinearEvolution_solution hf v b)
    (fun t ht y ↦ q.radialFrame_evolution_bound hf hs hp hw hr ha θ hval ht.1.le y)
  have hi : ∀ y, ‖hp.nonlinearEvolution hf 0 v (y + b) -
      hp.nonlinearEvolution hf 0 u (y + planePhaseShift K P.value) -
      g.expansion (q.phase r θ + P.value) P 0 y‖ ≤ d * Real.exp (6 * ‖y‖) := by
    intro y
    simp only [hp.nonlinearEvolution_zero]
    apply le_trans _ (hv y)
    rw [← q.advancedFit_zero, advancedFit]
    exact le_of_eq (congrArg norm (by unfold u; abel))
  have hh := he hi x hx
  dsimp only [u] at hh
  rw [hs.nonlinearEvolution_radialFrame_period hp hw hf] at hh
  apply le_trans _ hh
  dsimp only [advancedFit]
  exact le_of_eq (congrArg norm (by abel))
end

variable {hs : IsSmoothSpiral f D ω₀ m U K w} {hp : IsSmoothParabolic f D}
variable {hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w} {s : BlochPhaseSplit hw hp}
variable (g : s.GradientCorrectors)

theorem radialFrame_displacement (b r θ : ℝ) (x : ℝ^2) :
    rotate θ (x + !₂[b, 0]) + polarPoint r θ = rotate θ x + polarPoint (r + b) θ := by
  rw [map_add, rotate_axis_eq_polarPoint, polarPoint_add_radius]
  abel

/-! Truncation of the normalized fitting residual in coordinates aligned
with a downstream observation point. -/
def fitResidual (hs : IsSmoothSpiral f D ω₀ m U K w) (g : s.GradientCorrectors)
    (u : BUC (ℝ^2) H) (r θ : ℝ) (P : PlanarQuadratic) (x : ℝ^2) : H :=
  u (rotate θ x + polarPoint r θ) - q.spiralFit hs g r θ P x

theorem continuous_fitResidual (u : BUC (ℝ^2) H) (r θ : ℝ) (P : PlanarQuadratic) :
    Continuous (q.fitResidual hs g u r θ P) := by
  let h₀ := (g.expansion_contDiff (q.phase r θ + P.value) P).continuous
  have he := h₀.comp ((continuous_const (y := (0 : ℝ))).prodMk (continuous_id (X := ℝ^2)))
  have hu := u.continuous.comp ((rotationIsometry θ).continuous.add (continuous_const (y := polarPoint r θ)))
  have hv := (hs.radialFrame hw r θ).continuous
  unfold fitResidual
  simp only [← q.advancedFit_zero]
  exact hu.sub (((hv.comp (continuous_id.add continuous_const)).sub hv).add he)

def residualBound (K : ℝ) := (1 + 2 * Real.pi / |K|) ^ (7 / 3 : ℝ)

theorem residualBound_nonneg (K : ℝ) : 0 ≤ residualBound K := by
  unfold residualBound
  positivity

theorem exists_truncated_residual (u : BUC (ℝ^2) H) (r θ : ℝ) (P : PlanarQuadratic)
    {d : ℝ} (hd : 0 < d)
    (hr : ∀ x, ‖q.fitResidual hs g u r θ P x‖ ≤ d * (1 + ‖x‖) ^ (7 / 3 : ℝ))
    (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : BUC (ℝ^2) H,
      ‖BUC.scalarAction (BUC.radialWeight zero_le_one 0) e‖ ≤
        residualBound K * 27 * Real.exp ‖!₂[b, (0 : ℝ)]‖ ∧
      (∀ y, ‖e y‖ ≤ residualBound K * (1 + ‖y + !₂[b, 0]‖) ^ (7 / 3 : ℝ)) ∧
      ∀ x, ‖q.fitResidual hs g u r θ P x - (d • e) (x - !₂[b, 0] + q.offset (r + b) θ)‖ ≤
        d * ε * Real.exp (6 * ‖x‖) := by
  obtain ⟨e, he, hh⟩ := BUC.exists_moving_truncation
    (q.continuous_fitResidual (hs := hs) g u r θ P) hd.le hr
    (q.norm_offset_le (r + b) θ) !₂[b, 0] (mul_pos hd hε)
  have hv (y : ℝ^2) : ‖(d⁻¹ • e) y‖ ≤ residualBound K * (1 + ‖y + !₂[b, 0]‖) ^ (7 / 3 : ℝ) := by
    rw [BUC.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hd.le, inv_mul_le_iff₀ hd,
      ← mul_assoc]
    exact he y
  refine ⟨d⁻¹ • e, BUC.norm_weighted_of_subcubic (residualBound_nonneg K) _ hv, hv, ?_⟩
  rwa [smul_inv_smul₀ hd.ne']

end PlanarComparison
end SpiralWave
