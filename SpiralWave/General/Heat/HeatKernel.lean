/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Spectral.ExponentialDecay

/-! The kernel is written in the variable y = (z - x) / (2 √t). In two spatial
dimensions the radial normalization uses just the primitive of the exponential. -/

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function MeasureTheory Module NormedSpace Set
open scoped RealInnerProductSpace Topology

theorem integrable_norm_pow_mul_gaussian {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun x : ℝ^2 ↦ ‖x‖ ^ k * Real.exp (-a * ‖x‖ ^ 2)) := by
  rw [integrable_fun_norm_addHaar volume (f := fun y : ℝ ↦ y ^ k * Real.exp (-a * y ^ 2))]
  simpa only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, smul_eq_mul, ← mul_assoc,
    Real.rpow_natCast, pow_succ' _ k] using
    (integrableOn_rpow_mul_exp_neg_mul_sq ha (s := ((k + 1 : ℕ) : ℝ)) (neg_one_lt_zero.trans_le (Nat.cast_nonneg _)))

theorem integrable_gaussian {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ^2 ↦ Real.exp (-a * ‖x‖ ^ 2)) := by
  simpa only [pow_zero, one_mul] using integrable_norm_pow_mul_gaussian ha 0

namespace IsSmoothParabolic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} (h : IsSmoothParabolic f D)

/-- The generator of the matrix exponential in the radial variable is -D⁻¹. -/
def heatExponent : H →L[ℝ] H := by
  let e := LinearEquiv.ofInjectiveEndo D (by
    intro x y he
    exact realToComplex_injective (h.complex_diffusion_injective
      (congrArg realToComplex he)))
  exact -e.symm.toLinearMap.toContinuousLinearMap

theorem heatExponent_mul : h.heatExponent * D.toContinuousLinearMap = -1 := by
  ext x
  simp [heatExponent, ContinuousLinearMap.mul_def]
  exact (LinearEquiv.ofInjectiveEndo D _).symm_apply_apply x

theorem mul_heatExponent : D.toContinuousLinearMap * h.heatExponent = -1 := by
  ext x
  simp [heatExponent, ContinuousLinearMap.mul_def]
  exact (LinearEquiv.ofInjectiveEndo D _).apply_symm_apply x

private theorem heatExponent_stable (z : ℂ) (hz : z ∈ spectrum ℂ (complexify h.heatExponent)) :
    z.re < 0 := by
  rw [ContinuousLinearMap.spectrum_eq, ← End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have he : complexify D.toContinuousLinearMap * complexify h.heatExponent = -1 := by
    apply complex_clm_ext
    intro x
    have hh : D.toContinuousLinearMap (h.heatExponent x) = -x := DFunLike.congr_fun h.mul_heatExponent x
    simpa only [map_neg] using! congrArg realToComplex hh
  have hD : z • D.baseChange ℂ v = -v := by
    have hh : complexify D.toContinuousLinearMap (complexify h.heatExponent v) = -v :=
      DFunLike.congr_fun he v
    rw [show complexify h.heatExponent v = z • v from hv.apply_eq_smul, map_smul] at hh
    exact hh
  have hn : z ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul] at hD
    exact hv.2 (neg_eq_zero.mp hD.symm)
  have heig : End.HasEigenvector (D.baseChange ℂ) (-z⁻¹) v := by
    refine ⟨End.mem_eigenspace_iff.mpr ?_, hv.2⟩
    rw [neg_smul, ← smul_neg, ← hD, inv_smul_smul₀ hn]
  have hp := h.elliptic _ (End.hasEigenvalue_of_hasEigenvector heig).mem_spectrum
  rw [Complex.neg_re, Complex.inv_re, gt_iff_lt, Left.neg_pos_iff] at hp
  simpa using (div_lt_iff₀ (Complex.normSq_pos.mpr hn)).mp hp

theorem heatExponent_decay :
    ∃ a > 0, ∃ M > 0, ∀ t ≥ 0, ‖exp (t • h.heatExponent)‖ ≤ M * Real.exp (-a * t) :=
  exists_real_exp_decay _ h.heatExponent_stable

def heatRate : ℝ := h.heatExponent_decay.choose

theorem heatRate_pos : 0 < h.heatRate := h.heatExponent_decay.choose_spec.1

def heatKernel (y : ℝ^2) : H →L[ℝ] H :=
  (-1 / Real.pi) • (exp (‖y‖ ^ 2 • h.heatExponent) * h.heatExponent)

theorem heatKernel_continuous : Continuous h.heatKernel := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)
  unfold heatKernel
  fun_prop

theorem heatKernel_bound :
    ∃ M > 0, ∀ y, ‖h.heatKernel y‖ ≤ M * Real.exp (-h.heatRate * ‖y‖ ^ 2) := by
  obtain ⟨C, hC, hc⟩ := h.heatExponent_decay.choose_spec.2
  refine ⟨‖-1 / Real.pi‖ * C * ‖h.heatExponent‖ + 1, by positivity, fun y ↦ ?_⟩
  rw [heatKernel, norm_smul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hc _ (sq_nonneg ‖y‖)) (norm_nonneg _))
    (norm_nonneg _)).trans_eq (by unfold heatRate; ring)

theorem integrable_heatKernel : Integrable h.heatKernel := by
  obtain ⟨M, _, hm⟩ := h.heatKernel_bound
  exact ((integrable_gaussian h.heatRate_pos).const_mul M).mono'
    h.heatKernel_continuous.aestronglyMeasurable (Eventually.of_forall hm)

theorem heatKernel_mass : ∫ y, h.heatKernel y = 1 := by
  let A := h.heatExponent
  let k (r : ℝ) := (-1 / Real.pi) • (exp (r ^ 2 • A) * A)
  let F (r : ℝ) := (-1 / (2 * Real.pi)) • exp (r ^ 2 • A)
  have hd (r : ℝ) : HasDerivAt F (r • k r) r := by
    have hh := ((hasDerivAt_exp_smul_const A (r ^ 2)).scomp r
      ((hasDerivAt_id' r).pow 2)).const_smul (-1 / (2 * Real.pi))
    apply hh.congr_deriv
    simp only [k, smul_smul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    congr 1
    ring
  have hi : IntegrableOn (fun r : ℝ ↦ r • k r) (Ioi 0) := by
    have hh := (integrable_fun_norm_addHaar volume (E := ℝ^2) (f := k)).mp h.integrable_heatKernel
    simpa only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one] using hh
  have ht : Tendsto F atTop (𝓝 0) := by
    obtain ⟨a, ha, M, _, hb⟩ := h.heatExponent_decay
    have he : Tendsto (fun r : ℝ ↦ exp (r ^ 2 • A)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun r ↦ hb _ (sq_nonneg r)) (by
        simpa using (Real.tendsto_exp_atBot.comp
          ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop_of_neg
            (neg_neg_of_pos ha))).const_mul M)
    simpa [F] using he.const_smul (-1 / (2 * Real.pi))
  have hm := integral_Ioi_of_hasDerivAt_of_tendsto
    (hd 0).continuousAt.continuousWithinAt (fun r _ ↦ hd r) hi ht
  change (∫ y : ℝ^2, k ‖y‖) = _
  rw [integral_fun_norm_addHaar volume k]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, hm, Measure.real,
    EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal Real.pi_pos.le, F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_smul, exp_zero, zero_sub, ← neg_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num
  rw [show (2 : ℝ) * (Real.pi * (-1 / (2 * Real.pi))) = -1 by field_simp, neg_one_smul, neg_neg]

theorem hasFDerivAt_heatKernel (y : ℝ^2) :
    HasFDerivAt h.heatKernel
      (((2 : ℝ) • innerSL ℝ y).smulRight (h.heatKernel y * h.heatExponent)) y := by
  let A := h.heatExponent
  have he := (hasDerivAt_exp_smul_const A (‖y‖ ^ 2)).mul_const A
  have hd := (he.hasFDerivAt.comp y (hasFDerivAt_id y).norm_sq).const_smul (-1 / Real.pi)
  apply hd.congr_fderiv
  ext v x
  simp [heatKernel, A, ContinuousLinearMap.mul_def]
  module

theorem heatKernel_mul_diffusion (y : ℝ^2) :
    (h.heatKernel y * h.heatExponent) * D.toContinuousLinearMap = -h.heatKernel y := by
  rw [mul_assoc, heatExponent_mul, mul_neg, mul_one]

end IsSmoothParabolic
end SpiralWave
