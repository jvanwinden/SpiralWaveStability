/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.FunctionSpaces.WeightedLocalization
public import SpiralWave.Linear.FarField.WeightedExteriorContraction

@[expose] public noncomputable section

namespace SpiralWave

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {η : ℝ} (hη : 0 ≤ η)

namespace IsSmoothSpiral

variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}
variable (h : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)
variable (hw : IsStableOutgoingWaveTrain f D K ((m : ℝ) * ω₀) w)

/-- The weighted return contracts outside a fixed disk. -/
def ContractsOutside {η : ℝ} (hη : 0 ≤ η) (j : ℕ) (ε : ℝ) : Prop :=
  ∃ R : ℝ, ∀ u : BUC (ℝ^2) H, ∀ x : ℝ^2, R ≤ ‖x‖ →
    let a := BUC.radialWeight hη (0 : ℝ^2)
    ‖a x • (h.realPeriodMap hp hw.smooth ^ j) u x‖ ≤ ε * ‖BUC.scalarAction a u‖

theorem weightedPeriodMap_pow_inclusion (j : ℕ) (u : BUC (ℝ^2) (ComplexState H)) :
    (h.weightedPeriodMap hp hw.smooth hη ^ j) (WeightedSpace.inclusion hη u) =
    WeightedSpace.inclusion hη ((h.periodMap hp hw.smooth ^ j) u) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
      h.weightedPeriodMap_inclusion]

open WeightedSpace

theorem localize_return (j : ℕ) :
    ∃ C ≥ 0, ∀ u, ‖localize hη ((h.weightedPeriodMap hp hw.smooth hη ^ j) u)‖ ≤
      C * ‖localize hη u‖ := by
  obtain ⟨C, hc⟩ := h.exists_complexWeight_laboratoryEvolution_bound hp hw.smooth
    (add_nonneg hη zero_le_one) (rotationPeriod_pos ω₀).le
  let B := h.weightedPeriodMap hp hw.smooth hη
  have step (u : WeightedSpace (ℝ^2) H hη) :
      ‖localize hη (B u)‖ ≤ max C 0 * ‖localize hη u‖ := by
    refine (denseRange_inclusion hη).induction ?_ (isClosed_le (by fun_prop) (by fun_prop)) u
    rintro _ ⟨v, rfl⟩
    unfold B
    rw [h.weightedPeriodMap_inclusion, localize_inclusion, localize_inclusion]
    exact (hc v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨max C 0 ^ j, by positivity, fun u ↦ ?_⟩
  induction j with
  | zero => rw [pow_zero, pow_zero, one_mul]; exact le_rfl
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ' (max C 0), mul_assoc]
    exact (step _).trans (mul_le_mul_of_nonneg_left ih (le_max_right _ _))

private theorem norm_return_exterior {j : ℕ}
    (he : h.ContractsOutside hp hw hη j (1 / 2 / 2)) :
    ∃ R : ℝ, ∀ u : BUC (ℝ^2) (ComplexState H), ∀ x : ℝ^2, R ≤ ‖x‖ →
      ‖BUC.complexWeight _ _ hη ((h.periodMap hp hw.smooth ^ j) u) x‖ ≤
        1 / 2 * ‖BUC.complexWeight _ _ hη u‖ := by
  obtain ⟨R, hr⟩ := he
  let a := BUC.radialWeight hη (0 : ℝ^2)
  let W : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H := BUC.scalarAction a
  let A := h.realPeriodMap hp hw.smooth ^ j
  refine ⟨R, fun u x hx ↦ ?_⟩
  have hre : ‖W (BUC.postcomp vectorRe u)‖ ≤ ‖BUC.complexifyOperatorC W u‖ := by
    simpa only [BUC.complexifyOperatorC_apply, BUC.vectorRe_complexOfParts] using
      BUC.norm_postcomp_vectorRe_le (BUC.complexifyOperatorC W u)
  have him : ‖W (BUC.postcomp vectorIm u)‖ ≤ ‖BUC.complexifyOperatorC W u‖ := by
    simpa only [BUC.complexifyOperatorC_apply, BUC.vectorIm_complexOfParts] using
      BUC.norm_postcomp_vectorIm_le (BUC.complexifyOperatorC W u)
  rw [← h.complexify_realPeriodMap, ← BUC.complexifyOperatorC_pow]
  change ‖(BUC.complexifyOperatorC W) (BUC.complexifyOperatorC A u) x‖ ≤ _
  rw [← ContinuousLinearMap.comp_apply, ← BUC.complexifyOperatorC_comp,
    BUC.complexifyOperatorC_apply, BUC.complexOfParts_apply]
  apply (norm_add_le _ _).trans
  rw [norm_realToComplex, norm_smul, Complex.norm_I, one_mul, norm_realToComplex]
  apply (add_le_add ((hr _ x hx).trans (mul_le_mul_of_nonneg_left hre (by norm_num)))
    ((hr _ x hx).trans (mul_le_mul_of_nonneg_left him (by norm_num)))).trans_eq
  rw [← add_mul, add_halves]
  rfl

/-- Errors supported beyond a linearly growing radius are contracted for the
whole time interval, even though no stability has yet been proved in the core. -/
theorem exists_tail_decay {j : ℕ} (he : h.ContractsOutside hp hw hη j (1 / 2 / 2)) :
    ∃ L ≥ 1, ∀ n : ℕ, ∀ R : ℝ, L * n ≤ R → ∀ u : WeightedSpace (ℝ^2) H hη,
      (∀ x : ℝ^2, ‖x‖ ≤ R → evaluation hη x u = 0) →
      ‖(h.weightedPeriodMap hp hw.smooth hη ^ (j * n)) u‖ ≤ (1 / 2 : ℝ) ^ n * (2 * ‖u‖) := by
  obtain ⟨S, hs⟩ := h.norm_return_exterior hη hp hw he
  let A := h.weightedPeriodMap hp hw.smooth hη ^ j
  have ha (u : WeightedSpace (ℝ^2) H hη) :
      ‖A u‖ ≤ 1 / 2 * ‖u‖ + Real.exp S * ‖localize hη (A u)‖ := by
    refine (denseRange_inclusion hη).induction ?_ (isClosed_le (by fun_prop) (by fun_prop)) u
    rintro _ ⟨v, rfl⟩
    unfold A
    rw [h.weightedPeriodMap_pow_inclusion hη hp hw]
    let g := BUC.complexWeight _ _ hη ((h.periodMap hp hw.smooth ^ j) v)
    change ‖g‖ ≤ 1 / 2 * ‖BUC.complexWeight _ _ hη v‖ +
      Real.exp S * ‖BUC.complexWeight _ _ zero_le_one g‖
    apply (BUC.norm_le (by positivity)).mpr
    intro x
    rcases le_total S ‖x‖ with hx | hx
    · exact (hs v x hx).trans (le_add_of_nonneg_right (by positivity))
    apply le_add_of_nonneg_of_le (by positivity)
    have hh := BUC.norm_apply_le_weighted zero_le_one 0 g x
    rw [dist_zero_right, one_mul] at hh
    rw [BUC.complexWeight, BUC.complexScalarAction_eq]
    exact hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (norm_nonneg _))
  obtain ⟨C, hC, hc⟩ := h.localize_return hη hp hw j
  obtain ⟨L, hL, hl⟩ := weighted_iterate_le A (localize hη) (Real.exp_pos _).le hC ha hc
  refine ⟨L, hL, fun n R hr u hu ↦ ?_⟩
  rw [pow_mul]
  apply (hl n u).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [two_mul]
  apply add_le_add le_rfl
  have hL' := zero_le_one.trans hL
  apply (mul_le_mul (pow_le_pow_left₀ hL' ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp L)) n)
    (localize_tail hη u hu) (norm_nonneg _) (by positivity)).trans
  rw [← Real.exp_natCast_mul, ← mul_assoc, ← Real.exp_add]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))

end IsSmoothSpiral

end SpiralWave
