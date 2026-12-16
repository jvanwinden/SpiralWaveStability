/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.FunctionSpaces.ComplexWeightedSpace

@[expose] public noncomputable section

namespace SpiralWave
open Set

section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem norm_iterate_le (A : X →L[ℂ] X) (k : ℕ) (u : X) :
    ‖(A ^ k) u‖ ≤ ‖A‖ ^ k * ‖u‖ := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_mul]; exact le_rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ' ‖A‖, mul_assoc]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- The extra weight pays for the local part of the estimate.
Its coefficient decreases at each iteration. -/
theorem weighted_iterate_le (A : X →L[ℂ] X) (W : X →L[ℂ] Y)
    {C H : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hA : ∀ u, ‖A u‖ ≤ 1 / 2 * ‖u‖ + C * ‖W (A u)‖)
    (hW : ∀ u, ‖W (A u)‖ ≤ H * ‖W u‖) :
    ∃ L ≥ 1, ∀ n : ℕ, ∀ u, ‖(A ^ n) u‖ ≤ (1 / 2 : ℝ) ^ n * (‖u‖ + L ^ n * ‖W u‖) := by
  let L := 1 + 2 * (C + 1) * H
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  refine ⟨L, hL, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro u
    rw [pow_zero, pow_zero, pow_zero, one_mul, one_mul]
    exact le_add_of_nonneg_right (norm_nonneg _)
  | succ n ih =>
    intro u
    have hl := one_le_pow₀ hL (n := n)
    rw [pow_succ, mul_apply_eq_comp, pow_succ (1 / 2 : ℝ), pow_succ L, mul_assoc]
    apply (ih (A u)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (add_le_add_left (hA u) _).trans
    rw [add_assoc, ← add_mul, mul_add]
    apply add_le_add le_rfl
    have h₁ : C + L ^ n ≤ (C + 1) * L ^ n := by nlinarith
    apply (mul_le_mul h₁ (hW u) (norm_nonneg _) (by positivity)).trans
    have h₂ : 2 * (C + 1) * H ≤ L := le_add_of_nonneg_left zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ L ^ n * ‖W u‖ by positivity)]
end

variable {V : Type*} [NormedAddCommGroup V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {η : ℝ} (hη : 0 ≤ η)

namespace WeightedSpace

/-- An additional unit of exponential decay. -/
def localize : WeightedSpace V H hη →L[ℂ] BUC V (ComplexState H) :=
  (BUC.complexWeight _ _ zero_le_one).comp (operatorRangeClosure (BUC.complexWeight _ _ hη)).subtypeL

theorem localize_inclusion (u : BUC V (ComplexState H)) :
    localize hη (inclusion hη u) = BUC.complexWeight _ _ (add_nonneg hη zero_le_one) u := by
  apply BUC.ext
  intro x
  change BUC.complexWeight _ _ zero_le_one (BUC.complexWeight _ _ hη u) x = _
  simp only [BUC.complexWeight, BUC.complexScalarAction_apply, BUC.radialWeight_apply, smul_smul,
    ← Real.exp_add, add_mul, neg_add, add_comm]

theorem localize_tail (u : WeightedSpace V H hη) {R : ℝ}
    (hu : ∀ x : V, ‖x‖ ≤ R → evaluation hη x u = 0) :
    ‖localize hη u‖ ≤ Real.exp (-R) * ‖u‖ := by
  apply (BUC.norm_le (by positivity)).mpr
  intro x
  change ‖BUC.complexWeight _ _ zero_le_one u.val x‖ ≤ _
  rw [BUC.complexWeight, BUC.complexScalarAction_apply, norm_smul, BUC.radialWeight_apply,
    dist_zero_right, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total ‖x‖ R with hx | hx
  · have hh := hu x hx
    rw [evaluation_apply, smul_eq_zero] at hh
    rw [hh.resolve_left (Real.exp_pos _).ne', norm_zero, mul_zero]
    positivity
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hx)) (u.val.norm_apply_le x)
    (norm_nonneg _) (Real.exp_pos _).le

theorem norm_localized_inclusion
    (u : WeightedSpace V H hη) (y : V) {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ z, ‖BUC.radialWeight (add_nonneg hη zero_le_one) y z‖ *
      ‖evaluation hη z u‖ ≤ M) (g : BUC V (ComplexState H)) :
    ‖BUC.complexScalarAction (BUC.radialWeight (add_nonneg hη zero_le_one) y) g‖ ≤
      M + Real.exp (η * ‖y‖) * ‖inclusion hη g - u‖ := by
  apply (BUC.norm_le (by positivity)).mpr
  intro z
  rw [BUC.complexScalarAction_apply, norm_smul]
  apply (mul_le_mul_of_nonneg_left
    (norm_le_norm_sub_add (g z) (evaluation hη z u)) (norm_nonneg _)).trans
  rw [mul_add, add_comm]
  apply add_le_add (bound z)
  have hd := norm_evaluation_le hη z (inclusion hη g - u)
  rw [(evaluation hη z).map_sub, evaluation_inclusion] at hd
  apply (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans
  rw [mul_left_comm, mul_comm (Real.exp (η * ‖y‖)),
    BUC.radialWeight_apply, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    nlinarith [mul_le_mul_of_nonneg_left (norm_le_norm_add_const_of_dist_le (a := z) (b := y) le_rfl) hη,
      dist_nonneg (x := z) (y := y)])) (norm_nonneg _)

/-- Unweight up to a finite radius, freezing the inverse weight beyond it. -/
def cap (R : ℝ) (u : WeightedSpace V H hη) : BUC V (ComplexState H) :=
  BUC.complexScalarAction (BUC.cappedInverseWeight η R) u.val

theorem cap_apply (R : ℝ) (u : WeightedSpace V H hη) (x : V) :
    cap hη R u x = Real.exp (η * min ‖x‖ R) • u.val x := by
  rw [cap, BUC.complexScalarAction_apply]
  rfl

theorem cap_eq (R : ℝ) (u : WeightedSpace V H hη) {x : V} (hx : ‖x‖ ≤ R) :
    cap hη R u x = evaluation hη x u := by
  rw [cap_apply, min_eq_left hx, evaluation_apply]

theorem cap_error (R : ℝ) (u : WeightedSpace V H hη) :
    ‖u - inclusion hη (cap hη R u)‖ ≤ Real.exp (-(η * R)) * ‖cap hη R u‖ := by
  change ‖u.val - BUC.complexWeight _ _ hη (cap hη R u)‖ ≤ _
  apply (BUC.norm_le (by positivity)).mpr
  intro x
  change ‖u.val x - BUC.complexWeight _ _ hη (cap hη R u) x‖ ≤ _
  unfold BUC.complexWeight
  rw [BUC.complexScalarAction_apply, BUC.radialWeight_apply, dist_zero_right]
  apply le_trans _ (mul_le_mul_of_nonneg_left ((cap hη R u).norm_apply_le x) (Real.exp_pos _).le)
  rw [cap_apply, smul_smul, ← Real.exp_add,
    show u.val x - _ = (1 - Real.exp (-(η * ‖x‖) + η * min ‖x‖ R)) • u.val x by
      rw [sub_smul, one_smul],
    norm_smul, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rcases le_total ‖x‖ R with hx | hx
  · rw [min_eq_left hx, neg_add_cancel, Real.exp_zero, sub_self, norm_zero]
    positivity
  rw [min_eq_right hx, neg_add_cancel, Real.exp_zero, Real.norm_eq_abs, abs_le]
  have he := Real.exp_le_one_iff.mpr (show -(η * ‖x‖) + η * R ≤ 0 by
    linarith [mul_le_mul_of_nonneg_left hx hη])
  constructor <;> linarith [Real.exp_pos (-(η * ‖x‖) + η * R)]

end WeightedSpace
end SpiralWave
