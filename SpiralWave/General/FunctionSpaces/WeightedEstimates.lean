/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.FunctionSpaces.BUC

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

section
namespace BUC
/-! Scalar cutoffs acting as bounded linear operators on vector-valued BUC. -/

variable {X E : Type*} [UniformSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

def scalarAction (a : BUC X ℝ) : BUC X E →L[ℝ] BUC X E :=
  actionL (postcomp ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ E)) a)

@[simp] theorem scalarAction_apply (a : BUC X ℝ) (u : BUC X E) (x : X) :
    scalarAction a u x = a x • u x := rfl

theorem norm_scalarAction_apply_le (a : BUC X ℝ) (u : BUC X E) :
    ‖scalarAction a u‖ ≤ ‖a‖ * ‖u‖ := by
  apply (norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro x
  rw [scalarAction_apply, norm_smul]
  exact mul_le_mul (a.norm_apply_le x) (u.norm_apply_le x) (norm_nonneg _) (norm_nonneg _)

theorem scalarAction_action (a : BUC X ℝ) (A : BUC X (E →L[ℝ] E)) (u : BUC X E) :
    scalarAction a (actionL A u) = actionL A (scalarAction a u) := by
  ext x
  exact ((A x).map_smul (a x) (u x)).symm

theorem scalarAction_postcomp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : BUC X ℝ) (L : E →L[ℝ] F) (u : BUC X E) :
    scalarAction a (postcomp L u) = postcomp L (scalarAction a u) := by
  ext x
  exact (L.map_smul (a x) (u x)).symm

/-! Radial exponential weights centered at an arbitrary observation point. -/

section
variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E] [NormedSpace ℝ E] {η : ℝ}
variable (hη : 0 ≤ η) (c : V)

theorem lipschitz_exp_neg_dist : LipschitzWith ⟨η, hη⟩ (fun x ↦ Real.exp (-(η * dist x c))) := by
  let a (x : V) := Real.exp (-(η * dist x c))
  have hb (x y : V) : a x - a y ≤ η * dist x y := by
    have h1 : a x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 : a x * (-(η * dist x y) + 1) ≤ a y := by
      apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left (dist_triangle y x c) hη
      rw [dist_comm y x] at hh
      linarith
    linarith [mul_le_of_le_one_left (mul_nonneg hη (dist_nonneg (x := x) (y := y))) h1]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (a x) (a y) ≤ η * dist x y
  rw [Real.dist_eq, abs_le]
  have hh := hb y x
  rw [dist_comm y x] at hh
  exact ⟨by linarith, hb x y⟩

include hη in
theorem norm_exp_neg_dist_le (x : V) : ‖Real.exp (-(η * dist x c))‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

def radialWeight : BUC V ℝ :=
  ofBounded (fun x ↦ Real.exp (-(η * dist x c))) (lipschitz_exp_neg_dist hη c).uniformContinuous
    ⟨1, norm_exp_neg_dist_le hη c⟩

@[simp] theorem radialWeight_apply (x : V) : radialWeight hη c x = Real.exp (-(η * dist x c)) := rfl

@[simp] theorem scalarAction_radialWeight_zero (u : BUC V E) :
    scalarAction (radialWeight (le_refl 0) c) u = u := by
  ext x
  simp

theorem norm_radialWeight_le : ‖radialWeight hη c‖ ≤ 1 :=
  (norm_le zero_le_one).mpr (norm_exp_neg_dist_le hη c)

theorem radialWeight_ratio (x y : V) :
    ‖radialWeight hη c x‖ ≤ Real.exp (η * ‖y - x‖) * ‖radialWeight hη c y‖ := by
  simp only [radialWeight_apply, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [← dist_eq_norm]
  linarith [mul_le_mul_of_nonneg_left (dist_triangle y x c) hη]

theorem norm_radialWeight_smul_le (u : BUC V E) : ‖scalarAction (radialWeight hη c) u‖ ≤ ‖u‖ :=
  (norm_scalarAction_apply_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_radialWeight_le hη c))

theorem norm_apply_le_weighted (u : BUC V E) (x : V) :
    ‖u x‖ ≤ Real.exp (η * dist x c) * ‖scalarAction (radialWeight hη c) u‖ := by
  have hh := (scalarAction (radialWeight hη c) u).norm_apply_le x
  rwa [scalarAction_apply, norm_smul, radialWeight_apply, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hh

theorem norm_apply_center_le_weighted (u : BUC V E) :
    ‖u c‖ ≤ ‖scalarAction (radialWeight hη c) u‖ := by
  simpa only [dist_self, mul_zero, Real.exp_zero, one_mul] using norm_apply_le_weighted hη c u c

theorem norm_radialWeight_le_of_vanish (u : BUC V E) {R : ℝ} (hu : ∀ x, dist x c < R → u x = 0) :
    ‖scalarAction (radialWeight hη c) u‖ ≤ Real.exp (-(η * R)) * ‖u‖ := by
  apply (norm_le (by positivity)).mpr
  intro x
  rw [scalarAction_apply]
  rcases lt_or_ge (dist x c) R with hx | hx
  · rw [hu x hx, smul_zero, norm_zero]
    positivity
  · rw [norm_smul, radialWeight_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx hη)))
      (u.norm_apply_le x) (norm_nonneg _) (Real.exp_pos _).le

/-- For data supported away from the observation point, the stronger radial
weight gains an exponential factor relative to the original weight. -/
theorem norm_radialWeight_le_of_weighted_vanish (u : BUC V E) {R : ℝ}
    (hu : ∀ x, dist x c < R → u x = 0) (a : BUC V ℝ)
    (ha : ∀ y, ‖a c‖ ≤ Real.exp (η * ‖y - c‖) * ‖a y‖) {β : ℝ} (hβ : 0 ≤ β) :
    ‖a c‖ * ‖scalarAction (radialWeight (add_nonneg hη hβ) c) u‖ ≤
      Real.exp (-(β * R)) * ‖scalarAction a u‖ := by
  have hz (x : V) (hx : dist x c < R) : scalarAction a u x = 0 := by
    rw [scalarAction_apply, hu x hx, smul_zero]
  apply le_trans _ (norm_radialWeight_le_of_vanish hβ c _ hz)
  rw [← norm_smul]
  apply (norm_le (norm_nonneg _)).mpr
  intro y
  apply le_trans _ ((scalarAction (radialWeight hβ c) (scalarAction a u)).norm_apply_le y)
  simp only [smul_apply, scalarAction_apply, norm_smul, radialWeight_apply,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  apply (mul_le_mul_of_nonneg_right (ha y) (by positivity)).trans_eq
  rw [← dist_eq_norm, add_mul, neg_add, Real.exp_add, Real.exp_neg (η * dist y c)]
  have hne := (Real.exp_pos (η * dist y c)).ne'
  field_simp
end

/-! A radial cutoff with a transition of unit width. -/
variable {V : Type*} [NormedAddCommGroup V]

def radialCutoff (R : ℝ) : BUC V ℝ :=
  ofBounded (fun x ↦ min 1 (max 0 (R + 1 - ‖x‖)))
    (LipschitzWith.const_min (a := 1) (LipschitzWith.const_max (a := 0)
      ((IsometryEquiv.subLeft (R + 1)).isometry.lipschitzWith.comp
        (lipschitzWith_one_norm (E := V))))).uniformContinuous
    ⟨1, fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _⟩

theorem radialCutoff_nonneg (R : ℝ) (x : V) :
    0 ≤ radialCutoff R x := le_min zero_le_one (le_max_left _ _)

theorem radialCutoff_le_one (R : ℝ) (x : V) : radialCutoff R x ≤ 1 := min_le_left _ _

theorem radialCutoff_eq_one (R : ℝ) {x : V} (hx : ‖x‖ ≤ R) : radialCutoff R x = 1 :=
  min_eq_left (le_max_of_le_right (by linarith : 1 ≤ R + 1 - ‖x‖))

theorem radialCutoff_eq_zero (R : ℝ) {x : V} (hx : R + 1 ≤ ‖x‖) : radialCutoff R x = 0 := by
  change min 1 (max 0 (R + 1 - ‖x‖)) = 0
  rw [max_eq_left (sub_nonpos.mpr hx), min_eq_right zero_le_one]
end BUC

section
/-! Local uniform bounds for spatial derivatives of strongly smooth linear families. -/
open Topology Metric

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The parameter is linear and continuous at each evaluation point.
Smoothness is required separately for each parameter. -/
structure SmoothLinearFamily (f : E → V → F) : Prop where
  linear : ∀ x, ∃ A : E →L[ℝ] F, ∀ u, A u = f u x
  smooth : ∀ u, ContDiff ℝ ∞ (f u)

namespace SmoothLinearFamily
variable {f : E → V → F} (h : SmoothLinearFamily f)
include h
variable [CompleteSpace E] [ProperSpace V]

theorem local_bound (x : V) (R : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u : E, ∀ y ∈ closedBall x R, ‖f u y‖ ≤ C * ‖u‖ := by
  choose A hA using h.linear
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun y : closedBall x R ↦ A y) fun u ↦ by
    obtain ⟨B, hB⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
      (h.smooth u).continuous.continuousOn
    exact ⟨B, fun y ↦ by rw [hA]; exact hB y y.property⟩
  refine ⟨max C 0, le_max_right _ _, fun u y hy ↦ ?_⟩
  rw [← hA]
  exact (A y).le_of_opNorm_le ((hC ⟨y, hy⟩).trans (le_max_left _ _)) u

/-- Each directional derivative is a pointwise limit of continuous linear maps
in the parameter. Assemble the directions in the finite-dimensional spatial variable. -/
theorem derivative : SmoothLinearFamily (fun u ↦ fderiv ℝ (f u)) := by
  refine ⟨fun x ↦ ?_, fun u ↦ (h.smooth u).fderiv_right (by simp)⟩
  choose A hA using h.linear
  let Q (v : V) (t : ℝ) := t⁻¹ • (A (x + t • v) - A x)
  have ht (v : V) : Tendsto (fun t u ↦ Q v t u) (𝓝[≠] 0)
      (𝓝 (fun u ↦ fderiv ℝ (f u) x v)) := by
    refine tendsto_pi_nhds.mpr fun u ↦ ?_
    simpa only [Q, smul_apply, sub_apply, hA] using
      hasLineDerivAt_iff_tendsto_slope_zero.mp
        (((h.smooth u).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v)
  let D : V →ₗ[ℝ] E →L[ℝ] F :=
    { toFun := fun v ↦ continuousLinearMapOfTendsto (Q v) (ht v)
      map_add' := fun v w ↦ ContinuousLinearMap.ext fun u ↦ map_add (fderiv ℝ (f u) x) v w
      map_smul' := fun c v ↦ ContinuousLinearMap.ext fun u ↦ map_smul (fderiv ℝ (f u) x) c v }
  have : FiniteDimensional ℝ V := .of_locallyCompactSpace ℝ
  exact ⟨D.toContinuousLinearMap.flip, fun u ↦ ContinuousLinearMap.ext fun v ↦ rfl⟩
end SmoothLinearFamily
end

open Metric in
/-- Restrict to the support of the cutoff before applying Arzelà–Ascoli.
The derivative bound is local and follows from smoothness on each input. -/
theorem BUC.isCompactOperator_radialCutoff_comp
    {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : F →L[ℝ] BUC V E) (h : ∀ u, ContDiff ℝ ∞ (A u)) (R : ℝ) :
    IsCompactOperator ((BUC.scalarAction (BUC.radialCutoff R)).comp A) := by
  let K := closedBall (0 : V) (R + 1)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f (u : F) : K →ᵇ E := (A u).val.compContinuous ⟨Subtype.val, continuous_subtypeVal⟩
  let D := closedBall (0 : F) 1
  have hs : SmoothLinearFamily (fun u x ↦ A u x) :=
    ⟨fun x ↦ ⟨(BUC.evaluation x).comp A, fun _ ↦ rfl⟩, h⟩
  obtain ⟨L, hL, hd⟩ := hs.derivative.local_bound 0 (R + 1)
  let B := (BUC.scalarAction (BUC.radialCutoff (V := V) R)).comp A
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall B.toLinearMap zero_lt_one).mpr
  apply isCompact_closure_of_window f ‖A‖ L
  · intro u hu x
    exact ((A u).norm_apply_le x.val).trans ((A.le_opNorm u).trans
      (mul_le_of_le_one_right (norm_nonneg A) (by simpa [D] using hu)))
  · intro u hu x y
    change dist (A u x.val) (A u y.val) ≤ L * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall (0 : V) (R + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (h u).differentiable (by simp) z)
      (fun z hz ↦ (hd u z hz).trans (mul_le_of_le_one_right hL (by simpa [D] using hu)))
      y.property x.property
  intro u v
  rw [dist_eq_norm]
  refine (BUC.norm_le dist_nonneg).mpr fun x ↦ ?_
  change ‖BUC.radialCutoff R x • A u x - BUC.radialCutoff R x • A v x‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (BUC.radialCutoff_nonneg R x)]
  rcases le_total ‖x‖ (R + 1) with hx | hx
  · rw [← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (BUC.radialCutoff_le_one R x)).trans
      (BoundedContinuousFunction.dist_coe_le_dist (f := f u) (g := f v) ⟨x, by simpa [K]⟩)
  · rw [BUC.radialCutoff_eq_zero R hx, zero_mul]
    exact dist_nonneg

/-! Compact truncations of continuous polynomially growing functions,
with independent control of the translated weighted norm and the tail. -/
theorem subcubic_le_exp {x : ℝ} (hx : 0 ≤ x) : (1 + x) ^ (7 / 3 : ℝ) ≤ 27 * Real.exp x := by
  apply (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hx)
    (by norm_num : (7 / 3 : ℝ) ≤ (↑(3 : ℕ) : ℝ))).trans
  rw [Real.rpow_natCast]
  apply (pow_le_pow_left₀ (by positivity)
    (show 1 + x ≤ 3 * Real.exp (x / 3) by linarith [Real.add_one_le_exp (x / 3)]) 3).trans_eq
  rw [mul_pow, ← Real.exp_natCast_mul]
  norm_num
  ring

variable {V E : Type*} [NormedAddCommGroup V] [ProperSpace V] [NormedAddCommGroup E]
variable [NormedSpace ℝ E]

namespace BUC
theorem exists_truncation {u : V → E} (hu : Continuous u) (R : ℝ) :
    ∃ v : BUC V E, (∀ x, ‖x‖ ≤ R → v x = u x) ∧ (∀ x, ‖v x‖ ≤ ‖u x‖) ∧
      ∀ x, ‖u x - v x‖ ≤ ‖u x‖ := by
  let v (x : V) := radialCutoff R x • u x
  have hc : Continuous v := (radialCutoff R).continuous.smul hu
  have hs : HasCompactSupport v := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : V) (R + 1))
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    unfold v
    rw [radialCutoff_eq_zero R hx.le, zero_smul]
  refine ⟨ofCompact hc hs, fun x hx ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · change v x = u x
    unfold v
    rw [radialCutoff_eq_one R hx, one_smul]
  · change ‖v x‖ ≤ _
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg R _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one _ _)
  · change ‖u x - v x‖ ≤ _
    rw [show u x - v x = (1 - radialCutoff R x) • u x by
      rw [sub_smul, one_smul], norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one R x))]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (radialCutoff_nonneg _ _))

theorem exists_subcubic_truncation {u : V → E} (hu : Continuous u)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖u x‖ ≤ B * (1 + ‖x‖) ^ (7 / 3 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : BUC V E, (∀ x, ‖v x‖ ≤ B * (1 + ‖x‖) ^ (7 / 3 : ℝ)) ∧
      ∀ x, ‖u x - v x‖ ≤ ε * Real.exp (6 * ‖x‖) := by
  have ht : Tendsto (fun r : ℝ ↦ ε * Real.exp r) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop hε
  obtain ⟨R, hR⟩ := (eventually_atTop.1 (ht.eventually (eventually_ge_atTop (B * 27))))
  obtain ⟨v, he, hv, hd⟩ := exists_truncation hu R
  refine ⟨v, fun x ↦ (hv x).trans (hb x), fun x ↦ ?_⟩
  rcases le_total ‖x‖ R with hx | hx
  · rw [he x hx, sub_self, norm_zero]
    positivity
  apply (hd x).trans ((hb x).trans ((mul_le_mul_of_nonneg_left
    (subcubic_le_exp (norm_nonneg x)) hB).trans ?_))
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (hR ‖x‖ hx) (Real.exp_pos _).le).trans
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [norm_nonneg x])) hε.le

omit [ProperSpace V] in
theorem norm_weighted_of_subcubic {u : BUC V E} {B : ℝ} (hB : 0 ≤ B)
    (b : V) (hb : ∀ x, ‖u x‖ ≤ B * (1 + ‖x + b‖) ^ (7 / 3 : ℝ)) :
    ‖scalarAction (radialWeight zero_le_one 0) u‖ ≤ B * 27 * Real.exp ‖b‖ := by
  apply (norm_le (by positivity)).mpr
  intro x
  rw [scalarAction_apply, norm_smul, radialWeight_apply, dist_zero_right, one_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left ((hb x).trans
    (mul_le_mul_of_nonneg_left (subcubic_le_exp (norm_nonneg _)) hB)) (Real.exp_pos _).le).trans
  rw [← mul_assoc B, mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [norm_add_le x b]))
    (by positivity)

theorem exists_moving_truncation {u : V → E} (hu : Continuous u)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖u x‖ ≤ B * (1 + ‖x‖) ^ (7 / 3 : ℝ))
    {L : ℝ} {d : V} (hd : ‖d‖ ≤ L) (b : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : BUC V E,
      (∀ y, ‖v y‖ ≤ B * (1 + L) ^ (7 / 3 : ℝ) * (1 + ‖y + b‖) ^ (7 / 3 : ℝ)) ∧
      ∀ x, ‖u x - v (x - b + d)‖ ≤ ε * Real.exp (6 * ‖x‖) := by
  obtain ⟨v, hv, he⟩ := exists_subcubic_truncation hu hB hb hε
  refine ⟨translate (b - d) v, fun y ↦ ?_, fun x ↦ ?_⟩
  · have hL := (norm_nonneg d).trans hd
    rw [translate_apply, ← add_sub_assoc, mul_assoc B, ← Real.mul_rpow (by positivity) (by positivity)]
    apply (hv _).trans
    apply mul_le_mul_of_nonneg_left _ hB
    exact Real.rpow_le_rpow (by positivity)
      (by nlinarith [norm_sub_le (y + b) d, mul_nonneg hL (norm_nonneg (y + b))]) (by norm_num)
  · rw [translate_apply, show x - b + d + (b - d) = x by abel]
    exact he x

/-! Localizing a function to a ball while controlling its exponentially weighted norm. -/

section
variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E] [NormedSpace ℝ E] (x : V)
variable (R : ℝ) (u : BUC V E)

/-- Multiply by a cutoff equal to one on the radius R ball and zero beyond radius R + 1. -/
def ballCutoff : BUC V E →L[ℝ] BUC V E := scalarAction (translate (-x) (radialCutoff R))

theorem ballCutoff_apply (y : V) :
    ballCutoff x R u y = radialCutoff R (y - x) • u y := by
  rw [ballCutoff, scalarAction_apply, translate_apply, sub_eq_add_neg]

theorem ballCutoff_eq_self {y : V} (hy : dist y x ≤ R) : ballCutoff x R u y = u y := by
  rw [dist_eq_norm] at hy
  rw [ballCutoff_apply, radialCutoff_eq_one R hy, one_smul]

theorem ballCutoff_eq_zero {y : V} (hy : R + 1 ≤ dist y x) : ballCutoff x R u y = 0 := by
  rw [dist_eq_norm] at hy
  rw [ballCutoff_apply, radialCutoff_eq_zero R hy, zero_smul]

theorem norm_ballCutoff_apply_le (y : V) : ‖ballCutoff x R u y‖ ≤ ‖u y‖ := by
  rw [ballCutoff_apply, norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg R _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one R _)

theorem norm_scalarAction_sub_ballCutoff_le (a : BUC V ℝ) :
    ‖scalarAction a (u - ballCutoff x R u)‖ ≤ ‖scalarAction a u‖ := by
  apply (norm_le (norm_nonneg _)).mpr
  intro y
  apply le_trans _ ((scalarAction a u).norm_apply_le y)
  rw [scalarAction_apply, scalarAction_apply, sub_apply, ballCutoff_apply, norm_smul, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let c := radialCutoff R (y - x)
  have hc : ‖1 - c‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one R _))]
    exact sub_le_self _ (radialCutoff_nonneg R _)
  rw [show u y - c • u y = (1 - c) • u y by rw [sub_smul, one_smul], norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hc

variable {η : ℝ} (hη : 0 ≤ η)

theorem norm_radialWeight_ballCutoff_apply_le (y : V) :
    ‖radialWeight hη (0 : V) x • ballCutoff x R u y‖ ≤
      Real.exp (η * (‖y‖ - ‖x‖)) * ‖scalarAction (radialWeight hη (0 : V)) u‖ := by
  rw [norm_smul, radialWeight_apply, dist_zero_right, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hy := norm_apply_le_weighted hη 0 u y
  rw [dist_zero_right] at hy
  apply (mul_le_mul_of_nonneg_left ((norm_ballCutoff_apply_le x R u y).trans hy)
    (Real.exp_pos _).le).trans_eq
  rw [← mul_assoc, ← Real.exp_add, mul_sub, sub_eq_neg_add]

theorem norm_radialWeight_ballCutoff_le :
    ‖radialWeight hη (0 : V) x • ballCutoff x R u‖ ≤
      Real.exp (η * (R + 1)) * ‖scalarAction (radialWeight hη (0 : V)) u‖ := by
  apply (norm_le (by positivity)).mpr
  intro y
  rw [smul_apply]
  rcases le_total (R + 1) (dist y x) with hy | hy
  · rw [ballCutoff_eq_zero x R u hy, smul_zero, norm_zero]
    positivity
  apply (norm_radialWeight_ballCutoff_apply_le x R u hη y).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((norm_sub_norm_le y x).trans
    ((dist_eq_norm y x).symm.le.trans hy)) hη)
end

/-! Local uniform bounds and convergence for families of BUC functions whose
global supremum norms need not be bounded uniformly in the family. -/

section
open Topology

variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} {l : Filter ι} {u v : ι → BUC V E}
omit [NormedSpace ℝ E] in
def LocallyBoundedBy (l : Filter ι) (u : ι → BUC V E) (M : ℝ) : Prop :=
  ∀ R : ℝ, ∀ᶠ i in l, ∀ x : V, ‖x‖ ≤ R → ‖u i x‖ ≤ M

omit [NormedSpace ℝ E] in
def LocallyVanishes (l : Filter ι) (u : ι → BUC V E) : Prop := ∀ ε > 0, LocallyBoundedBy l u ε

def HasExponentialBound (l : Filter ι) (u : ι → BUC V E) : Prop :=
  ∃ M ≥ (0 : ℝ), ∀ᶠ i in l,
    ‖scalarAction (radialWeight (show (0 : ℝ) ≤ 1 from zero_le_one) 0) (u i)‖ ≤ M

theorem hasExponentialBound_of_pointwise {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᶠ i in l, ∀ x : V, ‖u i x‖ ≤ Real.exp ‖x‖ * M) : HasExponentialBound l u := by
  refine ⟨M, hM, ?_⟩
  filter_upwards [hu] with i hi
  apply (norm_le hM).mpr
  intro x
  rw [scalarAction_apply, norm_smul, radialWeight_apply, dist_zero_right, one_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact hi x

theorem HasExponentialBound.pointwise (hu : HasExponentialBound l u) :
    ∃ M ≥ (0 : ℝ), ∀ᶠ i in l, ∀ x : V, ‖u i x‖ ≤ Real.exp ‖x‖ * M := by
  obtain ⟨M, hM, hb⟩ := hu
  refine ⟨M, hM, ?_⟩
  filter_upwards [hb] with i hi
  intro x
  have hh := norm_apply_le_weighted zero_le_one 0 (u i) x
  rw [one_mul, dist_zero_right] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le)

theorem HasExponentialBound.sub (hu : HasExponentialBound l u) (hv : HasExponentialBound l v) :
    HasExponentialBound l (fun i ↦ u i - v i) := by
  obtain ⟨M, hM, hu⟩ := hu
  obtain ⟨N, hN, hv⟩ := hv
  refine ⟨M + N, add_nonneg hM hN, ?_⟩
  filter_upwards [hu, hv] with i hi hj
  rw [map_sub]
  exact (norm_sub_le _ _).trans (add_le_add hi hj)

theorem HasExponentialBound.translate (hu : HasExponentialBound l u) (x : V) :
    HasExponentialBound l (fun i ↦ BUC.translate x (u i)) := by
  obtain ⟨M, hM, hb⟩ := hu.pointwise
  apply hasExponentialBound_of_pointwise (show 0 ≤ Real.exp ‖x‖ * M by positivity)
  filter_upwards [hb] with i hi
  intro y
  rw [translate_apply, ← mul_assoc, ← Real.exp_add]
  exact (hi _).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (norm_add_le y x)) hM)

theorem LocallyVanishes.sub (hu : LocallyVanishes l u) (hv : LocallyVanishes l v) :
    LocallyVanishes l (fun i ↦ u i - v i) := by
  intro ε hε R
  filter_upwards [hu _ (half_pos hε) R, hv _ (half_pos hε) R] with i hi hj
  intro x hx
  rw [sub_apply]
  exact (norm_sub_le _ _).trans ((add_le_add (hi _ hx) (hj _ hx)).trans_eq (add_halves ε))

theorem LocallyVanishes.translate (hu : LocallyVanishes l u) (x : V) :
    LocallyVanishes l (fun i ↦ BUC.translate x (u i)) := by
  intro ε hε R
  filter_upwards [hu ε hε (R + ‖x‖)] with i hi
  intro y hy
  exact hi (y + x) ((norm_add_le _ _).trans (add_le_add hy le_rfl))

theorem locallyVanishes_of_weighted_tendsto {η : ℝ} (hη : 0 ≤ η)
    (hu : Tendsto (fun i ↦ ‖scalarAction (radialWeight hη 0) (u i)‖) l (𝓝 0)) :
    LocallyVanishes l u := by
  intro ε hε R
  have ht := hu.const_mul (Real.exp (η * R))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
  intro x hx
  apply (norm_apply_le_weighted hη 0 (u i) x).trans
  rw [dist_zero_right]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hη))
    (norm_nonneg _)).trans hi.le

theorem norm_double_weight_sub_ballCutoff (u : BUC V E) (R : ℝ) :
    ‖scalarAction (radialWeight (by norm_num : (0 : ℝ) ≤ 2) 0) (u - ballCutoff 0 R u)‖ ≤
      Real.exp (-R) * ‖scalarAction (radialWeight zero_le_one 0) u‖ := by
  have hz (y : V) (hy : dist y 0 < R) : (u - ballCutoff 0 R u) y = 0 := by
    rw [sub_apply, ballCutoff_eq_self 0 R u hy.le, sub_self]
  have hh := norm_radialWeight_le_of_weighted_vanish zero_le_one 0 _ hz _
    (radialWeight_ratio zero_le_one 0 0) zero_le_one
  norm_num only [radialWeight_apply, dist_self, mul_zero, neg_zero, Real.exp_zero, norm_one,
    one_mul, one_add_one_eq_two] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (norm_scalarAction_sub_ballCutoff_le 0 R u _)
    (Real.exp_pos _).le)
end

section
variable {X E : Type*} [UniformSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! Pointwise nonlinear estimates with a weight on the difference of two states. -/
variable (a : BUC X ℝ) (f : E → E) {L : ℝ≥0}

theorem norm_scalarAction_compLipschitz_sub_le (hf : LipschitzWith L f) (u v : BUC X E) :
    ‖scalarAction a (compLipschitz f hf u - compLipschitz f hf v)‖ ≤
      L * ‖scalarAction a (u - v)‖ := by
  apply (norm_le (by positivity)).mpr
  intro x
  apply le_trans _ (mul_le_mul_of_nonneg_left ((scalarAction a (u - v)).norm_apply_le x) L.coe_nonneg)
  simp only [scalarAction_apply, sub_apply, compLipschitz_apply, norm_smul]
  rw [mul_left_comm (L : ℝ)]
  exact mul_le_mul_of_nonneg_left (hf.norm_sub_le _ _) (norm_nonneg _)

theorem norm_scalarAction_actionL_le (A : BUC X (E →L[ℝ] E)) {M : ℝ} (hA : ‖actionL A‖ ≤ M)
    (u : BUC X E) : ‖scalarAction a (actionL A u)‖ ≤ M * ‖scalarAction a u‖ := by
  rw [scalarAction_action]
  exact ((actionL A).le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
end

/-! Quadratic pointwise errors in a product of two radial weights. -/
variable {X E : Type*} [NormedAddCommGroup X] [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E)
variable {L Q : ℝ≥0}

theorem norm_radialWeight_composition_sub_linear_le
    (D : E → E →L[ℝ] E) (hf : ∀ x, HasFDerivAt f (D x) x)
    (hL : LipschitzWith L f) (hD : LipschitzWith Q D)
    {η ζ : ℝ} (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (c : X) (u v g : BUC X E) :
    ‖scalarAction (radialWeight (add_nonneg hη hζ) c)
      (compLipschitz f hL u - compLipschitz f hL v -
        actionL (compLipschitz D hD g) (u - v))‖ ≤
      Q * (‖scalarAction (radialWeight hη c) (v - g)‖ +
        ‖scalarAction (radialWeight hη c) (u - v)‖) *
          ‖scalarAction (radialWeight hζ c) (u - v)‖ := by
  apply (norm_le (by positivity)).mpr
  intro x
  have hh := norm_sub_sub_linear_le_of_lipschitz_derivative f D hf hD
    (g x) (v x) (u x - v x)
  rw [add_sub_cancel] at hh
  have hw {a : ℝ} (ha : 0 ≤ a) (b d : BUC X E) :
      ‖radialWeight ha c x‖ * ‖b x - d x‖ ≤ ‖scalarAction (radialWeight ha c) (b - d)‖ := by
    rw [← norm_smul]
    exact (scalarAction (radialWeight ha c) (b - d)).norm_apply_le x
  have he : radialWeight (add_nonneg hη hζ) c x = radialWeight hη c x * radialWeight hζ c x := by
    rw [radialWeight_apply, radialWeight_apply, radialWeight_apply, ← Real.exp_add, add_mul, neg_add]
  rw [scalarAction_apply, he, norm_smul, norm_mul]
  apply (mul_le_mul_of_nonneg_left hh (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
  rw [show ∀ a b p q : ℝ, a * b * (Q * (p + q) * q) =
      Q * (a * p + a * q) * (b * q) from fun _ _ _ _ ↦ by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (hw hη v g) (hw hη u v))
    Q.coe_nonneg) (hw hζ u v) (by positivity) (by positivity)
end BUC
open Topology

variable {V E J I : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E]
variable [NormedSpace ℝ E] [NormedAddCommGroup J] [NormedSpace ℝ J]

/-! Reconstruction of local model coefficients by bounded observations
on a fixed ball. The functions under observation may grow at infinity. -/
structure LocalReconstruction (p : I → J → V → E) where
  read : I → (V → E) →ₗ[ℝ] J
  radius : ℝ
  radius_nonneg : 0 ≤ radius
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  read_le : ∀ i u M, (∀ x, ‖x‖ ≤ radius → ‖u x‖ ≤ M) → ‖read i u‖ ≤ bound * M
  read_model : ∀ i a, read i (p i a) = a
  model_sub : ∀ i a b x, p i (a - b) x = p i a x - p i b x
  model_le : ∀ R ≥ 0, ∃ C ≥ 0, ∀ i a x, ‖x‖ ≤ R → ‖p i a x‖ ≤ C * ‖a‖

namespace LocalReconstruction
variable {p : I → J → V → E} (T : LocalReconstruction p)

theorem read_sub_le (i : I) (u : V → E) (a : J) {M : ℝ}
    (hu : ∀ x, ‖x‖ ≤ T.radius → ‖u x - p i a x‖ ≤ M) : ‖T.read i u - a‖ ≤ T.bound * M := by
  simpa only [map_sub, T.read_model] using T.read_le i (u - p i a) M hu

/-- A residual annihilated by the observations is small wherever it is
well approximated by a model, provided the comparison includes the readout ball. -/
theorem small_of_approximation {R ε : ℝ} (hR : T.radius ≤ R) (hε : 0 < ε) :
    ∃ δ > 0, ∀ i (u : V → E) a, T.read i u = 0 →
      (∀ x, ‖x‖ ≤ R → ‖u x - p i a x‖ ≤ δ) → ∀ x, ‖x‖ ≤ R → ‖u x‖ ≤ ε := by
  obtain ⟨B, hB, h⟩ := T.model_le R (T.radius_nonneg.trans hR)
  obtain ⟨δ, hδ, he⟩ := exists_pos_mul_lt hε (1 + B * T.bound)
  refine ⟨δ, hδ, fun i u a hr hu x hx ↦ ?_⟩
  have ha := T.read_sub_le i u a (fun y hy ↦ hu y (hy.trans hR))
  rw [hr, zero_sub, norm_neg] at ha
  apply (norm_le_norm_sub_add _ (p i a x)).trans
  rw [one_add_mul, mul_assoc] at he
  exact (add_le_add (hu x hx) ((h i a x hx).trans (mul_le_mul_of_nonneg_left ha hB))).trans he.le
end LocalReconstruction

/-! Local nonlinear fitting by prescribed linear observations. -/

namespace LocalReconstruction
open Metric

variable {p : I → J → V → E} (T : LocalReconstruction p) {i : I} {F : J → V → E} {r : ℝ} {u : V → E}

def tolerance : ℝ := 1 / (2 * (1 + T.bound))

theorem tolerance_pos : 0 < T.tolerance := by
  have := T.bound_nonneg
  unfold tolerance
  positivity

def IsClose (i : I) (F : J → V → E) (r : ℝ) : Prop :=
  ∀ a b, ‖a‖ ≤ r → ‖b‖ ≤ r → ∀ x : V, ‖x‖ ≤ T.radius →
    ‖F a x - F b x - p i (a - b) x‖ ≤ T.tolerance * ‖a - b‖

variable {T}

theorem IsClose.contract (hF : T.IsClose i F r) {a b : J} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖T.read i (F a) - T.read i (F b) - (a - b)‖ ≤ (1 / 2 : ℝ) * ‖a - b‖ := by
  have h := T.read_sub_le i (F a - F b) (a - b) (hF a b ha hb)
  rw [map_sub, ← mul_assoc] at h
  have hc := T.bound_nonneg
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [tolerance, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  linarith

theorem IsClose.fit_le (hF : T.IsClose i F r)
    {a b : J} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hfit : T.read i (u - F a) = 0)
    {M : ℝ} (hu : ∀ x, ‖x‖ ≤ T.radius → ‖u x - F b x‖ ≤ M) : ‖a - b‖ ≤ 2 * T.bound * M := by
  have h := T.read_le i (u - F b) M hu
  rw [map_sub, sub_eq_zero] at hfit
  rw [map_sub, hfit] at h
  have hh := norm_le_norm_sub_add (a - b) (T.read i (F a) - T.read i (F b))
  rw [norm_sub_rev (a - b)] at hh
  linarith [hF.contract ha hb]

theorem IsClose.exists_fit [CompleteSpace J] (hF : T.IsClose i F r)
    (hr : 0 ≤ r) (hu : ‖T.read i (u - F 0)‖ ≤ r / 2) :
    ∃ a : J, ‖a‖ ≤ r ∧ T.read i (u - F a) = 0 := by
  let G := fun a ↦ a + T.read i (u - F a)
  let S := closedBall (0 : J) r
  have hzero : (0 : J) ∈ S := mem_closedBall_self hr
  have he {a : J} : a ∈ S ↔ ‖a‖ ≤ r := by rw [show S = _ from rfl, mem_closedBall, dist_zero_right]
  have hc {a b : J} (ha : a ∈ S) (hb : b ∈ S) : ‖G a - G b‖ ≤ (1 / 2 : ℝ) * ‖a - b‖ := by
    have hh := hF.contract (he.mp ha) (he.mp hb)
    rw [norm_sub_rev] at hh
    simpa only [G, map_sub, show ∀ a b t x y : J, a + (t - x) - (b + (t - y)) =
      a - b - (x - y) from fun _ _ _ _ _ ↦ by abel] using hh
  have hmap : MapsTo G S S := by
    intro a ha
    apply he.mpr
    have hh := hc ha hzero
    rw [sub_zero] at hh
    have h0 : ‖G 0‖ ≤ r / 2 := by simpa only [G, zero_add] using hu
    exact (norm_le_norm_sub_add (G a) (G 0)).trans (by linarith [he.mp ha])
  have hg : ContractingWith (1 / 2 : ℝ≥0) (hmap.restrict G S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    change dist (G a) (G b) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (a : J) (b : J)
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using!
      hc a.property b.property
  obtain ⟨a, ha, hga, _⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hmap hg hzero (edist_ne_top _ _)
  exact ⟨a, he.mp ha, add_eq_left.mp (show a + T.read i (u - F a) = a from hga)⟩
end LocalReconstruction
end

namespace BUC
variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The reciprocal radial weight, held constant beyond radius `R`. -/
def cappedInverseWeight (η R : ℝ) : BUC V ℝ :=
  let r : BUC V ℝ := ofBounded (fun x ↦ min ‖x‖ R)
    ((lipschitzWith_one_norm (E := V)).min_const R).uniformContinuous
    ⟨|R|, fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_min ((neg_nonpos.mpr (abs_nonneg _)).trans (norm_nonneg _)) (neg_abs_le _),
        (min_le_right _ _).trans (le_abs_self _)⟩⟩
  compContinuous (fun t ↦ Real.exp (η * t)) (by fun_prop) r

/-- On the support of a fixed cutoff the reciprocal weight is bounded.
Clipping the reciprocal there gives a bounded operator on the weighted data. -/
theorem exists_ballCutoff_factor {η : ℝ} (hη : 0 ≤ η) (R : ℝ) :
    ∃ B : BUC V E →L[ℝ] BUC V E, ∀ u,
      B (scalarAction (radialWeight hη 0) u) = ballCutoff 0 R u := by
  refine ⟨(ballCutoff 0 R).comp (scalarAction (cappedInverseWeight η (R + 1))), fun u ↦ ?_⟩
  ext x
  rw [ContinuousLinearMap.comp_apply]
  rcases le_total (R + 1) (dist x 0) with hx | hx
  · rw [ballCutoff_eq_zero _ _ _ hx, ballCutoff_eq_zero _ _ _ hx]
  rw [dist_zero_right] at hx
  rw [ballCutoff_apply, ballCutoff_apply, scalarAction_apply, scalarAction_apply,
    radialWeight_apply, dist_zero_right]
  change _ • (Real.exp (η * min ‖x‖ (R + 1)) • Real.exp (-(η * ‖x‖)) • u x) = _
  rw [min_eq_left hx, Real.exp_neg, smul_inv_smul₀ (Real.exp_pos _).ne']

/-! Compact approximation in a radial weight by truncating the input and the output. -/

/-- A compact output localization alone does not control the inverse weight
on the input. The tail estimate allows a bounded truncated inverse there. -/
theorem exists_weighted_compact_approximation (A : BUC V E →L[ℝ] BUC V E)
    {η : ℝ} (hη : 0 ≤ η) {R S ε : ℝ} (hε : 0 ≤ ε)
    (hc : IsCompactOperator ((scalarAction (radialCutoff (V := V) R)).comp A))
    (he : ∀ u : BUC V E, ∀ x : V, R ≤ ‖x‖ →
      ‖radialWeight hη (0 : V) x • A u x‖ ≤ ε * ‖scalarAction (radialWeight hη 0) u‖)
    (ht : ∀ u : BUC V E, ∀ x : V, (∀ y, dist y x < S → u y = 0) →
      ‖radialWeight hη (0 : V) x • A u x‖ ≤ ε * ‖scalarAction (radialWeight hη 0) u‖) :
    ∃ Q : BUC V E →L[ℝ] BUC V E, IsCompactOperator Q ∧
      ∀ u : BUC V E, let W : BUC V E →L[ℝ] BUC V E := scalarAction (radialWeight hη 0)
      ‖W (A u) - W (Q (W u))‖ ≤ ε * ‖W u‖ := by
  let a := radialWeight hη (0 : V)
  let W : BUC V E →L[ℝ] BUC V E := scalarAction a
  let χ := radialCutoff (V := V) R
  obtain ⟨B, hB⟩ := exists_ballCutoff_factor (V := V) (E := E) hη (R + 1 + S)
  let Q := ((scalarAction χ).comp A).comp B
  refine ⟨Q, hc.comp_clm B, fun u ↦ ?_⟩
  let v := u - B (W u)
  have hv : v = u - ballCutoff 0 (R + 1 + S) u := congrArg (u - ·) (hB u)
  have hN : 0 ≤ ε * ‖W u‖ := mul_nonneg hε (norm_nonneg _)
  have htail (x : V) (hx : ‖x‖ ≤ R + 1) : ‖a x • A v x‖ ≤ ε * ‖W u‖ := by
    have hz (y : V) (hy : dist y x < S) : v y = 0 := by
      have hy' : dist y 0 ≤ R + 1 + S := by
        have hdist := dist_triangle y x 0
        rw [dist_zero_right x] at hdist
        linarith
      rw [hv, sub_apply, ballCutoff_eq_self _ _ _ hy', sub_self]
    apply (ht v x hz).trans
    rw [hv]
    exact mul_le_mul_of_nonneg_left (norm_scalarAction_sub_ballCutoff_le _ _ _ a) hε
  apply (norm_le hN).mpr
  intro x
  have heq : (W (A u) - W (Q (W u))) x = (1 - χ x) • (a x • A u x) + χ x • (a x • A v x) := by
    change a x • A u x - a x • (χ x • A (B (W u)) x) = _
    unfold v
    rw [map_sub, sub_apply, sub_smul, one_smul, smul_sub, smul_sub, smul_comm (a x) (χ x)]
    abel
  rw [heq]
  rcases le_total ‖x‖ R with hx | hx
  · rw [show χ x = 1 from radialCutoff_eq_one R hx, sub_self, zero_smul, one_smul, zero_add]
    exact htail x (by linarith)
  rcases le_total (R + 1) ‖x‖ with hx' | hx'
  · rw [show χ x = 0 from radialCutoff_eq_zero R hx', sub_zero, one_smul, zero_smul, add_zero]
    exact he u x hx
  have h₀ : 0 ≤ χ x := radialCutoff_nonneg R x
  have h₁ : 0 ≤ 1 - χ x := sub_nonneg.mpr (radialCutoff_le_one R x)
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul (χ x), Real.norm_of_nonneg h₀, Real.norm_of_nonneg h₁]
  exact (add_le_add (mul_le_mul_of_nonneg_left (he u x hx) h₁)
    (mul_le_mul_of_nonneg_left (htail x hx') h₀)).trans_eq (by ring)
end BUC
end SpiralWave
