/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import Mathlib

/-! # Global solutions of linear ordinary differential equations

The coefficient is continuous on the whole line and may be unbounded.
A single weighted Picard contraction constructs the solution in both
directions from the initial time.
-/

@[expose] public noncomputable section

namespace SpiralWave.LinearODE
open Real Set MeasureTheory BoundedContinuousFunction
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A : ℝ → E →L[ℂ] E}

private theorem exists_weight (hA : Continuous A) :
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ t, 1 ≤ w t) ∧
      ∀ t, (∫ s in min 0 t..max 0 t, ‖A s‖ * w s) ≤ w t / 2 := by
  let N (t : ℝ) := ∫ s in (0 : ℝ)..t, ‖A s‖
  have hd (t : ℝ) : HasDerivAt N ‖A t‖ t := (hA.norm.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hm := monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ (hd t).deriv.symm ▸ norm_nonneg _)
  have hc : Continuous N := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have hz : N 0 = 0 := by simp [N]
  let w (t : ℝ) := exp (2 * |N t|)
  have hw : Continuous w := by unfold w; fun_prop
  refine ⟨w, hw, fun t ↦ one_le_exp (by positivity), fun t ↦ ?_⟩
  have hg := hA.norm.mul hw
  rcases le_total 0 t with ht | ht
  · rw [min_eq_left ht, max_eq_right ht]
    have he : (∫ s in (0 : ℝ)..t, ‖A s‖ * w s) =
        exp (2 * N t) / 2 - exp (2 * N 0) / 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ exp (2 * N s) / 2) ?_ (hg.intervalIntegrable _ _)
      rw [uIcc_of_le ht]
      intro s hs
      apply (((hd s).const_mul 2).exp.div_const _).congr_deriv
      unfold w
      rw [abs_of_nonneg (hz ▸ hm hs.1 : 0 ≤ N s)]
      ring
    rw [he]
    unfold w
    rw [abs_of_nonneg (hz ▸ hm ht : 0 ≤ N t)]
    exact sub_le_self _ (by positivity)
  rw [min_eq_right ht, max_eq_left ht]
  have he : (∫ s in t..0, ‖A s‖ * w s) =
      -exp (-2 * N 0) / 2 - -exp (-2 * N t) / 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ -exp (-2 * N s) / 2) ?_ (hg.intervalIntegrable _ _)
    rw [uIcc_of_le ht]
    intro s hs
    apply (((hd s).const_mul (-2)).exp.fun_neg.div_const _).congr_deriv
    unfold w
    rw [abs_of_nonpos (hz ▸ hm hs.2 : N s ≤ 0), mul_neg, neg_mul]
    ring
  rw [he]
  unfold w
  rw [abs_of_nonpos (hz ▸ hm ht : N t ≤ 0), mul_neg, neg_mul, neg_mul]
  linarith only [exp_pos (-(2 * N 0))]

private theorem weighted_bound (hA : Continuous A) {w : ℝ → ℝ} (hw : Continuous w)
    (hp : ∀ t, 1 ≤ w t) (hi : ∀ t, (∫ s in min 0 t..max 0 t, ‖A s‖ * w s) ≤ w t / 2)
    (x : ℝ →ᵇ E) (t : ℝ) :
    ‖∫ s in (0 : ℝ)..t, A s (w s • x s)‖ ≤ w t / 2 * ‖x‖ := by
  have hg : Continuous (fun s ↦ A s (w s • x s)) := by fun_prop
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  rw [uIoc, ← intervalIntegral.integral_of_le inf_le_sup]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hi t) (norm_nonneg _))
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on min_le_max (hg.norm.intervalIntegrable _ _)
    (by apply Continuous.intervalIntegrable; fun_prop) fun s _ ↦ ?_
  refine ((A s).le_opNorm _).trans ?_
  rw [norm_smul, norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hp s)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (x.norm_coe_le_norm s)
    (mul_nonneg (norm_nonneg _) (zero_le_one.trans (hp s)))

theorem exists_solution [CompleteSpace E] (hA : Continuous A) (v : E) :
    ∃ x : ℝ → E, x 0 = v ∧ ∀ t, HasDerivAt x (A t (x t)) t := by
  obtain ⟨w, hw, hp, hi⟩ := exists_weight hA
  have hw' (t : ℝ) : 0 < w t := zero_lt_one.trans_le (hp t)
  let f (x : ℝ →ᵇ E) (t : ℝ) := A t (w t • x t)
  let g (x : ℝ →ᵇ E) (t : ℝ) := v + ∫ s in (0 : ℝ)..t, f x s
  let T (x : ℝ →ᵇ E) (t : ℝ) := (w t)⁻¹ • g x t
  have hf (x) : Continuous (f x) := by unfold f; fun_prop
  have hg (x t) : HasDerivAt (g x) (f x t) t :=
    ((hf x).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add v
  have hT (x) : Continuous (T x) :=
    (hw.inv₀ (fun t ↦ (hw' t).ne')).smul
      (continuous_iff_continuousAt.mpr fun t ↦ (hg x t).continuousAt)
  have he (x y : ℝ →ᵇ E) (t : ℝ) : dist (T x t) (T y t) ≤ 1 / 2 * dist x y := by
    have hu : g x t - g y t = ∫ s in (0 : ℝ)..t, A s (w s • (x - y) s) := by
      unfold g
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        ((hf x).intervalIntegrable _ _) ((hf y).intervalIntegrable _ _)]
      simp only [f, sub_apply, smul_sub, map_sub]
    unfold T
    rw [dist_eq_norm, ← smul_sub, hu, norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr (hw' t)),
      dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left (weighted_bound hA hw hp hi (x - y) t)
      (inv_pos.mpr (hw' t)).le).trans_eq ?_
    have := hw' t
    field_simp
  have hb (x : ℝ →ᵇ E) (t : ℝ) : ‖T x t‖ ≤ ‖x‖ / 2 + ‖v‖ := by
    have hu : T 0 t = (w t)⁻¹ • v := by simp [T, g, f]
    have hl := he x 0 t
    rw [dist_zero_right, hu] at hl
    have hn : ‖(w t)⁻¹ • v‖ ≤ ‖v‖ := by
      rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr (hw' t))]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hp t))
    have ht := dist_triangle (T x t) ((w t)⁻¹ • v) 0
    rw [dist_zero_right, dist_zero_right] at ht
    linarith only [hl, hn, ht]
  let R (x : ℝ →ᵇ E) : ℝ →ᵇ E :=
    mkOfBound ⟨T x, hT x⟩ (‖x‖ + 2 * ‖v‖) fun t s ↦ by
      change dist (T x t) (T x s) ≤ _
      linarith only [dist_le_norm_add_norm (T x t) (T x s), hb x t, hb x s]
  have hr : ContractingWith (1 / 2 : ℝ≥0) R := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦
      (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t ↦ ?_⟩
    change dist (T x t) (T y t) ≤ _
    simpa using he x y t
  let x := ContractingWith.fixedPoint R hr
  have hx (t : ℝ) : x t = T x t := congrArg (fun u : ℝ →ᵇ E ↦ u t) hr.fixedPoint_isFixedPt.symm
  refine ⟨g x, by simp [g], fun t ↦ ?_⟩
  apply (hg x t).congr_deriv
  unfold f
  rw [hx t]
  unfold T
  rw [smul_inv_smul₀ (hw' t).ne']

theorem unique {x y : ℝ → E} (hA : Continuous A)
    (hx : ∀ t, HasDerivAt x (A t (x t)) t) (hy : ∀ t, HasDerivAt y (A t (y t)) t)
    (h : x 0 = y 0) : x = y := by
  funext t
  let a := min 0 t - 1
  let b := max 0 t + 1
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun s ↦ ‖A s‖) (Icc a b) from hA.norm.continuousOn)
  have hv (s : ℝ) (hs : s ∈ Ioo a b) : LipschitzOnWith K.toNNReal (A s) Set.univ := by
    refine ((A s).lipschitzWith.weaken ?_).lipschitzOnWith
    apply NNReal.coe_le_coe.mp
    exact (hK (mem_image_of_mem _ (Ioo_subset_Icc_self hs))).trans (Real.le_coe_toNNReal _)
  have h₀ : 0 ∈ Ioo a b := ⟨by unfold a; linarith [min_le_left (0 : ℝ) t],
    by unfold b; linarith [le_max_left (0 : ℝ) t]⟩
  exact ODE_solution_unique_of_mem_Icc (v := fun s ↦ A s) (s := fun _ ↦ univ) hv h₀
    (fun s _ ↦ (hx s).continuousAt.continuousWithinAt) (fun s _ ↦ hx s) (fun _ _ ↦ mem_univ _)
    (fun s _ ↦ (hy s).continuousAt.continuousWithinAt) (fun s _ ↦ hy s) (fun _ _ ↦ mem_univ _) h
    ⟨by unfold a; linarith [min_le_right (0 : ℝ) t], by unfold b; linarith [le_max_right (0 : ℝ) t]⟩

variable [CompleteSpace E]

/-- Linear dependence of a trajectory on its initial value at zero. -/
def flow (hA : Continuous A) : E →ₗ[ℂ] ℝ → E where
  toFun x := (exists_solution hA x).choose
  map_add' x y := by
    have hx := (exists_solution hA x).choose_spec
    have hy := (exists_solution hA y).choose_spec
    have hxy := (exists_solution hA (x + y)).choose_spec
    refine unique hA hxy.2 (fun t ↦ ?_) (by simp only [Pi.add_apply, hx.1, hy.1, hxy.1])
    rw [Pi.add_apply, map_add]
    exact (hx.2 t).add (hy.2 t)
  map_smul' c x := by
    have hx := (exists_solution hA x).choose_spec
    have hcx := (exists_solution hA (c • x)).choose_spec
    refine unique hA hcx.2 (fun t ↦ ?_) (by simp only [Pi.smul_apply, hx.1, hcx.1, RingHom.id_apply])
    rw [Pi.smul_apply, map_smul]
    exact (hx.2 t).const_smul c

@[simp] theorem flow_zero (hA : Continuous A) (x : E) : flow hA x 0 = x :=
  (exists_solution hA x).choose_spec.1

theorem flow_deriv (hA : Continuous A) (x : E) (t : ℝ) :
    HasDerivAt (flow hA x) (A t (flow hA x t)) t :=
  (exists_solution hA x).choose_spec.2 t

end SpiralWave.LinearODE
