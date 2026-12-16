/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Calculus.DilationAverage

/-! # A regular initial value problem for a singular Euler equation

We solve `t y'' + 2 y' = H(t,y)` with prescribed value at zero. The
integral equation for the regular solution is contractive in an exponentially
weighted norm, simultaneously in time and in an auxiliary parameter.
-/

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function MeasureTheory Real Set BoundedContinuousFunction
open scoped ContDiff NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : Type*} [TopologicalSpace P]

namespace EulerIVP

def primitive (f : ℝ → E) (t : ℝ) := ∫ u in (0 : ℝ)..t, dilationAverage 1 f u

omit [CompleteSpace E] in
private theorem average_bound {f : ℝ → E} {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hf : ∀ t, ‖f t‖ ≤ exp (2 * K * |t|) * K * M) (u : ℝ) :
    ‖dilationAverage 1 f u‖ ≤ exp (2 * K * |u|) * K * M := by
  let C := exp (2 * K * |u|) * K * M
  have he (s : ℝ) (hs : s ∈ uIoc (0 : ℝ) 1) : ‖s ^ 1 • f (s * u)‖ ≤ C := by
    rw [uIoc_of_le zero_le_one] at hs
    rw [pow_one, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans ((hf _).trans ?_)
    rw [abs_mul, abs_of_pos hs.1]
    unfold C
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) hs.2
  simpa only [sub_zero, abs_one, mul_one] using! intervalIntegral.norm_integral_le_of_norm_le_const he

omit [CompleteSpace E] in
private theorem primitive_bound {f : ℝ → E} {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hf : ∀ t, ‖f t‖ ≤ exp (2 * K * |t|) * K * M) (t : ℝ) :
    ‖primitive f t‖ ≤ exp (2 * K * |t|) * (M / 2) := by
  let g (s : ℝ) := exp (2 * K * |t| * s) * (M / 2)
  let d (s : ℝ) := exp (2 * K * |t| * s) * K * M * |t|
  have hd (s : ℝ) : HasDerivAt g (d s) s := by
    apply ((((hasDerivAt_id' s).const_mul (2 * K * |t|)).exp).mul_const (M / 2)).congr_deriv
    unfold d
    ring
  have hc : Continuous d := by unfold d; fun_prop
  have he (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      ‖t • dilationAverage 1 f (s * t)‖ ≤ d s := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    unfold d
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    simpa only [abs_mul, abs_of_pos hs.1, mul_assoc, mul_comm, mul_left_comm] using
      average_bound hK hM hf (s * t)
  have he' := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (Eventually.of_forall he) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_right (dilationAverage 1 f), zero_mul, one_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) (hc.intervalIntegrable _ _)] at he'
  apply he'.trans
  simp only [g, mul_one, mul_zero, exp_zero, one_mul]
  exact sub_le_self _ (by positivity)

omit [CompleteSpace E] in
private theorem primitive_sub {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    primitive f t - primitive g t = primitive (fun s ↦ f s - g s) t := by
  unfold primitive
  rw [← intervalIntegral.integral_sub ((continuous_dilationAverage hf 1).intervalIntegrable _ _)
    ((continuous_dilationAverage hg 1).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro u _
  unfold dilationAverage
  simp_rw [smul_sub]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]

variable (H : P → ℝ → E → E) (K : ℝ) (a : P → E)

private def rhs (X : P × ℝ →ᵇ E) (p : P) (t : ℝ) :=
  H p t (exp (2 * K * |t|) • X (p, t))

private def step (X : P × ℝ →ᵇ E) (z : P × ℝ) :=
  exp (-(2 * K * |z.2|)) • (a z.1 + primitive (rhs H K X z.1) z.2)

variable {H K a}
  (hc : Continuous (fun z : (P × ℝ) × E ↦ H z.1.1 z.1.2 z.2))
  (hK : 0 ≤ K)
  (hl : ∀ p t x y, ‖H p t x - H p t y‖ ≤ K * ‖x - y‖)

omit [CompleteSpace E] in
include hc in
private theorem continuous_rhs (X : P × ℝ →ᵇ E) :
    Continuous (uncurry (rhs H K X)) := by
  exact hc.comp (continuous_id.prodMk (by fun_prop :
    Continuous fun z : P × ℝ ↦ exp (2 * K * |z.2|) • X z))

omit [CompleteSpace E] in
include hc in
private theorem continuous_step (ha : Continuous a) (X : P × ℝ →ᵇ E) :
    Continuous (step H K a X) := by
  have hd := continuous_rhs (K := K) hc X
  unfold step primitive dilationAverage
  refine Continuous.smul (by fun_prop) ((ha.comp continuous_fst).add ?_)
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_snd
  unfold uncurry
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact Continuous.smul (by fun_prop) (hd.comp (by fun_prop :
    Continuous fun z : ((P × ℝ) × ℝ) × ℝ ↦ (z.1.1.1, z.2 * z.1.2)))

omit [CompleteSpace E] in
include hc hK hl in
private theorem step_bound (a : P → E) (X Y : P × ℝ →ᵇ E) (z : P × ℝ) :
    ‖step H K a X z - step H K a Y z‖ ≤ ‖X - Y‖ / 2 := by
  have hcts (Z : P × ℝ →ᵇ E) : Continuous (rhs H K Z z.1) :=
    (continuous_rhs hc Z).comp (continuous_const.prodMk continuous_id')
  have hb (t : ℝ) : ‖rhs H K X z.1 t - rhs H K Y z.1 t‖ ≤
      exp (2 * K * |t|) * K * ‖X - Y‖ := by
    refine (hl _ _ _ _).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_left_comm, mul_assoc _ K ‖X - Y‖]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (norm_coe_le_norm (X - Y) (z.1, t)) hK) (exp_pos _).le
  unfold step
  rw [← smul_sub, add_sub_add_left_eq_sub, primitive_sub (hcts X) (hcts Y), norm_smul,
    Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (primitive_bound hK (norm_nonneg (X - Y)) hb z.2)
    (exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

include hc hK hl in
private theorem integral_solution (h₀ : ∀ p t, H p t 0 = 0)
    (ha : Continuous a) {M : ℝ} (hb : ∀ p, ‖a p‖ ≤ M) :
    ∃ Y : P → ℝ → E, Continuous (uncurry Y) ∧
      ∀ p t, Y p t = a p + primitive (fun s ↦ H p s (Y p s)) t := by
  have hzero (z : P × ℝ) : ‖step H K a 0 z‖ ≤ M := by
    have hex : exp (-(2 * K * |z.2|)) ≤ 1 := exp_le_one_iff.mpr (by simp; positivity)
    simp only [step, primitive, rhs, zero_apply, smul_zero, h₀, dilationAverage,
      intervalIntegral.integral_zero, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hex).trans (hb z.1)
  have hbounded (X : P × ℝ →ᵇ E) (z : P × ℝ) :
      ‖step H K a X z‖ ≤ ‖X‖ / 2 + M := by
    refine (norm_le_norm_sub_add (step H K a X z) (step H K a 0 z)).trans (add_le_add ?_ (hzero z))
    simpa using step_bound hc hK hl a X 0 z
  let T (X : P × ℝ →ᵇ E) := ofNormedAddCommGroup (step H K a X)
    (continuous_step hc ha X) _ (hbounded X)
  have hT : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, lipschitzWith_iff_norm_sub_le.mpr fun X Y ↦ ?_⟩
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro z
    simpa [div_eq_mul_inv, mul_comm, T] using! step_bound hc hK hl a X Y z
  let X := hT.fixedPoint T
  have he : T X = X := hT.fixedPoint_isFixedPt
  refine ⟨fun p t ↦ exp (2 * K * |t|) • X (p, t), by unfold uncurry; fun_prop, ?_⟩
  intro p t
  have hz : exp (-(2 * K * |t|)) • (a p + primitive (rhs H K X p) t) = X (p, t) :=
    DFunLike.congr_fun he (p, t)
  change exp _ • X (p, t) = a p + primitive (rhs H K X p) t
  rw [← hz, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]

omit [CompleteSpace E] in
private theorem smooth {H : ℝ → E → E} (hs : ContDiff ℝ ∞ (uncurry H))
    {Y : ℝ → E} (hy : Continuous Y)
    (hd : ∀ t, HasDerivAt Y (dilationAverage 1 (fun s ↦ H s (Y s)) t) t) :
    ContDiff ℝ ∞ Y := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero, contDiff_zero] using hy
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hd t).differentiableAt, by simp, ?_⟩
    rw [funext fun t ↦ (hd t).deriv]
    exact contDiff_dilationAverage ((contDiff_infty.mp hs n).comp (contDiff_id.prodMk ih)) 1

include hc hK hl in
/-- A joint family of regular solutions with continuous first derivatives
in time and smooth time dependence at every parameter. -/
theorem exists_solution (h₀ : ∀ p t, H p t 0 = 0)
    (hs : ∀ p, ContDiff ℝ ∞ (uncurry (H p))) (ha : Continuous a)
    {M : ℝ} (hb : ∀ p, ‖a p‖ ≤ M) :
    ∃ Y : P → ℝ → E, Continuous (uncurry Y) ∧ Continuous (uncurry (deriv ∘ Y)) ∧
      ∀ p, Y p 0 = a p ∧ ContDiff ℝ ∞ (Y p) ∧
        ∀ t, t • deriv (deriv (Y p)) t + (2 : ℝ) • deriv (Y p) t = H p t (Y p t) := by
  obtain ⟨Y, hy, he⟩ := integral_solution hc hK hl h₀ ha hb
  let F (p : P) (t : ℝ) := H p t (Y p t)
  have hF : Continuous (uncurry F) := hc.comp (continuous_id.prodMk hy)
  have hd (p : P) (t : ℝ) : HasDerivAt (Y p) (dilationAverage 1 (F p) t) t := by
    have hcts := continuous_dilationAverage (show Continuous (F p) from
      hF.comp (continuous_const.prodMk continuous_id')) 1
    have h := intervalIntegral.integral_hasDerivAt_right (hcts.intervalIntegrable 0 t)
      (hcts.stronglyMeasurableAtFilter _ _) hcts.continuousAt
    exact (h.const_add (a p)).congr_of_eventuallyEq (.of_forall (he p))
  have hd' (p : P) : deriv (Y p) = dilationAverage 1 (F p) := funext fun t ↦ (hd p t).deriv
  refine ⟨Y, hy, ?_, ?_⟩
  · change Continuous (fun z : P × ℝ ↦ deriv (Y z.1) z.2)
    simp only [hd', dilationAverage]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact Continuous.smul (by fun_prop) (hF.comp (by fun_prop :
      Continuous fun z : (P × ℝ) × ℝ ↦ (z.1.1, z.2 * z.1.2)))
  intro p
  have hsm := smooth (hs p) (show Continuous (Y p) from
    hy.comp (continuous_const.prodMk continuous_id')) (hd p)
  refine ⟨by simpa [primitive] using he p 0, hsm, fun t ↦ ?_⟩
  rw [hd' p]
  exact dilationAverage_euler (f := F p)
    (((hs p).comp (contDiff_id.prodMk hsm)).of_le (by simp)) t

end EulerIVP
end SpiralWave
