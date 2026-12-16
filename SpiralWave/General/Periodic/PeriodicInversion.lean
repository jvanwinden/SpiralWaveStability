/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.FunctionSpaces.PeriodicMap

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

theorem periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {P : ℝ} (hu : Periodic u P) : Periodic (deriv u) P := by
  intro t
  rw [← deriv_comp_add_const]
  congr 1
  exact funext hu

/-! An explicit periodic inverse for a first-order scalar differential operator. -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def periodicFirstPrimitive (P a : ℝ) (b : ℝ → E) (t : ℝ) : E :=
  (Real.exp (a * P) - 1)⁻¹ • (Real.exp (-a * t) •
    ∫ r in t..t + P, Real.exp (a * r) • b r)

theorem periodicFirstPrimitive_eq_kernel (P a : ℝ) (b : ℝ → E) (t : ℝ) :
    periodicFirstPrimitive P a b t =
      (Real.exp (a * P) - 1)⁻¹ • ∫ s in (0 : ℝ)..P, Real.exp (a * s) • b (t + s) := by
  have he := intervalIntegral.integral_comp_add_left (fun r ↦ Real.exp (a * r) • b r) t
    (a := 0) (b := P)
  rw [add_zero] at he
  rw [periodicFirstPrimitive, ← he, ← intervalIntegral.integral_smul]
  simp only [smul_smul, ← Real.exp_add, mul_add, neg_mul, neg_add_cancel_left]

variable [CompleteSpace E]

theorem hasDerivAt_period_integral (P : ℝ) {B : ℝ → E} (hB : Continuous B) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ r in s..s + P, B r) (B (t + P) - B t) t := by
  have hd := intervalIntegral.integral_hasFDerivAt (hB.intervalIntegrable t (t + P))
    (hB.stronglyMeasurableAtFilter _ _) (hB.stronglyMeasurableAtFilter _ _)
    hB.continuousAt hB.continuousAt
  simpa [comp_def] using hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).add_const P))

theorem hasDerivAt_periodicFirstPrimitive {P a : ℝ} {b : ℝ → E}
    (hb : Continuous b) (hp : Periodic b P) (ha : Real.exp (a * P) ≠ 1) (t : ℝ) :
    HasDerivAt (periodicFirstPrimitive P a b) (b t - a • periodicFirstPrimitive P a b t) t := by
  let B (r : ℝ) := Real.exp (a * r) • b r
  have hB : Continuous B := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul hb
  have hd := (((hasDerivAt_id t).const_mul (-a)).exp.smul (hasDerivAt_period_integral P hB t)).const_smul
    (Real.exp (a * P) - 1)⁻¹
  have hforce : Real.exp (-a * t) • (B (t + P) - B t) = (Real.exp (a * P) - 1) • b t := by
    simp only [B, hp t, smul_sub, smul_smul, ← Real.exp_add, mul_add, neg_mul,
      neg_add_cancel_left, neg_add_cancel, Real.exp_zero, sub_smul, one_smul]
  change HasDerivAt (periodicFirstPrimitive P a b)
    ((Real.exp (a * P) - 1)⁻¹ • (Real.exp (-a * t) • (B (t + P) - B t) +
      (Real.exp (-a * t) * (-a * 1)) • ∫ r in t..t + P, B r)) t at hd
  rw [hforce, smul_add, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ha), one_smul] at hd
  convert hd using 1
  dsimp only [periodicFirstPrimitive, B]
  module
end

/-! Bounded inverses of periodic first-order equations over the real or complex scalars. -/

namespace PeriodicMap
variable {𝕜 : Type*} [RCLike 𝕜] {P : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedSpace 𝕜 E]
variable [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

def firstInverse (hP : 0 < P) (a : ℝ) (ha : Real.exp (a * P) ≠ 1) :
    PeriodicMap 𝕜 P E →L[𝕜] PeriodicMap 𝕜 P E := by
  let T (u : PeriodicMap 𝕜 P E) := periodicFirstPrimitive P a u
  have hc (u : PeriodicMap 𝕜 P E) : Continuous (T u) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_periodicFirstPrimitive u.continuous u.periodic ha t).continuousAt
  have hp (u : PeriodicMap 𝕜 P E) : Periodic (T u) P := by
    intro t
    simp only [T, periodicFirstPrimitive_eq_kernel, add_right_comm t P, u.periodic _]
  let M := |(Real.exp (a * P) - 1)⁻¹| * Real.exp (|a| * P) * P
  have hi (u : PeriodicMap 𝕜 P E) (t : ℝ) :
      IntervalIntegrable (fun s ↦ Real.exp (a * s) • u (t + s)) volume 0 P :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (u.continuous.comp (continuous_const.add continuous_id))).intervalIntegrable _ _
  refine LinearMap.mkContinuous
    { toFun := fun u ↦ ofContinuous hP.ne' (T u) (hc u) (hp u)
      map_add' := ?_
      map_smul' := ?_ } M ?_
  · intro u v
    ext t
    change T (u + v) t = T u t + T v t
    simp only [T, periodicFirstPrimitive_eq_kernel, add_apply, smul_add]
    rw [intervalIntegral.integral_add (hi u t) (hi v t), smul_add]
  · intro c u
    ext t
    change T (c • u) t = c • T u t
    simp only [T, periodicFirstPrimitive_eq_kernel, smul_apply, smul_comm (Real.exp (a * _)) c]
    rw [intervalIntegral.integral_smul, smul_comm]
  · intro u
    apply (norm_le (show 0 ≤ M * ‖u‖ by unfold M; positivity)).mpr
    intro t
    change ‖T u t‖ ≤ _
    rw [show T u = periodicFirstPrimitive P a u from rfl, periodicFirstPrimitive_eq_kernel,
      norm_smul, Real.norm_eq_abs]
    have hb (s : ℝ) (hs : s ∈ uIoc 0 P) :
        ‖Real.exp (a * s) • u (t + s)‖ ≤ Real.exp (|a| * P) * ‖u‖ := by
      rw [uIoc_of_le hP.le] at hs
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul (le_abs_self a) hs.2 hs.1.le (abs_nonneg _)))
        (u.norm_apply_le _) (norm_nonneg _) (Real.exp_pos _).le
    apply (mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_of_norm_le_const hb) (abs_nonneg _)).trans_eq
    rw [sub_zero, abs_of_pos hP]
    unfold M
    ring

theorem hasDerivAt_firstInverse (hP : 0 < P) (a : ℝ) (ha : Real.exp (a * P) ≠ 1)
    (u : PeriodicMap 𝕜 P E) (t : ℝ) :
    HasDerivAt (firstInverse hP a ha u) (u t - a • firstInverse hP a ha u t) t :=
  hasDerivAt_periodicFirstPrimitive u.continuous u.periodic ha t

theorem firstInverse_unique (hP : 0 < P) (a : ℝ) (ha : Real.exp (a * P) ≠ 1)
    (u : PeriodicMap 𝕜 P E) {v : ℝ → E} (hp : Periodic v P)
    (hd : ∀ t, HasDerivAt v (u t - a • v t) t) : v = firstInverse hP a ha u := by
  let w (t : ℝ) := v t - firstInverse hP a ha u t
  have hz (t : ℝ) : HasDerivAt (fun r ↦ Real.exp (a * r) • w r) 0 t := by
    convert! (((hasDerivAt_id t).const_mul a).exp.smul
      ((hd t).sub (hasDerivAt_firstInverse hP a ha u t))) using 1
    simp only [id_eq, mul_one, Pi.sub_apply]
    module
  funext t
  have hc := is_const_of_deriv_eq_zero (fun r ↦ (hz r).differentiableAt)
    (fun r ↦ (hz r).deriv) (t + P) t
  have hw : w (t + P) = w t := by rw [show Periodic w P from hp.sub (firstInverse hP a ha u).periodic]
  rw [hw, mul_add, Real.exp_add, mul_smul] at hc
  have he := smul_right_injective _ (Real.exp_ne_zero _) hc
  have hh : (Real.exp (a * P) - 1) • w t = 0 := by rw [sub_smul, one_smul, he, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr ha))

theorem contDiff_firstInverse (hP : 0 < P) (a : ℝ) (ha : Real.exp (a * P) ≠ 1)
    (u : PeriodicMap 𝕜 P E) : ContDiff ℝ 1 (firstInverse hP a ha u) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t ↦ (hasDerivAt_firstInverse hP a ha u t).differentiableAt, ?_⟩
  have he : deriv (firstInverse hP a ha u) = fun t ↦ u t - a • firstInverse hP a ha u t :=
    funext fun t ↦ (hasDerivAt_firstInverse hP a ha u t).deriv
  rw [he]
  exact u.continuous.sub ((firstInverse hP a ha u).continuous.const_smul a)
/-! The periodic inverse of `∂² - 1`. -/
theorem exp_period_ne_one (hP : 0 < P) : Real.exp (1 * P) ≠ 1 := by
  simp [Real.exp_eq_one_iff, hP.ne']

theorem exp_neg_period_ne_one (hP : 0 < P) : Real.exp (-1 * P) ≠ 1 := by
  simp [Real.exp_eq_one_iff, hP.ne']

def secondInverse (hP : 0 < P) : PeriodicMap 𝕜 P E →L[𝕜] PeriodicMap 𝕜 P E :=
  (firstInverse hP 1 (exp_period_ne_one hP)).comp
    (firstInverse hP (-1) (exp_neg_period_ne_one hP))

def secondInverseDerivative (hP : 0 < P) : PeriodicMap 𝕜 P E →L[𝕜] PeriodicMap 𝕜 P E :=
  firstInverse hP (-1) (exp_neg_period_ne_one hP) - secondInverse hP

theorem hasDerivAt_secondInverse (hP : 0 < P) (u : PeriodicMap 𝕜 P E) (t : ℝ) :
    HasDerivAt (secondInverse hP u) (secondInverseDerivative hP u t) t := by
  simpa only [one_smul, secondInverseDerivative, secondInverse,
    _root_.sub_apply, sub_apply, ContinuousLinearMap.comp_apply] using!
    hasDerivAt_firstInverse hP 1 (exp_period_ne_one hP)
      (firstInverse hP (-1) (exp_neg_period_ne_one hP) u) t

theorem hasDerivAt_secondInverseDerivative (hP : 0 < P) (u : PeriodicMap 𝕜 P E) (t : ℝ) :
    HasDerivAt (secondInverseDerivative hP u) (u t + secondInverse hP u t) t := by
  have hd := (hasDerivAt_firstInverse hP (-1) (exp_neg_period_ne_one hP) u t).sub
    (hasDerivAt_secondInverse hP u t)
  convert! hd using 1
  simp only [secondInverseDerivative, _root_.sub_apply, sub_apply, neg_smul, one_smul]
  abel

theorem contDiff_secondInverse (hP : 0 < P) (u : PeriodicMap 𝕜 P E) :
    ContDiff ℝ 2 (secondInverse hP u) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_secondInverse hP u t).differentiableAt, by simp, ?_⟩
  have he : deriv (secondInverse hP u) = (secondInverseDerivative hP u) :=
    funext fun t ↦ (hasDerivAt_secondInverse hP u t).deriv
  rw [he]
  exact (contDiff_firstInverse hP (-1) (exp_neg_period_ne_one hP) u).sub
    (contDiff_firstInverse hP 1 (exp_period_ne_one hP)
      (firstInverse hP (-1) (exp_neg_period_ne_one hP) u))

theorem secondInverse_equation (hP : 0 < P) (u : PeriodicMap 𝕜 P E) (t : ℝ) :
    deriv (deriv (secondInverse hP u)) t - secondInverse hP u t = u t := by
  have he : deriv (secondInverse hP u) = (secondInverseDerivative hP u) :=
    funext fun t ↦ (hasDerivAt_secondInverse hP u t).deriv
  rw [he, (hasDerivAt_secondInverseDerivative hP u t).deriv, add_sub_cancel_right]

theorem secondInverse_injective (hP : 0 < P) :
    Function.Injective (secondInverse (𝕜 := 𝕜) (E := E) hP) := by
  intro u v huv
  ext t
  rw [← secondInverse_equation hP u t, ← secondInverse_equation hP v t, huv]

theorem secondInverse_unique (hP : 0 < P) (u : PeriodicMap 𝕜 P E) {v : ℝ → E}
    (hv : ContDiff ℝ 2 v) (hp : Periodic v P)
    (he : ∀ t, deriv (deriv v) t - v t = u t) : v = secondInverse hP u := by
  have hvd : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hvdd : Differentiable ℝ (deriv v) := hv.differentiable_deriv_two
  have hw (t : ℝ) : HasDerivAt (fun r ↦ deriv v r + v r)
      (u t - (-1 : ℝ) • (deriv v t + v t)) t := by
    convert! (hvdd t).hasDerivAt.add (hvd t).hasDerivAt using 1
    simp only [neg_smul, one_smul]
    rw [← he t]
    abel
  have hwq : (fun r ↦ deriv v r + v r) = firstInverse hP (-1) (exp_neg_period_ne_one hP) u :=
    firstInverse_unique hP (-1) (exp_neg_period_ne_one hP) u ((periodic_deriv hp).add hp) hw
  apply firstInverse_unique hP 1 (exp_period_ne_one hP) (firstInverse hP (-1) (exp_neg_period_ne_one hP) u) hp
  intro t
  rw [← hwq, one_smul, add_sub_cancel_right]
  exact (hvd t).hasDerivAt

/-! Every periodic C2 profile belongs to the range of the reference inverse. -/
def secondSource (hP : P ≠ 0) (v : PeriodicMap 𝕜 P E) (hv : ContDiff ℝ 2 v) : PeriodicMap 𝕜 P E :=
  let hv' : ContDiff ℝ 1 (deriv v) := hv.deriv'
  let hv'' : ContDiff ℝ 0 (deriv (deriv v)) := hv'.deriv'
  ofContinuous hP (fun t ↦ deriv (deriv v) t - v t) (hv''.continuous.sub v.continuous)
    ((periodic_deriv (periodic_deriv v.periodic)).sub v.periodic)

theorem secondInverse_secondSource (hP : 0 < P) (v : PeriodicMap 𝕜 P E)
    (hv : ContDiff ℝ 2 v) : secondInverse hP (secondSource hP.ne' v hv) = v := by
  apply ext
  exact congrFun (secondInverse_unique hP (secondSource hP.ne' v hv) hv v.periodic (fun _ ↦ rfl)).symm
end PeriodicMap

/-! Lipschitz bounds for a periodic family that vanishes at zero
parameter. The Lipschitz constant is proportional to the parameter. -/

section
open Metric

variable {X J E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup J] [NormedSpace ℝ J] [ProperSpace J]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem periodic_family_difference {F : ℝ → X → J → E} {P : ℝ} (hP : 0 < P)
    (hF : ContDiff ℝ ∞ (fun z : (ℝ × X) × J ↦ F z.1.1 z.1.2 z.2))
    (hper : ∀ x a, Periodic (fun θ ↦ F θ x a) P) (hzero : ∀ θ x, F θ x 0 = 0)
    {S : Set X} (hS : IsCompact S) :
    ∃ C ≥ 0, ∀ x ∈ S, ∀ a : J, ‖a‖ ≤ 1 → ∀ θ φ, ‖F θ x a - F φ x a‖ ≤ C * ‖a‖ * |θ - φ| := by
  let D := fun z : ℝ × X ↦ fun a : J ↦ deriv (fun θ ↦ F θ z.2 a) z.1
  have hd : ContDiff ℝ ∞ (uncurry D) := by
    let G := fun (y : (ℝ × X) × J) (t : ℝ) ↦ F t y.1.2 y.2
    have hg : ContDiff ℝ ∞ (uncurry G) :=
      hF.comp ((contDiff_snd.prodMk contDiff_fst.fst.snd).prodMk contDiff_fst.snd)
    exact (ContDiff.fderiv (f := G) hg contDiff_fst.fst (by simp)).clm_apply contDiff_const
  obtain ⟨C, hC, hc⟩ := uniform_difference_bound hd (isCompact_Icc.prod hS :
    IsCompact (Icc 0 P ×ˢ S)) 1
  refine ⟨C, hC, fun x hx a ha θ φ ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hF.comp ((contDiff_id.prodMk (contDiff_const (c := x))).prodMk
      (contDiff_const (c := a)))).differentiable (by simp) t) _ convex_univ (mem_univ φ) (mem_univ θ)
  intro t _
  obtain ⟨u, hu, heq⟩ := (periodic_deriv (hper x a)).exists_mem_Ico hP t 0
  rw [zero_add] at hu
  have hz : D (u, x) 0 = 0 := by simp [D, hzero]
  have hh := hc (u, x) ⟨Ico_subset_Icc_self hu, hx⟩ a 0 ha (by simp)
  rw [hz, sub_zero, sub_zero] at hh
  simp only [comp_def, id_eq, heq]
  exact hh
end

/-! Uniform first-order expansions for a smooth periodic curve. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : ℝ → E} {P : ℝ}

theorem exists_periodic_lipschitz_bound (hP : P ≠ 0) (hw : ContDiff ℝ ∞ w)
    (hp : Function.Periodic w P) : ∃ C ≥ 0, ∀ x y, ‖w x - w y‖ ≤ C * |x - y| := by
  let v := PeriodicMap.ofContinuous (𝕜 := ℝ) hP (deriv w)
    (hw.continuous_deriv (by simp)) (periodic_deriv hp)
  refine ⟨‖v‖, norm_nonneg _, fun x y ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ hw.differentiable (by simp) z)
    (fun z _ ↦ v.norm_apply_le z) convex_univ (mem_univ y) (mem_univ x)

/-- A power bound on the derivative gives one more power for the increment. -/
private theorem norm_le_of_deriv_power {g v : ℝ → E} {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hz : g 0 = 0) (hd : ∀ t, HasDerivAt g (v t) t)
    (hb : ∀ t, ‖v t‖ ≤ C * ‖t‖ ^ n) (d : ℝ) : ‖g d‖ ≤ C * ‖d‖ ^ (n + 1) := by
  have hh := (convex_closedBall (0 : ℝ) ‖d‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hd t).hasDerivWithinAt) (C := C * ‖d‖ ^ n)
    (fun t ht ↦ (hb t).trans (by rw [Metric.mem_closedBall, dist_zero_right] at ht; gcongr))
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp : d ∈ Metric.closedBall 0 ‖d‖)
  simpa only [hz, sub_zero, pow_succ, mul_assoc] using hh

private theorem hasDerivAt_linearRemainder (hw : ContDiff ℝ ∞ w) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ w (x + s) - w x - s • deriv w x) (deriv w (x + t) - deriv w x) t := by
  have hd := (hw.differentiable (by simp) (x + t)).hasDerivAt
  simpa [comp_def] using! ((hd.scomp t ((hasDerivAt_id' t).const_add x)).sub_const (w x)).sub
    ((hasDerivAt_id' t).smul_const (deriv w x))

theorem exists_periodic_taylor_bound (hP : P ≠ 0) (hw : ContDiff ℝ ∞ w)
    (hp : Function.Periodic w P) :
    ∃ C ≥ 0, ∀ x d, ‖w (x + d) - w x - d • deriv w x‖ ≤ C * d ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_periodic_lipschitz_bound hP hw.deriv' (periodic_deriv hp)
  refine ⟨C, hC, fun x d ↦ ?_⟩
  rw [← sq_abs d, ← Real.norm_eq_abs]
  exact norm_le_of_deriv_power hC 1 (by simp) (hasDerivAt_linearRemainder hw x)
    (fun t ↦ by simpa using hb (x + t) x) d

section
open Topology

/-! A bounded function with a periodic first difference has zero first
difference when the period equals the step. -/
theorem periodic_of_periodic_increment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : ℝ → E} {P : ℝ}
    {d : ℝ} (hP : P ≠ 0) (hw : Continuous w)
    (hp : Periodic w P) (hi : Periodic (fun x ↦ w (x + d) - w x) d) : Periodic w d := by
  let v := PeriodicMap.ofContinuous (𝕜 := ℝ) hP w hw hp
  intro x
  have he (k : ℕ) : w (x + k • d) - w x = (k : ℝ) • (w (x + d) - w x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hi.nsmul k x
      rw [succ_nsmul, ← add_assoc, Nat.cast_succ, add_smul, one_smul, ← ih, ← hh]
      abel
  by_contra hn
  have hr := norm_sub_pos_iff.mpr hn
  obtain ⟨k, hk⟩ := exists_nat_gt ((‖v‖ + ‖v‖) / ‖w (x + d) - w x‖)
  have hbound : ‖w (x + k • d) - w x‖ ≤ ‖v‖ + ‖v‖ :=
    (norm_sub_le _ _).trans (add_le_add (v.norm_apply_le _) (v.norm_apply_le _))
  rw [he, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)] at hbound
  exact (not_lt.mpr hbound) ((div_lt_iff₀ hr).mp hk)

/-! A uniform second-order expansion of a smooth periodic curve. -/
theorem exists_periodic_cubic_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → E} {P : ℝ} (hP : P ≠ 0) (hw : ContDiff ℝ ∞ w) (hp : Function.Periodic w P) :
    ∃ C ≥ 0, ∀ x d, ‖w (x + d) - w x - d • deriv w x -
      (d ^ 2 / 2) • deriv (deriv w) x‖ ≤ C * ‖d‖ ^ 3 := by
  obtain ⟨C, hC, hc⟩ := exists_periodic_taylor_bound hP hw.deriv' (periodic_deriv hp)
  refine ⟨C, hC, fun x d ↦ ?_⟩
  refine norm_le_of_deriv_power (v := fun t ↦ deriv w (x + t) - deriv w x - t • deriv (deriv w) x)
    (g := fun t ↦ w (x + t) - w x - t • deriv w x - (t ^ 2 / 2) • deriv (deriv w) x)
    hC 2 (by simp) ?_ (fun t ↦ by simpa using hc x t) d
  intro t
  convert (hasDerivAt_linearRemainder hw x t).sub
    ((((hasDerivAt_id' t).pow 2).div_const 2).smul_const (deriv (deriv w) x)) using 1
  norm_num

/-! A uniform shift error for a regular periodic curve controls distance
to the group of all its periods. No primitive period is prescribed. -/

theorem exists_local_period_bound (hw : ContDiff ℝ ∞ w)
    {x : ℝ} (hx : deriv w x ≠ 0) (d : ℝ) :
    ∃ C ≥ 0, ∀ᶠ b in 𝓝 d, ∀ M : ℝ, (∀ y, ‖w (y + b) - w y‖ ≤ M) →
      ∃ a : ℝ, Periodic w a ∧ |b - a| ≤ C * M := by
  by_cases hd : Periodic w d
  · have ht : Tendsto (fun b ↦ (x + (b - d), x)) (𝓝 d) (𝓝 x ×ˢ pure x) := by
      apply Tendsto.prodMk _ (tendsto_pure.2 (Eventually.of_forall fun _ ↦ rfl))
      simpa using ((continuous_id.tendsto d).sub_const d).const_add x
    have hh := HasDerivAtFilter.isTheta_sub (hw.differentiable (by simp) x).hasDerivAt hx
    obtain ⟨C, hC, hc⟩ := (hh.2.comp_tendsto ht).exists_nonneg
    refine ⟨C, hC, ?_⟩
    filter_upwards [hc.bound] with b hb
    intro M hM
    refine ⟨d, hd, ?_⟩
    dsimp only [comp_apply] at hb
    rw [add_sub_cancel_left, ← add_sub_assoc, hd.sub_eq, Real.norm_eq_abs] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (hM x) hC)
  · unfold Periodic at hd
    push Not at hd
    obtain ⟨y, hy⟩ := hd
    have hr := norm_sub_pos_iff.mpr hy
    obtain ⟨n, hn⟩ := exists_nat_gt (|d| / ‖w (y + d) - w y‖)
    have hC := Nat.cast_nonneg (α := ℝ) n
    refine ⟨n, hC, ?_⟩
    have hc : Continuous (fun b ↦ (n : ℝ) * ‖w (y + b) - w y‖) := by
      have := hw.continuous
      fun_prop
    filter_upwards [continuous_abs.continuousAt.eventually_lt hc.continuousAt
      ((div_lt_iff₀ hr).mp hn)] with b hb
    intro M hM
    exact ⟨0, fun z ↦ by rw [add_zero], by
      rw [sub_zero]; exact hb.le.trans (mul_le_mul_of_nonneg_left (hM y) hC)⟩

theorem exists_period_bound (hP : 0 < P) (hw : ContDiff ℝ ∞ w) (hp : Periodic w P)
    {x : ℝ} (hx : deriv w x ≠ 0) :
    ∃ C ≥ 0, ∀ a b M : ℝ, (∀ y, ‖w (y + a) - w (y + b)‖ ≤ M) →
      ∃ d : ℝ, Periodic w d ∧ |a - (b + d)| ≤ C * M := by
  have hc : ∀ᶠ z : ℝ × ℝ in atTop ×ˢ 𝓝ˢ (Icc 0 P), ∀ M : ℝ,
      (∀ y, ‖w (y + z.2) - w y‖ ≤ M) → ∃ d, Periodic w d ∧ |z.2 - d| ≤ z.1 * M := by
    apply isCompact_Icc.mem_prod_nhdsSet_of_forall
    intro b _
    obtain ⟨C, _, h⟩ := exists_local_period_bound hw hx b
    filter_upwards [(eventually_ge_atTop C).prod_mk h] with z hz
    intro M hM
    obtain ⟨d, hd, he⟩ := hz.2 M hM
    exact ⟨d, hd, he.trans (mul_le_mul_of_nonneg_right hz.1 ((norm_nonneg _).trans (hM 0)))⟩
  obtain ⟨C, hC, h⟩ := ((eventually_ge_atTop 0).and hc.curry).exists
  refine ⟨C, hC, fun a b M hM ↦ ?_⟩
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico hP (a - b) 0
  rw [zero_add] at hk
  obtain ⟨d, hd, he⟩ := h.self_of_nhdsSet _ (Ico_subset_Icc_self hk) M (fun y ↦ by
    rw [← add_sub_assoc, (hp.zsmul k).sub_eq, show y + (a - b) = y - b + a by ring]
    simpa using hM (y - b))
  exact ⟨k • P + d, (hp.zsmul k).add_period hd, by rwa [← sub_sub, ← sub_sub]⟩
end

namespace PeriodicMap
/-! Bounded multiplication by a continuous periodic field of linear operators. -/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {P : ℝ} {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

def const (P : ℝ) (c : E) : PeriodicMap 𝕜 P E := ⟨BoundedContinuousFunction.const ℝ c, fun _ ↦ rfl⟩

@[simp] theorem const_apply (c : E) (t : ℝ) : const (𝕜 := 𝕜) P c t = c := rfl

def multiplicationValue (hP : P ≠ 0) (A : PeriodicMap 𝕜 P (E →L[𝕜] F))
    (u : PeriodicMap 𝕜 P E) : PeriodicMap 𝕜 P F :=
  ofContinuous hP (fun t ↦ A t (u t)) (A.continuous.clm_apply u.continuous)
    (fun t ↦ by dsimp only; rw [A.periodic t, u.periodic t])

theorem norm_multiplicationValue_le (hP : P ≠ 0) (A : PeriodicMap 𝕜 P (E →L[𝕜] F))
    (u : PeriodicMap 𝕜 P E) : ‖multiplicationValue hP A u‖ ≤ ‖A‖ * ‖u‖ := by
  apply (norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg u))).mpr
  intro t
  exact ((A t).le_opNorm (u t)).trans
    (mul_le_mul (A.norm_apply_le t) (u.norm_apply_le t) (norm_nonneg _) (norm_nonneg _))

def multiplication (hP : P ≠ 0) (A : PeriodicMap 𝕜 P (E →L[𝕜] F)) :
    PeriodicMap 𝕜 P E →L[𝕜] PeriodicMap 𝕜 P F :=
  ({ toFun := multiplicationValue hP A
     map_add' := fun u v ↦ by ext t; exact (A t).map_add (u t) (v t)
     map_smul' := fun c u ↦ by ext t; exact (A t).map_smul c (u t) } :
    PeriodicMap 𝕜 P E →ₗ[𝕜] PeriodicMap 𝕜 P F).mkContinuous ‖A‖
      (norm_multiplicationValue_le hP A)

@[simp] theorem multiplication_apply (hP : P ≠ 0) (A : PeriodicMap 𝕜 P (E →L[𝕜] F))
    (u : PeriodicMap 𝕜 P E) (t : ℝ) : multiplication hP A u t = A t (u t) := rfl
end PeriodicMap
namespace PeriodicMap
variable {P : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section
open Metric

/-! Compactness in the periodic supremum norm, obtained by restriction to one period. -/

section
variable {𝕜 : Type*} [NormedField 𝕜] {P : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

variable [CompleteSpace E] [ProperSpace E]

theorem isCompact_closure_of_bound_lipschitz (hP : 0 < P) (A : Set (PeriodicMap 𝕜 P E))
    (M : ℝ) (K : ℝ≥0) (hM : ∀ u ∈ A, ‖u‖ ≤ M) (hK : ∀ u ∈ A, LipschitzWith K u) :
    IsCompact (closure A) := by
  let f (u : PeriodicMap 𝕜 P E) : Icc (0 : ℝ) P →ᵇ E :=
    u.val.compContinuous ⟨Subtype.val, continuous_subtypeVal⟩
  rw [← image_id (s := A)]
  apply isCompact_closure_of_window f M K
  · exact fun u hu x ↦ (u.norm_apply_le x).trans (hM u hu)
  · exact fun u hu x y ↦ (hK u hu).dist_le_mul x.val y.val
  intro u v
  rw [dist_eq_norm]
  apply (norm_le dist_nonneg).mpr
  intro t
  obtain ⟨s, hs, he⟩ := (u - v).periodic.exists_mem_Ico hP t 0
  rw [zero_add] at hs
  rw [id_eq, id_eq, he, sub_apply, ← dist_eq_norm]
  exact BoundedContinuousFunction.dist_coe_le_dist (f := f u) (g := f v)
    ⟨s, Ico_subset_Icc_self hs⟩
end

/-! Compactness of the periodic differential inverses and their smoothing derivatives. -/
variable {𝕜 : Type*} [RCLike 𝕜] {P : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedSpace 𝕜 E]
variable [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] [ProperSpace E]

theorem isCompactOperator_firstInverse (hP : 0 < P) (a : ℝ) (ha : Real.exp (a * P) ≠ 1) :
    IsCompactOperator (firstInverse (𝕜 := 𝕜) (E := E) hP a ha) := by
  let Q := firstInverse (𝕜 := 𝕜) (E := E) hP a ha
  let C := ‖Q‖
  have hC : 0 ≤ C := norm_nonneg Q
  let K : ℝ≥0 := ⟨1 + |a| * C, by positivity⟩
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall Q.toLinearMap
    (by norm_num : (0 : ℝ) < 1)).mpr
  apply isCompact_closure_of_bound_lipschitz hP _ C K
  · rintro v ⟨u, hu, rfl⟩
    have hu' : ‖u‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hu
    exact (Q.le_opNorm u).trans ((mul_le_mul_of_nonneg_left hu' hC).trans_eq (mul_one C))
  · rintro v ⟨u, hu, rfl⟩
    have hu' : ‖u‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hu
    apply lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (hasDerivAt_firstInverse hP a ha u t).differentiableAt)
    intro t
    have hb := ((Q u).norm_apply_le t).trans ((Q.le_opNorm u).trans
      (mul_le_of_le_one_right hC hu'))
    have hh : ‖deriv (Q u) t‖ ≤ (K : ℝ) := by
      rw [(hasDerivAt_firstInverse hP a ha u t).deriv]
      apply (norm_sub_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add ((u.norm_apply_le t).trans hu') (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    exact_mod_cast hh

theorem isCompactOperator_secondInverse (hP : 0 < P) :
    IsCompactOperator (secondInverse (𝕜 := 𝕜) (E := E) hP) :=
  (isCompactOperator_firstInverse hP 1 (exp_period_ne_one hP)).comp_clm
    (firstInverse hP (-1) (exp_neg_period_ne_one hP))

theorem isCompactOperator_secondInverseDerivative (hP : 0 < P) :
    IsCompactOperator (secondInverseDerivative (𝕜 := 𝕜) (E := E) hP) :=
  (isCompactOperator_firstInverse hP (-1) (exp_neg_period_ne_one hP)).sub
    (isCompactOperator_secondInverse hP)
end
end PeriodicMap
end SpiralWave
