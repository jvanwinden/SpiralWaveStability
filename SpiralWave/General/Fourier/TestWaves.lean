/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Fourier.IntervalReconstruction
public import SpiralWave.General.Spectral.JointSpectrum
public import SpiralWave.General.Periodic.PeriodicInversion

@[expose] public noncomputable section

namespace SpiralWave
open Complex Filter Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace BUC
variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedSpace ℂ E]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  {A B : BUC V E →L[ℂ] BUC V F} {m : ℕ} {a b δ : ℝ} {c d : V}

/-- Test an operator against polynomial growth about the expected source point.
Here δ is the inverse length scale and c is the displacement. -/
def Moment (A : BUC V E →L[ℂ] BUC V F) (m : ℕ) (δ : ℝ) (c : V) (C : ℝ) : Prop :=
  ∀ (x : V) (u : BUC V E) (r : ℝ), 0 ≤ r → (∀ y, ‖u y‖ ≤ r * (1 + δ * dist y (x - c)) ^ m) → ‖A u x‖ ≤ C * r

theorem Moment.mono (h : Moment A m δ c a) (hab : a ≤ b) : Moment A m δ c b :=
  fun x u r hr hu ↦ (h x u r hr hu).trans (mul_le_mul_of_nonneg_right hab hr)

theorem Moment.scale (h : Moment A m δ c a) {ε : ℝ} (hε : 0 ≤ ε) (he : ε ≤ δ) :
    Moment A m ε c a := by
  intro x u r hr hu
  exact h x u r hr fun y ↦ (hu y).trans (by gcongr)

theorem Moment.sub (h : Moment A m δ c a) (h' : Moment B m δ c b) :
    Moment (A - B) m δ c (a + b) := by
  intro x u r hr hu
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h x u r hr hu) (h' x u r hr hu))

theorem Moment.envelope (h : Moment A m δ d a) (hδ : 0 ≤ δ) {x : V} {u : BUC V E} {r : ℝ}
    (hr : 0 ≤ r) (hu : ∀ z, ‖u z‖ ≤ r * (1 + δ * dist z (x - (c + d))) ^ m) :
    ∀ y, ‖A u y‖ ≤ a * r * (1 + δ * dist y (x - c)) ^ m := by
  intro y
  rw [mul_assoc]
  apply h _ u _ (by positivity)
  intro z
  apply (hu z).trans
  rw [mul_assoc, ← mul_pow]
  have ht := dist_triangle z (y - d) (x - c - d)
  rw [dist_sub_right, sub_sub] at ht
  gcongr
  nlinarith [mul_le_mul_of_nonneg_left ht hδ,
    mul_nonneg (mul_nonneg hδ (dist_nonneg (x := y) (y := x - c)))
      (mul_nonneg hδ (dist_nonneg (x := z) (y := y - d)))]

theorem Moment.comp {B : BUC V G →L[ℂ] BUC V E} (h : Moment A m δ c a) (h' : Moment B m δ d b)
    (hδ : 0 ≤ δ) (hb : 0 ≤ b) : Moment (A.comp B) m δ (c + d) (a * b) := by
  intro x u r hr hu
  rw [mul_assoc]
  apply h _ (B u) _ (mul_nonneg hb hr)
  exact h'.envelope hδ hr hu

theorem Moment.recenter (h : Moment A m 1 c a) (d : V) :
    Moment A m 1 d (a * (1 + dist c d) ^ m) := by
  intro x u r hr hu
  rw [mul_assoc]
  apply h _ _ _ (by positivity)
  intro y
  apply (hu y).trans
  simp only [one_mul, mul_assoc]
  rw [mul_left_comm, ← mul_pow]
  have ht := dist_triangle y (x - c) (x - d)
  rw [dist_sub_left] at ht
  gcongr
  nlinarith [mul_nonneg (dist_nonneg (x := y) (y := x - c)) (dist_nonneg (x := c) (y := d))]

theorem Moment.pow {A : BUC V E →L[ℂ] BUC V E} (h : Moment A m 1 0 a) (ha : 0 ≤ a) (j : ℕ) :
    Moment (A ^ j) m 1 0 (a ^ j) := by
  induction j with
  | zero =>
    intro x u r _ hu
    simpa using hu x
  | succ j ih =>
    rw [pow_succ, pow_succ]
    simpa only [zero_add] using! ih.comp h zero_le_one ha

theorem Moment.norm_le (h : Moment A m 0 c a) (ha : 0 ≤ a) : ‖A‖ ≤ a := by
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro u
  apply (BUC.norm_le (by positivity)).mpr
  exact fun x ↦ h x u _ (norm_nonneg _) fun y ↦ by simpa using u.norm_apply_le y

theorem moment_one (m : ℕ) : Moment (1 : BUC V E →L[ℂ] BUC V E) m 1 0 1 := by
  intro x u r _ hu
  simpa using hu x

theorem Moment.preserves [ProperSpace V] (h : Moment A 1 1 0 a) (ha : 0 < a) :
    ∀ u v, LocalLimit u v → ∀ x, Tendsto (fun j ↦ A (u j) x) atTop (𝓝 (A v x)) := by
  intro u v hu x
  obtain ⟨M, hM⟩ := hu.1
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r := ε / 2 / a
  have hr : 0 < r := by unfold r; positivity
  let R := (M + ‖v‖) / r
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (hu.2 _ (isCompact_closedBall x R)) r hr] with j hj
  rw [dist_eq_norm, ← sub_apply, ← map_sub]
  apply lt_of_le_of_lt (h x _ r hr.le ?_)
  · unfold r
    rw [mul_div_cancel₀ _ ha.ne']
    exact half_lt_self hε
  intro y
  simp only [sub_zero, one_mul, pow_one]
  rcases le_or_gt (dist y x) R with hy | hy
  · have hh := hj y (mem_closedBall.mpr hy)
    rw [dist_comm, dist_eq_norm] at hh
    exact hh.le.trans (le_mul_of_one_le_right hr.le (le_add_of_nonneg_right dist_nonneg))
  apply ((u j - v).norm_apply_le y).trans
  apply (norm_sub_le _ _).trans
  have he := (div_lt_iff₀ hr).mp hy
  nlinarith [hM j]

/-- At sufficiently large length scales a small operator with one extra
moment stays small on polynomial growth envelopes. -/
theorem Moment.contracts (h : Moment A (m + 1) 1 c a) (ha : 0 < a)
    {L : ℝ} (hL : 0 < L) (hs : ‖A‖ * (2 ^ m * L) ≤ 1 / 4) :
    ∃ ε > 0, ∀ δ ∈ Icc 0 ε, Moment A m δ c (1 / (2 * L)) := by
  let R := 8 * a * L
  have hR : 0 < R := by unfold R; positivity
  refine ⟨(R + 1)⁻¹, by positivity, fun δ hδ x u r hr hu ↦ ?_⟩
  have hd := hδ.1
  have hd' : δ ≤ 1 := hδ.2.trans (inv_le_one_of_one_le₀ (by linarith))
  let v := ballCutoff (x - c) R u
  have hv : ‖v‖ ≤ r * 2 ^ m := by
    apply (BUC.norm_le (by positivity)).mpr
    intro y
    rcases le_or_gt (R + 1) (dist y (x - c)) with hy | hy
    · rw [show v y = 0 from ballCutoff_eq_zero _ _ _ hy, norm_zero]
      positivity
    apply (norm_ballCutoff_apply_le _ _ _ _).trans ((hu y).trans ?_)
    have he := (le_div_iff₀ (by positivity : 0 < R + 1)).mp
      (hδ.2.trans_eq (one_div _).symm)
    gcongr
    nlinarith
  have hw : ‖A (u - v) x‖ ≤ a * (2 * r / R) := by
    apply h _ _ _ (by positivity)
    intro y
    simp only [one_mul, pow_succ]
    rcases le_or_gt (dist y (x - c)) R with hy | hy
    · rw [sub_apply, show v y = u y from ballCutoff_eq_self _ _ _ hy, sub_self, norm_zero]
      positivity
    rw [sub_apply]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hu y) ((norm_ballCutoff_apply_le _ _ _ _).trans (hu y))).trans
    rw [← two_mul, ← mul_assoc, mul_comm ((1 + _) ^ m) _, ← mul_assoc]
    gcongr ?_ * (1 + ?_) ^ m
    · rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hR).mpr (by gcongr; linarith)
    · exact mul_le_of_le_one_left dist_nonneg hd'
  have hv' : ‖A v x‖ ≤ r / (4 * L) := by
    apply ((A v).norm_apply_le x).trans ((A.le_opNorm v).trans ?_)
    apply (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hs hr]
  have he : a * (2 * r / R) = r / (4 * L) := by unfold R; field_simp; ring
  rw [he, map_sub, sub_apply] at hw
  apply (norm_le_norm_sub_add _ (A v x)).trans
  exact (add_le_add hw hv').trans_eq (by ring)

theorem moment_translate (m : ℕ) (d : V) :
    Moment (BUC.shift (E := E) d) m 1 (-d) 1 := by
  intro x u r _ hu
  simpa using hu (x + d)
end BUC

/-- Frequency in radians per unit length. -/
def carrier (p x : ℝ^2) := exp (I * (⟪p, x⟫ : ℝ))

theorem contDiff_carrier (p : ℝ^2) {n : ℕ∞ω} : ContDiff ℝ n (carrier p) := by
  let B : ℝ^2 →L[ℝ] ℂ := I • (ofRealCLM.comp (innerSL ℝ p))
  exact B.contDiff.cexp

theorem carrier_apply (p x : ℝ^2) : carrier p x = exp (I * ↑(p 0 * x 0 + p 1 * x 1)) := by
  simp [carrier, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

@[simp] theorem norm_carrier (p x : ℝ^2) : ‖carrier p x‖ = 1 := by
  simp [carrier, Complex.norm_exp]

theorem carrier_add (p x y : ℝ^2) : carrier p (x + y) = carrier p x * carrier p y := by
  rw [carrier, inner_add_right, ofReal_add, mul_add, exp_add]
  rfl

namespace BUC
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def spatialAverage (a : ℝ^2) (u : BUC (ℝ^2) E) (ξ : ℝ) :=
  modeAverage (fun s : ℝ ↦ shift (s • a) u) (I * ξ)

theorem shift_spatialAverage (a : ℝ^2) (u : BUC (ℝ^2) E) (ξ : ℝ) (b : ℝ^2) {c : ℂ}
    (hb : shift b u = c • u) :
    shift b (spatialAverage a u ξ) = c • spatialAverage a u ξ := by
  have hc : Continuous (fun t : ℝ ↦ shift (t • a) u) :=
    (continuous_translate u).comp (continuous_id.smul continuous_const)
  unfold spatialAverage
  rw [modeAverage_map _ hc, ← modeAverage_smul]
  congr 1
  funext t
  rw [shift_comm, hb, map_smul]

theorem shift_spatialAverage_same {a : ℝ^2} {ξ : ℝ} {u : BUC (ℝ^2) E}
    (hu : shift a u = exp (I * ξ) • u) (s : ℝ) :
    shift (s • a) (spatialAverage a u ξ) = exp (I * ξ * s) • spatialAverage a u ξ := by
  let μ := I * ξ
  let P (s : ℝ) := shift (E := E) (s • a)
  have hc : Continuous (fun t ↦ P t u) :=
    (continuous_translate u).comp (continuous_id.smul continuous_const)
  have hP (r t : ℝ) (v : BUC (ℝ^2) E) : P r (P t v) = P (r + t) v := by
    change translate _ (translate _ v) = translate _ v
    rw [translate_add, add_smul]
  let v := modeAverage (fun t ↦ P t u) μ
  have hpos (t : ℝ) (ht : 0 ≤ t) : P t v = exp (μ * t) • v := by
    apply modeAverage_orbit hc (fun r t _ _ ↦ hP r t u) _ ht
    unfold P
    rw [one_smul, hu]
  rcases le_total 0 s with hs | hs
  · exact hpos _ hs
  have hh := congrArg (P s) (hpos (-s) (neg_nonneg.mpr hs))
  rw [map_smul, hP, add_neg_cancel, ofReal_neg, mul_neg, exp_neg] at hh
  have he₀ : P 0 v = v := by
    change translate _ v = v
    rw [zero_smul, translate_zero]
  rw [he₀] at hh
  exact (eq_inv_smul_iff₀ (exp_ne_zero _)).mp hh |>.symm

theorem exists_spatialAverage {T : BUC (ℝ^2) E →L[ℂ] F} {u : BUC (ℝ^2) E}
    (ht : T u ≠ 0) {a : ℝ^2} {ξ : ℝ} (hu : shift a u = exp (I * ξ) • u) :
    ∃ (ζ : ℝ), exp (I * ζ) = exp (I * ξ) ∧ T (spatialAverage a u ζ) ≠ 0 ∧
      ∀ s : ℝ, shift (s • a) (spatialAverage a u ζ) =
        exp (I * ζ * s) • spatialAverage a u ζ := by
  let P (s : ℝ) := shift (E := E) (s • a)
  have hc : Continuous (fun t ↦ P t u) :=
    (continuous_translate u).comp (continuous_id.smul continuous_const)
  have hn : T (P 1 u) ≠ 0 := by
    unfold P
    rw [one_smul, hu, map_smul]
    exact smul_ne_zero (exp_ne_zero _) ht
  obtain ⟨μ, hμ, hre, hv⟩ := exists_modeAverage_ne_zero (T.continuous.comp hc) hn (I * ξ)
  have he : I * μ.im = μ := by apply Complex.ext <;> simp [hre]
  refine ⟨μ.im, by rw [he, hμ], ?_, shift_spatialAverage_same (by rw [hu, he, hμ])⟩
  rw [spatialAverage, he, modeAverage_map T hc]
  exact hv
end BUC

open BUC

def foldPlane (r : ℝ) (x : ℝ^2) : ℝ^2 :=
  WithLp.toLp 2 fun i ↦ r * Real.arcsin (Real.sin (x i / r))

theorem uniformContinuous_foldPlane (r : ℝ) : UniformContinuous (foldPlane r) := by
  let f := PeriodicMap.ofContinuous (𝕜 := ℝ) Real.two_pi_pos.ne'
    (fun s ↦ Real.arcsin (Real.sin s)) (by fun_prop) (fun s ↦ by simp [Real.sin_add_two_pi])
  apply (PiLp.uniformContinuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
  rw [uniformContinuous_pi]
  intro i
  have hc := (r⁻¹ • (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ)).uniformContinuous
  simpa only [div_eq_inv_mul] using!
    ((f.uniformContinuous Real.two_pi_pos).comp hc).const_smul r

theorem foldPlane_period (r : ℝ) (hr : 0 < r) (x : ℝ^2) (i : Fin 2) :
    foldPlane r (x + (2 * Real.pi * r) • EuclideanSpace.basisFun (Fin 2) ℝ i) = foldPlane r x := by
  ext j
  by_cases he : j = i
  · subst j
    simp [foldPlane, EuclideanSpace.basisFun_apply, add_div, mul_div_cancel_right₀ _ hr.ne',
      Real.sin_add_two_pi]
  simp [foldPlane, EuclideanSpace.basisFun_apply, he]

theorem foldPlane_eq {r : ℝ} (hr : 0 < r) {x : ℝ^2} (hx : ‖x‖ ≤ r) : foldPlane r x = x := by
  ext i
  have hh : |x i / r| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos hr]
    exact ((div_le_one hr).mpr ((PiLp.norm_apply_le x i).trans hx)).trans
      (by linarith [Real.pi_gt_three])
  change r * Real.arcsin (Real.sin (x i / r)) = _
  rw [Real.arcsin_sin' (abs_le.mp hh), mul_div_cancel₀ _ hr.ne']

theorem character_of_shifts {a b ξ ζ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {u : BUC (ℝ^2) ℂ}
    (hx : ∀ s : ℝ, shift (s • (a • EuclideanSpace.basisFun (Fin 2) ℝ 0)) u =
      exp (I * ξ * s) • u)
    (hy : ∀ s : ℝ, shift (s • (b • EuclideanSpace.basisFun (Fin 2) ℝ 1)) u =
      exp (I * ζ * s) • u) (x : ℝ^2) :
    u x = carrier !₂[ξ / a, ζ / b] x * u 0 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have he : x = 0 + (x 1 / b) • (b • e 1) + (x 0 / a) • (a • e 0) := by
    ext i
    fin_cases i <;> simp [e, EuclideanSpace.basisFun_apply, div_mul_cancel₀ _ ha,
      div_mul_cancel₀ _ hb]
  conv_lhs => rw [he]
  rw [← shift_apply, hx, complex_smul_apply, ← shift_apply, hy, complex_smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← exp_add, carrier_apply]
  congr 2
  simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Test a localized linear map on characters. On a large box we can first
fold the datum into a periodic one, then project one direction at a time. -/
theorem eq_zero_of_characters {T : BUC (ℝ^2) ℂ →L[ℂ] BUC (ℝ^2) E}
    {C : ℝ} (hC : 0 < C) (ht : Moment T 1 1 0 C)
    (h : ∀ p c (u : BUC (ℝ^2) ℂ), (∀ x, u x = carrier p x * c) → T u = 0) : T = 0 := by
  have hper (r : ℝ) (hr : 0 < r) (u : BUC (ℝ^2) ℂ)
      (hu : ∀ i, shift (r • EuclideanSpace.basisFun (Fin 2) ℝ i) u = u) : T u = 0 := by
    by_contra hn
    obtain ⟨ξ, _, hv, hx⟩ := exists_spatialAverage hn (a := r • EuclideanSpace.basisFun (Fin 2) ℝ 0)
      (ξ := 0) (by rw [hu]; simp)
    have he := shift_spatialAverage (r • EuclideanSpace.basisFun (Fin 2) ℝ 0)
      u ξ _ ((hu 1).trans (one_smul ℂ u).symm)
    obtain ⟨ζ, _, hw, hy⟩ := exists_spatialAverage hv
      (a := r • EuclideanSpace.basisFun (Fin 2) ℝ 1) (ξ := 0) (by
      simpa only [one_smul, ofReal_zero, mul_zero, exp_zero] using he)
    exact hw (h _ _ _ (character_of_shifts hr.ne' hr.ne'
      (fun s ↦ shift_spatialAverage _ _ _ _ (hx s)) hy))
  apply ContinuousLinearMap.ext
  intro u
  let r (j : ℕ) := (j : ℝ) + 1
  have hr (j) : 0 < r j := by unfold r; positivity
  let v (j) := precomp (foldPlane (r j)) (uniformContinuous_foldPlane _) u
  have hv (j) : T (v j) = 0 := by
    apply hper _ (mul_pos Real.two_pi_pos (hr j))
    intro i
    apply BUC.ext
    intro x
    exact congrArg u (foldPlane_period _ (hr _) x i)
  have hc : LocalLimit v u := by
    refine ⟨⟨‖u‖, fun j ↦ (BUC.norm_le (norm_nonneg _)).mpr fun x ↦ u.norm_apply_le _⟩,
      fun K hK ↦ ?_⟩
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (s := K))
    obtain ⟨N, hN⟩ := exists_nat_gt R
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [eventually_ge_atTop N] with j hj
    intro x hx
    have hh : ‖x‖ ≤ r j :=
      (hR x hx).trans (hN.le.trans ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one)))
    change dist (u x) (u (foldPlane (r j) x)) < ε
    rwa [foldPlane_eq (hr _) hh, dist_self]
  apply BUC.ext
  intro x
  have hh := ht.preserves hC _ _ hc x
  simp only [hv] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds
end SpiralWave
