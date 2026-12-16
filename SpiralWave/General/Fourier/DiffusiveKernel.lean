/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Calculus.IntegralEstimates

@[expose] public noncomputable section

namespace SpiralWave
open Complex Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform Topology

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k l : ℕ} {u : ℝ^2 → E} {v : ℝ^2 → F}

/-- Vanishing of the Taylor coefficients of degrees strictly less than k. -/
def VanishesTo (k : ℕ) (u : ℝ^2 → E) : Prop :=
  ∀ j < k, ‖iteratedFDeriv ℝ j u 0‖ = 0

theorem VanishesTo.zero (u : ℝ^2 → E) : VanishesTo 0 u := fun _ h ↦ False.elim (by omega)

theorem VanishesTo.succ : VanishesTo (k + 1) u ↔ u 0 = 0 ∧ VanishesTo k (fderiv ℝ u) := by
  constructor
  · intro h
    exact ⟨by simpa only [norm_iteratedFDeriv_zero, norm_eq_zero] using h 0 (by omega),
      fun j hj ↦ (norm_iteratedFDeriv_fderiv).trans (h (j + 1) (by omega))⟩
  rintro ⟨h, hd⟩ (_ | j) hj
  · rw [norm_iteratedFDeriv_zero, h, norm_zero]
  · rw [← norm_iteratedFDeriv_fderiv, hd j (by omega)]

theorem VanishesTo.derivative (h : VanishesTo k u) : VanishesTo (k - 1) (fderiv ℝ u) :=
  fun j hj ↦ norm_iteratedFDeriv_fderiv.trans (h _ (by omega))

theorem VanishesTo.mul (hu : VanishesTo k u) (hv : VanishesTo l v)
    (du : ContDiff ℝ ∞ u) (dv : ContDiff ℝ ∞ v) (B : E →L[ℝ] F →L[ℝ] G) (hb : ‖B‖ ≤ 1) :
    VanishesTo (k + l) (fun x ↦ B (u x) (v x)) := by
  intro j hj
  apply le_antisymm _ (norm_nonneg _)
  apply (B.norm_iteratedFDeriv_le_of_bilinear_of_le_one du dv 0 (n := j) (by simp) hb).trans
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro i hi
  have := Finset.mem_range.mp hi
  by_cases hi : i < k
  · rw [hu i hi, mul_zero, zero_mul]
  · rw [hv (j - i) (by omega), mul_zero]

theorem VanishesTo.bound (h : VanishesTo k u) (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∃ C > 0, ∀ x, ‖u x‖ ≤ C * ‖x‖ ^ k := by
  induction k generalizing E with
  | zero =>
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hs.continuous
    exact ⟨|C| + 1, by positivity, fun x ↦ by
      rw [pow_zero, mul_one]
      exact (hC x).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩
  | succ k ih =>
    obtain ⟨h₀, hd⟩ := VanishesTo.succ.mp h
    obtain ⟨C, hC, hb⟩ := ih hd (hs.fderiv_right (by simp)) (hc.fderiv ℝ)
    refine ⟨C, hC, fun x ↦ ?_⟩
    have hh := (convex_closedBall (0 : ℝ^2) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun y _ ↦ hs.differentiable (by simp) y)
      (C := C * ‖x‖ ^ k) (fun y hy ↦ (hb y).trans (by
        rw [mem_closedBall, dist_zero_right] at hy
        gcongr))
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall.mpr (dist_zero_right x).le)
    simpa only [h₀, sub_zero, pow_succ, mul_assoc] using hh

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

def complexSmulRight : (ℝ^2 →L[ℝ] ℂ) →L[ℝ] X →L[ℝ] ℝ^2 →L[ℝ] X :=
  let B : (ℝ^2 →L[ℝ] ℂ) →ₗ[ℝ] X →ₗ[ℝ] ℝ^2 →L[ℝ] X :=
    { toFun := ContinuousLinearMap.smulRightₗ
      map_add' := by intros; ext; simp [add_smul]
      map_smul' := by intros; ext; simp [mul_smul] }
  B.mkContinuous₂ 1 fun L x ↦ by
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    change ‖L y • x‖ ≤ _
    rw [norm_smul, mul_right_comm ‖L‖]
    gcongr
    exact L.le_opNorm y

theorem vanishes_smulRight {φ : ℝ^2 → ℂ} {B : ℝ^2 → X}
    (hd : fderiv ℝ φ 0 = 0) (hφ : ContDiff ℝ ∞ φ) (hb : ContDiff ℝ ∞ B)
    (hv : VanishesTo k B) :
    VanishesTo (k + 1) (fun x ↦ (fderiv ℝ φ x).smulRight (B x)) := by
  rw [add_comm]
  have h : VanishesTo 1 (fderiv ℝ φ) := VanishesTo.succ.mpr ⟨hd, .zero _⟩
  apply h.mul hv (hφ.fderiv_right (by simp)) hb (complexSmulRight X)
  unfold complexSmulRight
  exact LinearMap.mkContinuous₂_norm_le _ zero_le_one _
end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {φ : ℝ^2 → ℂ} {B : ℝ^2 → E} {d q : ℝ} {k : ℕ}

theorem continuous_inverseFourier (hi : Integrable B) : Continuous (𝓕⁻ B) := by
  have hc : Continuous (𝓕 B) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  rw [show 𝓕⁻ B = fun x ↦ 𝓕 B (-x) from funext (Real.fourierInv_eq_fourier_neg B)]
  exact hc.comp continuous_neg

def cubicMajorant (x : ℝ^2) := ((1 + ‖x‖) ^ 3)⁻¹

theorem integrable_cubicMajorant : Integrable cubicMajorant := by
  have hh := integrable_one_add_norm (μ := (volume : Measure (ℝ^2))) (r := 3)
    (by norm_num [finrank_euclideanSpace_fin])
  simpa only [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖(_ : ℝ^2)‖), Real.rpow_ofNat] using! hh

theorem gaussian_power_bound (hd : 0 < d) (k : ℕ) :
    ∃ C > 0, ∀ x : ℝ^2, Real.exp (-d * ‖x‖ ^ 2) * ‖x‖ ^ k ≤ C * cubicMajorant x := by
  obtain ⟨C, hC, hc⟩ := exists_polynomial_exponential_bound hd (k + 3)
  refine ⟨Real.exp d * C, by positivity, fun x ↦ ?_⟩
  have he : Real.exp (-d * ‖x‖ ^ 2) ≤ Real.exp d * Real.exp (-d * ‖x‖) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg hd.le (sq_nonneg (‖x‖ - 1 / 2))]
  unfold cubicMajorant
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (hc ‖x‖ (norm_nonneg _)) (Real.exp_pos d).le
  rw [pow_add, ← mul_assoc, ← mul_assoc] at hh
  apply le_trans _ hh
  gcongr
  exact le_add_of_nonneg_left zero_le_one

/-- A compactly supported smooth amplitude and a centered diffusive exponent. -/
structure DiffusiveSymbol (φ : ℝ^2 → ℂ) (B : ℝ^2 → E) (d : ℝ) (k : ℕ) : Prop where
  positive : 0 < d
  smooth : ContDiff ℝ ∞ φ
  stationary : fderiv ℝ φ 0 = 0
  regular : ContDiff ℝ ∞ B
  compact : HasCompactSupport B
  decay : ∀ z ∈ tsupport B, (φ z).re ≤ -d * ‖z‖ ^ 2
  jets : VanishesTo k B

def damped (φ : ℝ^2 → ℂ) (B : ℝ^2 → E) (q : ℝ) (z : ℝ^2) :=
  exp (↑(q ^ 2) * φ z) • B z

namespace DiffusiveSymbol
theorem contDiff (h : DiffusiveSymbol φ B d k) (q : ℝ) : ContDiff ℝ ∞ (damped φ B q) :=
  (contDiff_const.mul h.smooth).cexp.smul h.regular

theorem integrable (h : DiffusiveSymbol φ B d k) (q : ℝ) : Integrable (damped φ B q) :=
  (h.contDiff q).continuous.integrable_of_hasCompactSupport h.compact.smul_left

theorem amplitude_bound (h : DiffusiveSymbol φ B d k) :
    ∃ C > 0, ∀ q ≥ 1, ∀ z, q ^ k * ‖damped φ B q z‖ ≤ C * cubicMajorant (q • z) := by
  obtain ⟨M, hM, hb⟩ := h.jets.bound h.regular h.compact
  obtain ⟨C, hC, hc⟩ := gaussian_power_bound h.positive k
  refine ⟨M * C, by positivity, fun q hq z ↦ ?_⟩
  have hq₀ := zero_lt_one.trans_le hq
  by_cases hz : z ∈ tsupport B
  · have he : ‖exp (↑(q ^ 2) * φ z)‖ ≤ Real.exp (-d * ‖q • z‖ ^ 2) := by
      rw [norm_exp, Real.exp_le_exp, show (↑(q ^ 2) * φ z).re = q ^ 2 * (φ z).re by
        simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero],
        norm_smul, Real.norm_of_nonneg hq₀.le,
        mul_pow, mul_left_comm (-d)]
      exact mul_le_mul_of_nonneg_left (h.decay z hz) (sq_nonneg _)
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hc (q • z)) hM.le)
    rw [damped, norm_smul]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul he (hb z) (norm_nonneg _)
      (Real.exp_pos _).le) (by positivity : 0 ≤ q ^ k)).trans_eq
    rw [norm_smul, Real.norm_of_nonneg hq₀.le, mul_pow]
    ring
  · rw [damped, image_eq_zero_of_notMem_tsupport hz, smul_zero, norm_zero, mul_zero]
    unfold cubicMajorant
    positivity

theorem kernel_bound (h : DiffusiveSymbol φ B d k) :
    ∃ C > 0, ∀ q ≥ 1, ∀ x, q ^ (k + 2) * ‖𝓕 (damped φ B q) x‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := h.amplitude_bound
  let I := ∫ z, cubicMajorant z
  refine ⟨C * (|I| + 1), by positivity, fun q hq x ↦ ?_⟩
  have hq₀ := zero_lt_one.trans_le hq
  have hi := (integrable_comp_smul_iff volume cubicMajorant hq₀.ne').mpr integrable_cubicMajorant
  have hh := integral_mono (((h.integrable q).norm).const_mul (q ^ k))
    (hi.const_mul C) (hb q hq)
  rw [integral_const_mul, integral_const_mul, Measure.integral_comp_smul_of_nonneg
    volume cubicMajorant q (hR := hq₀.le), finrank_euclideanSpace_fin, smul_eq_mul] at hh
  calc
    _ ≤ q ^ 2 * (q ^ k * ∫ z, ‖damped φ B q z‖) := by
      rw [pow_add, mul_comm (q ^ k), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.norm_fourier_le_integral_norm _ _) (by positivity)) (by positivity)
    _ ≤ q ^ 2 * (C * ((q ^ 2)⁻¹ * I)) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = C * I := by field_simp
    _ ≤ _ := by gcongr; exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)

theorem derivative (h : DiffusiveSymbol φ B d k) :
    DiffusiveSymbol φ (fderiv ℝ B) d (k - 1) :=
  ⟨h.positive, h.smooth, h.stationary, h.regular.fderiv_right (by simp), h.compact.fderiv ℝ,
    fun z hz ↦ h.decay z (tsupport_fderiv_subset ℝ hz), h.jets.derivative⟩

def phaseProduct (φ : ℝ^2 → ℂ) (B : ℝ^2 → E) (z : ℝ^2) := (fderiv ℝ φ z).smulRight (B z)

theorem product (h : DiffusiveSymbol φ B d k) :
    DiffusiveSymbol φ (phaseProduct φ B) d (k + 1) := by
  have ht : tsupport (phaseProduct φ B) ⊆ tsupport B := by
    apply closure_mono
    intro z hz
    exact fun he ↦ hz (by simp [phaseProduct, he])
  refine ⟨h.positive, h.smooth, h.stationary, ?_,
    h.compact.of_isClosed_subset (isClosed_tsupport _) ht,
    fun z hz ↦ h.decay z (ht hz), vanishes_smulRight E h.stationary h.smooth h.regular h.jets⟩
  exact ((complexSmulRight E).contDiff.comp (h.smooth.fderiv_right (by simp))).clm_apply h.regular

theorem derivative_damped (h : DiffusiveSymbol φ B d k) (q : ℝ) :
    fderiv ℝ (damped φ B q) =
      damped φ (fderiv ℝ B) q + (q ^ 2) • damped φ (phaseProduct φ B) q := by
  funext z
  let t : ℂ := ↑(q ^ 2)
  have he := ((h.smooth.differentiable (by simp) z).hasFDerivAt.const_smul t).cexp
  have hh := (he.smul (h.regular.differentiable (by simp) z).hasFDerivAt).fderiv
  refine hh.trans ?_
  ext y
  simp only [Pi.add_apply, Pi.smul_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, phaseProduct, damped, smul_eq_mul, t, ← coe_smul,
    smul_smul]
  ring_nf

theorem fourier_derivative_le (h : DiffusiveSymbol φ B d k) (q : ℝ) (x : ℝ^2) :
    ‖x‖ * ‖𝓕 (damped φ B q) x‖ ≤
      ‖𝓕 (damped φ (fderiv ℝ B) q) x‖ + q ^ 2 * ‖𝓕 (damped φ (phaseProduct φ B) q) x‖ := by
  have hd := h.derivative.integrable q
  have hp := h.product.integrable q
  have hi : Integrable (fderiv ℝ (damped φ B q)) := by
    rw [h.derivative_damped]
    exact hd.add (hp.smul (q ^ 2))
  have he : ‖𝓕 (fderiv ℝ (damped φ B q)) x‖ =
      (2 * Real.pi) * ‖x‖ * ‖𝓕 (damped φ B q) x‖ := by
    rw [Real.fourier_fderiv (h.integrable q) ((h.contDiff q).differentiable (by simp)) hi,
      VectorFourier.norm_fourierSMulRight, _root_.neg_apply, norm_neg, innerSL_apply_norm]
  have hsum : 𝓕 (fderiv ℝ (damped φ B q)) x =
      𝓕 (damped φ (fderiv ℝ B) q) x + (q ^ 2) • 𝓕 (damped φ (phaseProduct φ B) q) x := by
    rw [h.derivative_damped, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
    simp only [Pi.add_apply, Pi.smul_apply, Circle.smul_def, smul_add, smul_comm _ (q ^ 2)]
    rw [← integral_smul]
    exact integral_add ((Real.fourierIntegral_convergent_iff x).mpr hd)
      (((Real.fourierIntegral_convergent_iff x).mpr hp).smul (q ^ 2))
  apply le_trans (b := ‖𝓕 (fderiv ℝ (damped φ B q)) x‖)
  · rw [he]
    gcongr
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
  rw [hsum]
  apply (norm_add_le _ _).trans_eq
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg q)]

/-- Each integration by parts differentiates the amplitude, losing one
vanishing order, or differentiates the phase, gaining one order and a q². -/
theorem weighted_bound (h : DiffusiveSymbol φ B d k) (m : ℕ) :
    ∃ C > 0, ∀ q ≥ 1, ∀ x,
      q ^ (k + 2) * (1 + ‖x‖ / q) ^ m * ‖𝓕 (damped φ B q) x‖ ≤ C := by
  induction m generalizing E k with
  | zero => simpa only [pow_zero, mul_one] using h.kernel_bound
  | succ m ih =>
    obtain ⟨A, hA, ha⟩ := ih h
    obtain ⟨C, hC, hc⟩ := ih h.derivative
    obtain ⟨L, hL, hl⟩ := ih h.product
    refine ⟨A + (C + L), by positivity, fun q hq x ↦ ?_⟩
    have hq₀ := zero_lt_one.trans_le hq
    rw [pow_succ (1 + ‖x‖ / q), mul_add, mul_one, mul_add, add_mul]
    apply add_le_add (ha q hq x)
    rw [pow_succ q (k + 1), show q ^ (k + 1) * q * ((1 + ‖x‖ / q) ^ m * (‖x‖ / q)) =
      q ^ (k + 1) * (1 + ‖x‖ / q) ^ m * ‖x‖ by field_simp, mul_assoc]
    apply (mul_le_mul_of_nonneg_left (h.fourier_derivative_le q x) (by positivity)).trans
    rw [mul_add]
    apply add_le_add
    · have h₁ : q ^ (k + 1) ≤ q ^ (k - 1 + 2) := pow_le_pow_right₀ hq (by omega)
      apply le_trans _ (hc q hq x)
      gcongr
    · apply le_trans _ (hl q hq x)
      rw [pow_add q (k + 1) 2]
      exact le_of_eq (by ring)

theorem integral_bound (h : DiffusiveSymbol φ B d k) (m : ℕ) :
    ∃ C > 0, ∀ q ≥ 1, ∀ δ ∈ Icc 0 q⁻¹,
      let f := fun x ↦ (1 + δ * ‖x‖) ^ m * ‖𝓕⁻ (damped φ B q) x‖
      Integrable f ∧ (∫ x, f x) ≤ C / q ^ k := by
  obtain ⟨C, hC, hc⟩ := h.weighted_bound (m + 3)
  let I := ∫ z, cubicMajorant z
  refine ⟨C * (|I| + 1), by positivity, fun q hq δ hδ ↦ ?_⟩
  have hd := hδ.1
  have hq₀ := zero_lt_one.trans_le hq
  let f := fun x ↦ (1 + δ * ‖x‖) ^ m * ‖𝓕⁻ (damped φ B q) x‖
  have hf : Continuous f := by
    exact (continuous_const.add (continuous_const.mul continuous_norm)).pow _ |>.mul
      (continuous_inverseFourier (h.integrable q)).norm
  let g := fun x : ℝ^2 ↦ C / q ^ (k + 2) * cubicMajorant (q⁻¹ • x)
  have hg : Integrable g := ((integrable_comp_smul_iff volume cubicMajorant
    (inv_ne_zero hq₀.ne')).mpr integrable_cubicMajorant).const_mul _
  have hb (x) : f x ≤ g x := by
    unfold f g cubicMajorant
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ q⁻¹), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    calc
      _ ≤ (1 + q⁻¹ * ‖x‖) ^ m * ‖𝓕⁻ (damped φ B q) x‖ * (1 + q⁻¹ * ‖x‖) ^ 3 *
          q ^ (k + 2) := by gcongr; exact hδ.2
      _ = q ^ (k + 2) * (1 + ‖x‖ / q) ^ (m + 3) * ‖𝓕⁻ (damped φ B q) x‖ := by
        rw [div_eq_inv_mul, pow_add]
        ring
      _ ≤ C := by
        rw [Real.fourierInv_eq_fourier_neg]
        simpa only [norm_neg] using hc q hq (-x)
  have hi : Integrable f := hg.mono' hf.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (by unfold f; positivity : 0 ≤ f x)]
    exact hb x)
  refine ⟨hi, (integral_mono hi hg hb).trans ?_⟩
  unfold g
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume cubicMajorant q⁻¹
    (hR := by positivity), finrank_euclideanSpace_fin, smul_eq_mul, inv_pow, inv_inv]
  calc
    _ = C * I / q ^ k := by unfold I; rw [pow_add]; field_simp
    _ ≤ _ := by gcongr; exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
end DiffusiveSymbol
end SpiralWave
