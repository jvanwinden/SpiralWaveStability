/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Foundations.Complexification

@[expose] public noncomputable section

namespace SpiralWave
open Filter MeasureTheory Set
open scoped Topology

/-! Exponential decay absorbs any fixed polynomial factor. -/

theorem exists_polynomial_exponential_bound {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ C > 0, ∀ r ≥ 0, Real.exp (-a * r) * (1 + r) ^ k ≤ C := by
  refine ⟨Real.exp a * k.factorial / a ^ k, by positivity, fun r hr ↦ ?_⟩
  have hh := Real.pow_div_factorial_le_exp (a * (1 + r)) (by positivity) k
  rw [mul_pow, mul_add, mul_one, Real.exp_add] at hh
  rw [neg_mul, Real.exp_neg]
  field_simp at hh ⊢
  linarith

/-! An integral Gronwall estimate for continuous nonnegative functions. -/
theorem integral_gronwall {r : ℝ → ℝ} (hr : Continuous r) {A c T : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hr0 : ∀ t ∈ Icc 0 T, 0 ≤ r t)
    (hbound : ∀ t ∈ Icc 0 T, r t ≤ A + c * ∫ s in (0 : ℝ)..t, r s) :
    ∀ t ∈ Icc 0 T, r t ≤ A * Real.exp (c * t) := by
  let y : ℝ → ℝ := fun t ↦ A + c * ∫ s in (0 : ℝ)..t, r s
  have hy : ∀ t, HasDerivAt y (c * r t) t := fun t ↦
    (((hr.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul c).const_add A
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy t).continuousAt
  have hdiff : ∀ t ∈ Ico 0 T, ‖c * r t‖ ≤ c * ‖y t‖ + 0 := by
    intro t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (hr0 t ht')), add_zero]
    exact mul_le_mul_of_nonneg_left
      ((hbound t ht').trans (le_abs_self (y t))) hc
  have hinit : ‖y 0‖ ≤ A := by simp [y, Real.norm_eq_abs, abs_of_nonneg hA]
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hyc.continuousOn
    (fun t _ ↦ (hy t).hasDerivWithinAt) hinit hdiff
  intro t ht
  calc
    r t ≤ y t := hbound t ht
    _ ≤ ‖y t‖ := le_abs_self _
    _ ≤ A * Real.exp (c * t) := by simpa only [gronwallBound_ε0, sub_zero] using hgr t ht

/-! Balancing exponential spatial localization against outward transport and diffusive error. -/

/-- Use a spatial window of size P t and an exponential weight of order 1/t.
First choose the product η t large enough for transport, then make the
remaining errors small by taking t large. -/
theorem eventually_exists_exponential_weight {A B D c C η₀ ε : ℝ}
    (hc : 0 < c) (hη₀ : 0 < η₀) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∃ S : ℝ, ∃ η ∈ Set.Ioc 0 η₀,
      A * Real.exp ((2 * (η + 1) ^ 2 * D + B) * t - S) +
        C * (Real.exp (-(η * (c * t / 4))) + Real.exp (η * (S + 1)) / Real.sqrt t) ≤ ε := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at he
  obtain ⟨z, hz, hzε⟩ := ((eventually_gt_atTop 0).and (he.eventually (gt_mem_nhds hε))).exists
  let a := 4 * z / c
  let P (η : ℝ) := 2 * (η + 1) ^ 2 * D + B + 1
  have hsmall : Tendsto (fun t : ℝ ↦ a / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hw : Continuous (fun η : ℝ ↦ Real.exp (a * P η + η)) := by unfold P; fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ A * Real.exp (-t) +
      C * (Real.exp (-z) + Real.exp (a * P (a / t) + a / t) / Real.sqrt t))
      atTop (𝓝 (C * Real.exp (-z))) := by
    have hg := ((hw.tendsto _).comp hsmall).div_atTop Real.tendsto_sqrt_atTop
    simpa only [Function.comp_apply, mul_zero, add_zero, zero_add] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul A).add ((hg.const_add (Real.exp (-z))).const_mul C)
  filter_upwards [eventually_gt_atTop 0, hsmall.eventually (gt_mem_nhds hη₀),
    hlim.eventually (gt_mem_nhds hzε)] with t ht hη hbound
  let η := a / t
  refine ⟨P η * t, η, ⟨by unfold η a; positivity, hη.le⟩, ?_⟩
  have hprod : η * t = a := div_mul_cancel₀ _ ht.ne'
  have htransport : η * (c * t / 4) = z := by unfold η a; field_simp
  rw [show (2 * (η + 1) ^ 2 * D + B) * t - P η * t = -t by unfold P; ring,
    htransport, mul_add η, mul_one, mul_left_comm η, hprod, mul_comm _ a]
  exact hbound.le

/-! The inverse square-root time singularity is integrable at the endpoint. -/
theorem intervalIntegrable_inv_sqrt {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ ↦ 1 / Real.sqrt s) volume 0 t := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
    (r := -(1 / 2 : ℝ)) (by norm_num)
  apply hi.congr_ae
  rw [uIoc_of_le ht]
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  exact Filter.Eventually.of_forall fun s hs ↦ by
    simp only [Real.rpow_neg hs.1.le, Real.sqrt_eq_rpow, one_div]

theorem intervalIntegrable_inv_sqrt_sub {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ ↦ 1 / Real.sqrt (t - s)) volume 0 t := by
  simpa only [sub_zero, sub_self] using ((intervalIntegrable_inv_sqrt ht).comp_sub_left t).symm
end SpiralWave
