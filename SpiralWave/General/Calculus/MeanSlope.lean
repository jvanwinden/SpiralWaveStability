/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import Mathlib

/-! # Mean slopes near infinity

If a radial function tends to a limit, its radial Laplacian is small at
some point in each sufficiently distant interval of length three. A limit
obtained at these points can be extended to a full limit for a monotone
numerator divided by the radius.
-/

public section

namespace SpiralWave
open Filter Set
open scoped Topology

private theorem shift_ratio {u : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ᶠ r in atTop, u r ∈ Icc (r + a) (r + b)) :
    Tendsto (fun r ↦ u r / r) atTop (𝓝 1) := by
  have he (c : ℝ) : Tendsto (fun r ↦ (r + c) / r) atTop (𝓝 1) := by
    have hc : Tendsto (fun r : ℝ ↦ 1 + c / r) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hc
    exact hc.congr' ((eventually_gt_atTop 0).mono fun r hr ↦ by
      simp only [add_div, div_self hr.ne'])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (he a) (he b)
    ((hu.and (eventually_ge_atTop 0)).mono fun _ hr ↦ div_le_div_of_nonneg_right hr.1.1 hr.2)
    ((hu.and (eventually_ge_atTop 0)).mono fun _ hr ↦ div_le_div_of_nonneg_right hr.1.2 hr.2)

private theorem unit_mean {F p : ℝ → ℝ} {l : ℝ}
    (hf : ∀ r > 0, HasDerivAt F (p r / r) r) (ht : Tendsto F atTop (𝓝 l)) (a : ℝ) (ha : 0 ≤ a) :
    ∃ x : ℝ → ℝ, (∀ r > 0, x r ∈ Ioo (r + a) (r + (a + 1))) ∧
      Tendsto (fun r ↦ p (x r) / r) atTop (𝓝 0) := by
  have he (r : ℝ) (hr : 0 < r) := exists_hasDerivAt_eq_slope F (fun s ↦ p s / s)
    (show r + a < r + (a + 1) by linarith)
    (fun s hs ↦ (hf s (by linarith [hs.1])).continuousAt.continuousWithinAt)
    (fun s hs ↦ hf s (by linarith [hs.1]))
  choose! x hx he' using he
  refine ⟨x, hx, ?_⟩
  have hdiv := shift_ratio ((eventually_gt_atTop 0).mono fun r hr ↦ Ioo_subset_Icc_self (hx r hr))
  have hd := (ht.comp (tendsto_atTop_add_const_right atTop (a + 1) tendsto_id)).sub
    (ht.comp (tendsto_atTop_add_const_right atTop a tendsto_id))
  rw [sub_self] at hd
  apply (show Tendsto (fun r ↦ (F (r + (a + 1)) - F (r + a)) * (x r / r)) atTop (𝓝 0)
    by simpa only [zero_mul] using! hd.mul hdiv).congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  have h := he' r hr
  rw [show r + (a + 1) - (r + a) = 1 by ring, div_one] at h
  have hx₀ : 0 < x r := by linarith [(hx r hr).1]
  rw [← h, ← mul_div_assoc, div_mul_cancel₀ _ hx₀.ne']

theorem exists_small_radial_laplacian {F p : ℝ → ℝ} {l : ℝ}
    (hf : ∀ r > 0, HasDerivAt F (p r / r) r) (hp : ∀ r > 0, DifferentiableAt ℝ p r)
    (ht : Tendsto F atTop (𝓝 l)) :
    ∃ z : ℝ → ℝ, (∀ r > 0, z r ∈ Icc r (r + 3)) ∧
      Tendsto (fun r ↦ deriv p (z r) / z r) atTop (𝓝 0) := by
  obtain ⟨x, hx, hpx⟩ := unit_mean hf ht 0 le_rfl
  obtain ⟨y, hy, hpy⟩ := unit_mean hf ht 2 zero_le_two
  have h₁ (r : ℝ) (hr : 0 < r) : r < x r := by linarith [(hx r hr).1]
  have h₂ (r : ℝ) (hr : 0 < r) : 1 ≤ y r - x r := by linarith [(hx r hr).2, (hy r hr).1]
  have he (r : ℝ) (hr : 0 < r) := exists_deriv_eq_slope p
    (show x r < y r by linarith [h₂ r hr])
    (fun s hs ↦ (hp s ((hr.trans (h₁ r hr)).trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hp s ((hr.trans (h₁ r hr)).trans hs.1)).differentiableWithinAt)
  choose! z hz he' using he
  have hmem (r : ℝ) (hr : 0 < r) : z r ∈ Icc r (r + 3) :=
    ⟨((h₁ r hr).trans (hz r hr).1).le, by linarith [(hz r hr).2, (hy r hr).2]⟩
  refine ⟨z, hmem, (tendsto_zero_iff_abs_tendsto_zero _).mpr ?_⟩
  have hd := hpy.sub hpx
  rw [sub_zero] at hd
  have hda := hd.abs
  rw [abs_zero] at hda
  refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) ?_ hda
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hdz : r ≤ (y r - x r) * z r :=
    (hmem r hr).1.trans (le_mul_of_one_le_left (hr.le.trans (hmem r hr).1) (h₂ r hr))
  simp only [Function.comp_apply, he' r hr, div_div, ← sub_div, abs_div,
    abs_of_pos hr, abs_of_pos (hr.trans_le hdz)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hr hdz

theorem tendsto_ratio_of_monotone_numerator {Q z : ℝ → ℝ} {l : ℝ}
    (hm : MonotoneOn Q (Ioi 0)) (hz : ∀ r > 0, z r ∈ Icc r (r + 3))
    (ht : Tendsto (fun r ↦ Q (z r) / z r) atTop (𝓝 l)) :
    Tendsto (fun r ↦ Q r / r) atTop (𝓝 l) := by
  have h₁ : ∀ᶠ r in atTop, z r ∈ Icc (r + 0) (r + 3) :=
    (eventually_gt_atTop 0).mono fun r hr ↦ by simpa using hz r hr
  have h₂ : ∀ᶠ r in atTop, z (r + -3) ∈ Icc (r + -3) (r + 0) := by
    filter_upwards [eventually_gt_atTop 3] with r hr
    simpa using hz (r + -3) (by linarith)
  have he {u : ℝ → ℝ} {a b : ℝ} (hu : ∀ᶠ r in atTop, u r ∈ Icc (r + a) (r + b))
      (hs : Tendsto (fun r ↦ Q (u r) / u r) atTop (𝓝 l)) :
      Tendsto (fun r ↦ Q (u r) / r) atTop (𝓝 l) := by
    have h := hs.mul (shift_ratio hu)
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [hu, eventually_gt_atTop (-a)] with r hr hr'
    have hpos : 0 < u r := by linarith [hr.1]
    rw [← mul_div_assoc, div_mul_cancel₀ _ hpos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (he h₂ (ht.comp (tendsto_atTop_add_const_right atTop (-3) tendsto_id))) (he h₁ ht) ?_ ?_
  · filter_upwards [h₂, eventually_gt_atTop 3] with r hr hr'
    exact div_le_div_of_nonneg_right (hm (by change 0 < _; linarith [hr.1])
      (by change 0 < _; linarith) (by linarith [hr.2])) (by linarith)
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact div_le_div_of_nonneg_right (hm hr (hr.trans_le (hz r hr).1) (hz r hr).1) hr.le

/-- A function of at most linear asymptotic growth cannot have a
derivative with a nonzero linear leading term. -/
theorem zero_limit_deriv_div {f : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ r > 0, DifferentiableAt ℝ f r) (ht : Tendsto (fun r ↦ f r / r) atTop (𝓝 a))
    (hl : Tendsto (fun r ↦ deriv f r / r) atTop (𝓝 b)) : b = 0 := by
  have he (r : ℝ) (hr : 0 < r) := exists_deriv_eq_slope f (show r < 2 * r by linarith)
    (fun s hs ↦ (hd _ (hr.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd _ (hr.trans hs.1)).differentiableWithinAt)
  choose! z hz he' using he
  have hz' : Tendsto z atTop atTop :=
    tendsto_atTop_mono' _ ((eventually_gt_atTop 0).mono fun r hr ↦ (hz r hr).1.le) tendsto_id
  have h₂ : Tendsto (fun r : ℝ ↦ 2 * r) atTop atTop := tendsto_id.const_mul_atTop zero_lt_two
  have h := (((ht.comp h₂).const_mul 2).sub ht).div_atTop hz'
  refine tendsto_nhds_unique (hl.comp hz') (h.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [Function.comp_apply, he' r hr]
  congr 1
  have := hr.ne'
  field_simp
  ring

end SpiralWave
