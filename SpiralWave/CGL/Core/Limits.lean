/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Segment
public import SpiralWave.General.Calculus.MeanSlope

/-! # The amplitude and twist at infinity

Use the radial equation at mean value points where the radial Laplacian
is small. Monotonicity of the angular flux then determines the limit of
the phase gradient on the full ray.
-/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Filter Set
open scoped Topology

variable {b L : ℝ} {F p w : ℝ → ℝ} (h : ∀ R ≥ 0, RadialSegment b L F p w R)
include h

private theorem amplitude_converges :
    ∃ l > 0, l ^ 2 ≤ L ∧ Tendsto F atTop (𝓝 l) := by
  let G (r : ℝ) := F (max 1 r)
  have hp (r : ℝ) : 0 < max 1 r := zero_lt_one.trans_le (le_max_left _ _)
  have hm : Monotone G := by
    intro x y hxy
    have he := max_le_max_left (1 : ℝ) hxy
    exact (h _ (hp y).le).mono ⟨(hp x).le, he⟩ (right_mem_Icc.mpr (hp y).le) he
  have hb : BddAbove (range G) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (h _ (hp x).le).le_one (right_mem_Ioc.mpr (hp x))
  have ht : Tendsto F atTop (𝓝 (⨆ r, G r)) := by
    refine (tendsto_atTop_ciSup hm hb).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    simp [G, max_eq_right hr]
  refine ⟨_, ?_, ?_, ht⟩
  · exact ((h _ (hp 0).le).pos _ (right_mem_Ioc.mpr (hp 0))).trans_le (le_ciSup hb 0)
  exact le_of_tendsto (ht.pow 2) ((eventually_gt_atTop 0).mono
    fun r hr ↦ (h _ hr.le).bound _ (right_mem_Ioc.mpr hr))

private theorem twist_converges (hb : 0 ≤ b) {l : ℝ} (hl : 0 < l)
    (ht : Tendsto F atTop (𝓝 l)) :
    Tendsto (fun r ↦ w r / r) atTop (𝓝 (Real.sqrt (1 - l ^ 2))) := by
  obtain ⟨z, hz, hz'⟩ := exists_small_radial_laplacian
    (fun r hr ↦ (h _ hr.le).first _ (right_mem_Ioc.mpr hr))
    (fun r hr ↦ ((h _ hr.le).radial _ (right_mem_Ioc.mpr hr)).differentiableAt) ht
  have hzt : Tendsto z atTop atTop :=
    tendsto_atTop_mono' _ ((eventually_gt_atTop 0).mono fun r hr ↦ (hz r hr).1) tendsto_id
  have hf := ht.comp hzt
  have hw : Tendsto (fun r ↦ w (z r) / z r) atTop (𝓝 (Real.sqrt (1 - l ^ 2))) := by
    have hu := (((hz'.div hf hl.ne').add (tendsto_const_nhds.sub (hf.pow 2) (a := 1))).sub
      (hzt.inv_tendsto_atTop.pow 2))
    simp only [zero_div, zero_add, zero_pow (by decide : 2 ≠ 0), sub_zero] at hu
    apply hu.sqrt.congr'
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hr' := hr.trans_le (hz r hr).1
    have hs := h _ hr'.le
    have he := right_mem_Ioc.mpr hr'
    simp only [Pi.div_apply, Pi.inv_apply, Function.comp_apply, (hs.radial _ he).deriv]
    have hn := (hs.pos _ he).ne'
    have hne := hr'.ne'
    rw [← Real.sqrt_sq (div_nonneg (hs.twist_nonneg hb he) hr'.le)]
    congr 1
    field_simp
    ring
  have hm : MonotoneOn (fun s ↦ F s ^ 2 * w s) (Ioi 0) := by
    have hd (s : ℝ) (hs : 0 < s) := (h _ hs.le).flux s (right_mem_Ioc.mpr hs)
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun s hs ↦ (hd _ hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd _ (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ioi]
    intro s hs
    change 0 < s at hs
    rw [(hd s hs).deriv]
    have := sub_nonneg.mpr ((h _ hs.le).bound s (right_mem_Ioc.mpr hs))
    positivity
  have hQ := tendsto_ratio_of_monotone_numerator hm hz
    (show Tendsto (fun r ↦ F (z r) ^ 2 * w (z r) / z r) atTop
      (𝓝 (l ^ 2 * Real.sqrt (1 - l ^ 2))) by
        simpa only [mul_div_assoc] using! (hf.pow 2).mul hw)
  have hd := hQ.div (ht.pow 2) (pow_ne_zero _ hl.ne')
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hl.ne')] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hn := ((h _ hr.le).pos r (right_mem_Ioc.mpr hr)).ne'
  simp only [Pi.div_apply, mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hn)]

theorem radial_limits (hb : 0 ≤ b) :
    Tendsto F atTop (𝓝 (Real.sqrt L)) ∧
      Tendsto (fun r ↦ w r / r) atTop (𝓝 (Real.sqrt (1 - L))) := by
  obtain ⟨l, hl, hL, ht⟩ := amplitude_converges h
  have hw := twist_converges h hb hl ht
  have he : l ^ 2 = L := by
    rcases hb.eq_or_lt with h₀ | hp
    · have hzero : Real.sqrt (1 - l ^ 2) = 0 := by
        refine tendsto_nhds_unique hw (tendsto_const_nhds.congr' ?_)
        filter_upwards [eventually_gt_atTop 0] with r hr
        have hu := (h _ hr.le).twist_bound (right_mem_Ioc.mpr hr)
        simp only [← h₀, abs_zero, zero_mul, abs_nonpos_iff] at hu
        simp [hu]
      have h₁ := (h 0 le_rfl).level
      linarith [Real.sqrt_eq_zero'.mp hzero]
    have hd (r : ℝ) (hr : 0 < r) := (h _ hr.le).flux _ (right_mem_Ioc.mpr hr)
    have hQ : Tendsto (fun r ↦ F r ^ 2 * w r / r) atTop
        (𝓝 (l ^ 2 * Real.sqrt (1 - l ^ 2))) := by
      simpa only [mul_div_assoc] using! (ht.pow 2).mul hw
    have hq : Tendsto (fun r ↦ deriv (fun s ↦ F s ^ 2 * w s) r / r) atTop
        (𝓝 (b * l ^ 2 * (L - l ^ 2))) := by
      apply (((ht.pow 2).const_mul b).mul (tendsto_const_nhds.sub (ht.pow 2))).congr'
      filter_upwards [eventually_gt_atTop 0] with r hr
      rw [(hd r hr).deriv]
      have := hr.ne'
      field_simp
    have hz := zero_limit_deriv_div (fun r hr ↦ (hd r hr).differentiableAt) hQ hq
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))).symm
  rw [← he, Real.sqrt_sq hl.le]
  exact ⟨ht, hw⟩

end SpiralWave.CGL
