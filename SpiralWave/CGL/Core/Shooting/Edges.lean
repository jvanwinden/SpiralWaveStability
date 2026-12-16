/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Shooting.Tangency

/-! # The four sides of the shooting rectangle -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.RadialSegment
open Filter Set
open scoped Topology

variable {b L R : ℝ} {F p w : ℝ → ℝ} (h : RadialSegment b L F p w R)
include h

private theorem ratio_deriv {r : ℝ} (hr : r ∈ Ioc 0 R) :
    HasDerivAt (fun s ↦ F s / s) ((p r - F r) / r ^ 2) r := by
  apply ((h.first r hr).div (hasDerivAt_id' r) hr.1.ne').congr_deriv
  rw [div_mul_cancel₀ _ hr.1.ne', mul_one]

private theorem half_radius (hb : b ∈ Icc 0 (1 / 10 ^ 8)) (hL : 1 / 2 ≤ L)
    (hR : 0 < R) (he : L - F R ^ 2 = 0) :
    ∃ r ∈ Ioc 0 R, r ≤ 10 ∧ F r = 1 / 2 := by
  let t := min R 10
  have ht : t ∈ Ioc 0 R := ⟨lt_min hR (by norm_num), min_le_left _ _⟩
  have hF : 1 / 2 ≤ F t := by
    rcases min_choice R 10 with hx | hx
    · change t = R at hx
      rw [hx]
      nlinarith [h.pos R (right_mem_Ioc.mpr hR)]
    change t = 10 at hx
    have hu := h.amplitude_deficit ht
    rw [hx] at hu ⊢
    have hp := h.pos _ ht
    rw [hx] at hp
    nlinarith [pow_le_pow_left₀ hb.1 hb.2 2]
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc ht.1.le
    (h.amplitude.mono (Icc_subset_Icc_right ht.2)) (show 1 / 2 ∈ Icc (F 0) (F t) from
      ⟨by rw [h.zero]; norm_num, hF⟩)
  have hr₀ := hr.1.lt_of_ne (by rintro rfl; rw [h.zero] at hfr; norm_num at hfr)
  exact ⟨r, ⟨hr₀, hr.2.trans ht.2⟩, hr.2.trans (min_le_right _ _), hfr⟩

theorem left_edge (hb : b ∈ Icc 0 (1 / 10 ^ 8)) (hL : 1 / 2 ≤ L) (hR : 0 < R)
    (ha : Tendsto (fun r ↦ F r / r) (𝓝[>] 0) (𝓝 (1 / 1000))) : L - F R ^ 2 ≠ 0 := by
  intro he
  obtain ⟨r, hr, hr₁, hfr⟩ := h.half_radius hb hL hR he
  have hsub : Ioc 0 r ⊆ Ioc 0 R := Ioc_subset_Ioc_right hr.2
  have hc (s : ℝ) (hs : s ∈ Ioc 0 r) : w s ^ 2 ≤ s ^ 2 * (1 - F s ^ 2) := by
    have hF := h.mono (Ioc_subset_Icc_self (hsub hs)) (Ioc_subset_Icc_self hr) hs.2
    have hbr : b * r ≤ 1 / 10 ^ 8 * 10 :=
      mul_le_mul hb.2 hr₁ hr.1.le (by norm_num)
    have hpos := h.pos s (hsub hs)
    refine (h.twist_sq hr hs).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    nlinarith [pow_le_pow_left₀ (mul_nonneg hb.1 hr.1.le) hbr 2]
  have hm : AntitoneOn (fun s ↦ F s / s) (Ioc 0 r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      (fun s hs ↦ (h.ratio_deriv (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (h.ratio_deriv (hsub (interior_subset hs))).differentiableAt.differentiableWithinAt)
      ?_
    intro s hs
    have hs' := interior_subset hs
    rw [(h.ratio_deriv (hsub hs')).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (h.slope_bound (hsub hs') (fun _ hx ↦ hc _ ⟨hx.1, hx.2.trans hs'.2⟩)))
      (sq_nonneg _)
  have he' : F r / r ≤ 1 / 1000 := by
    apply ge_of_tendsto ha
    filter_upwards [Ioo_mem_nhdsGT hr.1] with s hs
    exact hm (Ioo_subset_Ioc_self hs) (right_mem_Ioc.mpr hr.1) hs.2.le
  rw [div_le_iff₀ hr.1] at he'
  linarith

private theorem ratio_lower {r : ℝ} (hr : r ∈ Ioc 0 R) : -1 / 3 ≤ (p r - F r) / r ^ 2 := by
  let H (s : ℝ) := s * (p s - F s) + s ^ 3 / 3
  have hd (s : ℝ) (hs : s ∈ Ioc 0 R) :
      HasDerivAt H (F s * (w s ^ 2 - s ^ 2 * (1 - F s ^ 2)) + s ^ 2) s := by
    apply ((h.ratio_numerator hs).fun_add (((hasDerivAt_id' s).fun_pow 3).div_const 3)).congr_deriv
    norm_num
  have hm : MonotoneOn H (Icc 0 R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((continuousOn_id.mul (h.slope.sub h.amplitude)).add
        ((continuousOn_id.pow 3).div_const 3)) ?_ ?_ <;> rw [interior_Icc]
    · exact fun _ hs ↦ (hd _ (Ioo_subset_Ioc_self hs)).differentiableAt.differentiableWithinAt
    intro s hs
    have hs' := Ioo_subset_Ioc_self hs
    rw [(hd s hs').deriv]
    have hF := h.pos s hs'
    linarith only [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr (h.le_one hs')),
      mul_nonneg hF.le (sq_nonneg (w s)), mul_nonneg hF.le (sq_nonneg (s * F s))]
  have he := hm (left_mem_Icc.mpr (hr.1.le.trans hr.2)) (Ioc_subset_Icc_self hr) hr.1.le
  simp only [H, zero_mul, zero_pow (by decide : 3 ≠ 0), zero_div, add_zero] at he
  rw [le_div_iff₀ (sq_pos_of_pos hr.1)]
  apply le_of_mul_le_mul_left _ hr.1
  linarith only [he]

theorem right_edge (hR : 0 < R)
    (ha : Tendsto (fun r ↦ F r / r) (𝓝[>] 0) (𝓝 3)) : p R ≠ 0 := by
  intro hp
  have hR' := right_mem_Ioc.mpr hR
  have h₁ : (1 : ℝ) ∈ Ioc 0 R := by
    refine ⟨zero_lt_one, ?_⟩
    nlinarith [h.acceleration_nonpos hR' hp, sq_nonneg (w R), sq_nonneg (R * F R)]
  let H (s : ℝ) := F s / s + s / 3
  have hd (s : ℝ) (hs : s ∈ Ioc 0 R) :
      HasDerivAt H ((p s - F s) / s ^ 2 + 1 / 3) s :=
    (h.ratio_deriv hs).fun_add ((hasDerivAt_id' s).div_const 3)
  have hm : MonotoneOn H (Ioc 0 R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hd s (interior_subset hs)).deriv]
    linarith [h.ratio_lower (interior_subset hs)]
  have he : 3 + (0 : ℝ) / 3 ≤ H 1 := by
    apply le_of_tendsto (ha.add ((tendsto_id.mono_left nhdsWithin_le_nhds).div_const 3))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    exact hm ⟨hs.1, hs.2.le.trans h₁.2⟩ h₁ hs.2.le
  unfold H at he
  rw [div_one] at he
  linarith [h.le_one h₁]

end SpiralWave.CGL.RadialSegment
