/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import Mathlib

/-! # The radial equations on an admissible interval

The variables are the amplitude, logarithmic radial derivative of the
amplitude and negative logarithmic radial derivative of the phase.
The interval can end at a first contact with either constraint.
-/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Set

structure RadialSegment (β L : ℝ) (F p w : ℝ → ℝ) (R : ℝ) : Prop where
  level : L ≤ 1
  amplitude : ContinuousOn F (Icc 0 R)
  slope : ContinuousOn p (Icc 0 R)
  twist : ContinuousOn w (Icc 0 R)
  zero : F 0 = 0
  pos : ∀ r ∈ Ioc 0 R, 0 < F r
  nonneg : ∀ r ∈ Ioc 0 R, 0 ≤ p r
  bound : ∀ r ∈ Ioc 0 R, F r ^ 2 ≤ L
  first : ∀ r ∈ Ioc 0 R, HasDerivAt F (p r / r) r
  radial : ∀ r ∈ Ioc 0 R, HasDerivAt p
    (F r * (1 + w r ^ 2 - r ^ 2 * (1 - F r ^ 2)) / r) r
  flux : ∀ r ∈ Ioc 0 R, HasDerivAt (fun s ↦ F s ^ 2 * w s)
    (β * r * F r ^ 2 * (L - F r ^ 2)) r

namespace RadialSegment

variable {β L R : ℝ} {F p w : ℝ → ℝ} (h : RadialSegment β L F p w R)
include h

theorem mono : MonotoneOn F (Icc 0 R) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) h.amplitude ?_ ?_ <;> rw [interior_Icc]
  · exact fun _ hr ↦ (h.first _ (Ioo_subset_Ioc_self hr)).differentiableAt.differentiableWithinAt
  intro r hr
  have hr' := Ioo_subset_Ioc_self hr
  rw [(h.first r hr').deriv]
  exact div_nonneg (h.nonneg r hr') hr.1.le

theorem le_one {r : ℝ} (hr : r ∈ Ioc 0 R) : F r ≤ 1 := by
  nlinarith [(h.bound _ hr).trans h.level]

theorem flux_value {r : ℝ} (hr : r ∈ Ioc 0 R) :
    ∃ s ∈ Ioo 0 r, F r ^ 2 * w r = β * s * F s ^ 2 * (L - F s ^ 2) * r := by
  have hsub : Icc 0 r ⊆ Icc 0 R := Icc_subset_Icc_right hr.2
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun s ↦ F s ^ 2 * w s)
    (fun s ↦ β * s * F s ^ 2 * (L - F s ^ 2)) hr.1
    (((h.amplitude.pow 2).mul h.twist).mono hsub)
    (fun s hs ↦ h.flux s ⟨hs.1, hs.2.le.trans hr.2⟩)
  simp only [h.zero, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at he
  exact ⟨s, hs, ((eq_div_iff hr.1.ne').mp he).symm⟩

theorem twist_nonneg (hb : 0 ≤ β) {r : ℝ} (hr : r ∈ Ioc 0 R) : 0 ≤ w r := by
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (h.pos _ hr))
  obtain ⟨s, hs, he⟩ := h.flux_value hr
  rw [he]
  have hs' := hs.1
  have hr' := hr.1
  have := sub_nonneg.mpr (h.bound s ⟨hs.1, hs.2.le.trans hr.2⟩)
  positivity

theorem twist_bound {r : ℝ} (hr : r ∈ Ioc 0 R) : |w r| ≤ |β| * r ^ 2 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (h.pos _ hr))
  obtain ⟨s, hs, he⟩ := h.flux_value hr
  have hs' : s ∈ Ioc 0 R := ⟨hs.1, hs.2.le.trans hr.2⟩
  have hd := sub_nonneg.mpr (h.bound _ hs')
  rw [← abs_of_nonneg (sq_nonneg (F r)), ← abs_mul, he]
  simp only [abs_mul, abs_of_pos hs.1, abs_of_pos hr.1, abs_of_nonneg hd, abs_pow, sq_abs]
  calc
    _ ≤ |β| * r * F r ^ 2 * 1 * r := by
      have := hs.1
      have := hr.1
      have := h.pos s hs'
      gcongr
      · exact hs.2.le
      · exact h.mono (Ioc_subset_Icc_self hs') (Ioc_subset_Icc_self hr) hs.2.le
      · linarith [sq_nonneg (F s), h.level]
    _ = _ := by ring

/-- Derivative of the numerator of the derivative of the amplitude ratio. -/
theorem ratio_numerator {r : ℝ} (hr : r ∈ Ioc 0 R) :
    HasDerivAt (fun s ↦ s * (p s - F s))
      (F r * (w r ^ 2 - r ^ 2 * (1 - F r ^ 2))) r := by
  apply ((hasDerivAt_id' r).fun_mul ((h.radial r hr).fun_sub (h.first r hr))).congr_deriv
  have := hr.1.ne'
  field_simp
  ring

theorem slope_bound {r : ℝ} (hr : r ∈ Ioc 0 R)
    (hc : ∀ s ∈ Ioc 0 r, w s ^ 2 ≤ s ^ 2 * (1 - F s ^ 2)) :
    p r ≤ F r := by
  have hm : AntitoneOn (fun s ↦ s * (p s - F s)) (Icc 0 r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      ((continuousOn_id.mul (h.slope.sub h.amplitude)).mono (Icc_subset_Icc_right hr.2))
      ?_ ?_ <;> rw [interior_Icc]
    · exact fun _ hs ↦ (h.ratio_numerator ⟨hs.1, hs.2.le.trans hr.2⟩).differentiableAt.differentiableWithinAt
    intro s hs
    have hs' : s ∈ Ioc 0 R := ⟨hs.1, hs.2.le.trans hr.2⟩
    rw [(h.ratio_numerator hs').deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (h.pos s hs').le (sub_nonpos.mpr (hc _ (Ioo_subset_Ioc_self hs)))
  have he := hm (left_mem_Icc.mpr hr.1.le) (right_mem_Icc.mpr hr.1.le) hr.1.le
  simp only [zero_mul] at he
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right he hr.1)

theorem twist_sq {r s : ℝ} (hr : r ∈ Ioc 0 R) (hs : s ∈ Ioc 0 r) :
    w s ^ 2 ≤ s ^ 2 * (β * r) ^ 2 := by
  have he : |w s| ≤ |s * (β * r)| := by
    rw [abs_mul, abs_mul, abs_of_pos hs.1, abs_of_pos hr.1]
    refine (h.twist_bound ⟨hs.1, hs.2.trans hr.2⟩).trans ?_
    rw [sq, ← mul_assoc, mul_comm |β| s, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)) hs.1.le
  simpa only [mul_pow] using sq_le_sq.mpr he

/-- A large amplitude deficit throughout the outer half of a disk
would force the radial slope to become negative. -/
theorem amplitude_deficit {r : ℝ} (hr : r ∈ Ioc 0 R) :
    r ^ 2 * (1 - F r ^ 2 - (β * r) ^ 2) ≤ 12 := by
  by_contra! hbig
  let d := 1 - F r ^ 2 - (β * r) ^ 2
  have hd : 0 < d := pos_of_mul_pos_right (lt_trans (by norm_num) hbig) (sq_nonneg r)
  have hl (s : ℝ) (hs : s ∈ Ioc 0 r) :
      s ^ 2 * d ≤ s ^ 2 * (1 - F s ^ 2) - w s ^ 2 := by
    have hs' : s ∈ Ioc 0 R := ⟨hs.1, hs.2.trans hr.2⟩
    have hF := h.mono (Ioc_subset_Icc_self hs') (Ioc_subset_Icc_self hr) hs.2
    unfold d
    linarith only [h.twist_sq hr hs, mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (h.pos s hs').le hF 2) (sq_nonneg s)]
  have h₂ : 0 < r / 2 := half_pos hr.1
  have h₂r : r / 2 < r := half_lt_self hr.1
  have h₂R : r / 2 ∈ Ioc 0 R := ⟨h₂, h₂r.le.trans hr.2⟩
  have hu := h.slope_bound h₂R (fun s hs ↦ sub_nonneg.mp
    ((mul_nonneg (sq_nonneg s) hd.le).trans (hl s ⟨hs.1, hs.2.trans h₂r.le⟩)))
  obtain ⟨s, ⟨hs, hsr⟩, he⟩ := exists_hasDerivAt_eq_slope p
    (fun s ↦ F s * (1 + w s ^ 2 - s ^ 2 * (1 - F s ^ 2)) / s) h₂r
    (h.slope.mono (Icc_subset_Icc h₂.le hr.2))
    (fun _ hs ↦ h.radial _ ⟨h₂.trans hs.1, hs.2.le.trans hr.2⟩)
  have hs₀ := h₂.trans hs
  have hsR : s ∈ Ioc 0 R := ⟨hs₀, hsr.le.trans hr.2⟩
  have hlarge : 3 < s ^ 2 * (1 - F s ^ 2) - w s ^ 2 := by
    calc
      3 < (r / 2) ^ 2 * d := by unfold d; linarith
      _ ≤ s ^ 2 * d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₂.le hs.le 2) hd.le
      _ ≤ _ := hl _ ⟨hs₀, hsr.le⟩
  have hneg : F s * (1 + w s ^ 2 - s ^ 2 * (1 - F s ^ 2)) < -2 * F s := by
    linarith only [mul_lt_mul_of_pos_right hlarge (h.pos _ hsR)]
  have hF := h.mono (Ioc_subset_Icc_self h₂R) (Ioc_subset_Icc_self hsR) hs.le
  rw [div_eq_div_iff hs₀.ne' (sub_pos.mpr h₂r).ne'] at he
  linarith only [he, mul_lt_mul_of_pos_right hneg (sub_pos.mpr h₂r),
    mul_le_mul_of_nonneg_left hu hs₀.le, mul_nonneg (h.nonneg r hr) hs₀.le,
    mul_le_mul_of_nonneg_left hF hs₀.le, mul_le_mul_of_nonneg_left hsr.le (h.pos _ hsR).le]

end RadialSegment
end SpiralWave.CGL
