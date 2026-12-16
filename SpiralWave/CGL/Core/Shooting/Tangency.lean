/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Segment
public import SpiralWave.CGL.Core.Shooting.Contact

/-! # Separation of tangencies and simultaneous contacts -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.RadialSegment
open Filter Set
open scoped Topology

variable {b L R : ℝ} {F p w : ℝ → ℝ} (h : RadialSegment b L F p w R)
include h

theorem acceleration_nonpos {s : ℝ} (hs : s ∈ Ioc 0 R) (hp : p s = 0) :
    1 + w s ^ 2 ≤ s ^ 2 * (1 - F s ^ 2) := by
  have he := nonpos_at_left_contact hs.1
    (fun r hr ↦ h.nonneg r ⟨hr.1, hr.2.le.trans hs.2⟩) hp (h.radial s hs)
  rw [div_le_iff₀ hs.1, zero_mul] at he
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right he (h.pos s hs))

private theorem twist_deriv_at_contact {s : ℝ} (hs : s ∈ Ioc 0 R) (hp : p s = 0) :
    HasDerivAt w (b * s * (L - F s ^ 2)) s := by
  have hf := h.first s hs
  rw [hp, zero_div] at hf
  have hne := (h.pos s hs).ne'
  have hd := (h.flux s hs).div (hf.fun_pow 2) (pow_ne_zero _ hne)
  have he : w =ᶠ[𝓝 s] (fun r ↦ F r ^ 2 * w r / F r ^ 2) := by
    filter_upwards [hf.continuousAt.eventually_ne hne] with r hr
    exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 hr)).symm
  apply HasDerivAt.congr_of_eventuallyEq _ he
  apply hd.congr_deriv
  field_simp
  ring

theorem tangency_condition {s : ℝ} (hs : s ∈ Ioc 0 R) (hp : p s = 0)
    (ht : 1 + w s ^ 2 = s ^ 2 * (1 - F s ^ 2)) :
    1 - F s ^ 2 ≤ b * (L - F s ^ 2) * w s := by
  have hf := h.first s hs
  rw [hp, zero_div] at hf
  have hd := (((h.twist_deriv_at_contact hs hp).fun_pow 2).const_add 1).fun_sub
    (((hasDerivAt_id' s).fun_pow 2).fun_mul ((hf.fun_pow 2).const_sub 1))
  have hg (r : ℝ) (hr : r ∈ Ioo 0 s) (hpos : 0 < 1 + w r ^ 2 - r ^ 2 * (1 - F r ^ 2)) :
      0 < deriv p r := by
    have hr' : r ∈ Ioc 0 R := ⟨hr.1, hr.2.le.trans hs.2⟩
    rw [(h.radial r hr').deriv]
    exact div_pos (mul_pos (h.pos r hr') hpos) hr.1
  have he := nonneg_at_tangency hs.1 (fun _ hr ↦ h.nonneg _ ⟨hr.1, hr.2.le.trans hs.2⟩) hp
    (h.slope.mono (Icc_subset_Icc_right hs.2)) hg (sub_eq_zero.mpr ht) hd
  apply le_of_mul_le_mul_left _ hs.1
  norm_num at he
  linarith only [he]

/-- At a double zero the amplitude is already close to one and has
not yet reached its prescribed far-field value. -/
theorem tangency_bounds (hb : b ∈ Icc 0 (1 / 10 ^ 8)) {s : ℝ}
    (hs : s ∈ Ioc 0 R) (hp : p s = 0) (ht : 1 + w s ^ 2 = s ^ 2 * (1 - F s ^ 2)) :
    99 / 100 ≤ F s ^ 2 ∧ F s ^ 2 < L := by
  have hd := h.tangency_condition hs hp ht
  have hw := h.twist_nonneg hb.1 hs
  have hpos : 0 < 1 - F s ^ 2 :=
    pos_of_mul_pos_right (by rw [← ht]; positivity) (sq_nonneg s)
  have hL : F s ^ 2 < L :=
    sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_left (hpos.trans_le hd) hw) hb.1)
  have hs₁ : 100 ≤ s := by
    by_contra! hsmall
    have hw' : w s ≤ s := by
      apply le_of_sq_le_sq _ hs.1.le
      linarith only [ht, mul_nonneg (sq_nonneg s) (sq_nonneg (F s))]
    have htw : b * (L - F s ^ 2) * w s ≤ 1 / 10 ^ 8 * 1 * 100 := by
      have := sub_pos.mpr hL
      gcongr
      · exact hb.2
      · linarith only [h.level, sq_nonneg (F s)]
      · exact hw'.trans hsmall.le
    have hs₂ : s ^ 2 ≤ 100 ^ 2 := pow_le_pow_left₀ hs.1.le hsmall.le 2
    linarith only [ht, sq_nonneg (w s), mul_le_mul hs₂ (hd.trans htw) hpos.le (by norm_num)]
  have h₁ : (100 : ℝ) ∈ Ioc 0 R := ⟨by norm_num, hs₁.trans hs.2⟩
  have hF := h.mono (Ioc_subset_Icc_self h₁) (Ioc_subset_Icc_self hs) hs₁
  refine ⟨le_trans ?_ (pow_le_pow_left₀ (h.pos _ h₁).le hF 2), hL⟩
  linarith only [h.amplitude_deficit h₁, pow_le_pow_left₀ hb.1 hb.2 2]

theorem no_return (hb : b ∈ Icc 0 (1 / 10 ^ 8)) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t ≤ R) (hp : p s = 0)
    (hd : 1 + w s ^ 2 = s ^ 2 * (1 - F s ^ 2)) : p t ≠ 0 := by
  intro hpt
  have hs' : s ∈ Ioc 0 R := ⟨hs, hst.le.trans ht⟩
  have ht' : t ∈ Ioc 0 R := ⟨hs.trans hst, ht⟩
  obtain ⟨ha, ha'⟩ := h.tangency_bounds hb hs' hp hd
  have hsub : Icc s t ⊆ Ioc 0 R := fun _ hr ↦ ⟨hs.trans_le hr.1, hr.2.trans ht⟩
  have hpos := Shooting.after_contact (F := F) (w := w) (p := p) (L := L)
    ⟨hb.1, by linarith [hb.2]⟩ (le_trans (sq_nonneg _) ha'.le) hs hst
    (by nlinarith [h.pos s hs']) ha
    (fun _ hr ↦ ⟨h.mono (Ioc_subset_Icc_self hs') (Ioc_subset_Icc_self (hsub hr)) hr.1,
      h.le_one (hsub hr)⟩)
    (fun _ hr ↦ h.nonneg _ (hsub hr)) (fun _ hr ↦ h.first _ (hsub hr))
    (fun _ hr ↦ h.radial _ (hsub hr)) (fun _ hr ↦ h.flux _ (hsub hr))
    (h.twist_nonneg hb.1 hs') hd (h.tangency_condition hs' hp hd) hp hpt
  rw [(h.radial t ht').deriv] at hpos
  exact hpos.not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (h.pos _ ht').le
      (sub_nonpos.mpr (h.acceleration_nonpos ht' hpt))) ht'.1.le)

end SpiralWave.CGL.RadialSegment
