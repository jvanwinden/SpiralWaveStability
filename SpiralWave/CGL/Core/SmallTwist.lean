/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.LogRadius

/-! # The long interval of small twist

Control the two slopes as long as the twist stays below one. The resulting
linear bound in logarithmic radius excludes a first hit of one on a long
interval. The amplitude deficit there bounds the selected wavenumber.
-/

@[expose] public noncomputable section

namespace SpiralWave.CGL.IsRadialProfile
open Filter Real Set LogRadius

variable {β K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile β K F Φ)
include h

theorem logSlope_le_two {t : ℝ} (hw : ∀ s ≤ t, |twist Φ s| ≤ 1) : logSlope F t ≤ 2 := by
  let G (r : ℝ) := r * (r * deriv F r - F r)
  have hc : Continuous G :=
    continuous_id'.mul ((continuous_id'.mul (h.amplitude.continuous_deriv (by simp))).sub
      h.amplitude.continuous)
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope G
    (fun s ↦ F s * ((-(s * deriv Φ s)) ^ 2 - s ^ 2 * (1 - F s ^ 2)))
    (exp_pos t) hc.continuousOn
    (fun _ hs ↦ (h.segment (exp t)).ratio_numerator (Ioo_subset_Ioc_self hs))
  simp only [G, zero_mul, sub_zero, mul_div_cancel_left₀ _ (exp_pos t).ne'] at he
  have hw' := hw (log r) ((log_le_iff_le_exp hr.1).mpr hr.2.le)
  rw [twist, exp_log hr.1] at hw'
  have hu : (-(r * deriv Φ r)) ^ 2 - r ^ 2 * (1 - F r ^ 2) ≤ 1 := by
    have := (h.bound r hr.1).trans (sub_le_self _ (sq_nonneg _))
    linarith only [sq_abs (-(r * deriv Φ r)), pow_le_pow_left₀ (abs_nonneg _) hw' 2,
      mul_nonneg (sq_nonneg r) (sub_nonneg.mpr this)]
  rw [logSlope, div_le_iff₀ (h.amp_pos t), amp]
  linarith only [he, mul_le_of_le_one_right (h.pos r hr.1).le hu,
    h.monotone hr.1.le (exp_pos t).le hr.2.le]

theorem twist_left (t : ℝ) (ht : t ≤ 0) : |twist Φ t| ≤ |β| := by
  have he := exp_le_one_iff.mpr ht
  exact (h.twist_le t).trans
    (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (exp_pos t).le he))

private theorem momentum_lower (t : ℝ) :
    |β| * |twist Φ t| ≤ momentum β F Φ t := by
  rw [← abs_mul, abs_of_nonneg (h.twist_nonneg t)]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg β) (h.slope_nonneg t))

private theorem initial_momentum (hβ : |β| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    amp F 0 ^ 2 * momentum β F Φ 0 ≤ amp F t ^ 2 * (3 * β ^ 2) := by
  have hw (s : ℝ) (hs : s ≤ 0) := (h.twist_left s hs).trans hβ
  have h₀ : momentum β F Φ 0 ≤ 3 * β ^ 2 := by
    have he := mul_le_mul_of_nonneg_left (h.twist_left 0 le_rfl) (abs_nonneg β)
    rw [← abs_mul, abs_of_nonneg (h.twist_nonneg 0), ← sq, sq_abs] at he
    unfold momentum
    linarith only [he, mul_le_mul_of_nonneg_left (h.logSlope_le_two hw) (sq_nonneg β)]
  exact mul_le_mul (pow_le_pow_left₀ (h.amp_pos 0).le (h.amp_mono ht) 2) h₀
    (h.momentum_nonneg _) (sq_nonneg _)

private theorem twist_while_small (hβ : 0 < |β|) (hβ' : |β| ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ s ≤ t, |twist Φ s| ≤ 1) : |twist Φ t| ≤ |β| * (3 + 6 * t) := by
  let H (s : ℝ) := amp F s ^ 2 * momentum β F Φ s
  have hd (s : ℝ) : DifferentiableAt ℝ H s := (h.flux_deriv_log s).differentiableAt
  have hu : H t - H 0 ≤ β ^ 2 * amp F t ^ 2 * 6 * (t - 0) := by
    refine (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).differentiableWithinAt) ?_
      0 (left_mem_Icc.mpr ht) t (right_mem_Icc.mpr ht) ht
    intro s hs
    have hst := (interior_subset hs).2
    have hp := h.logSlope_le_two (fun x hx ↦ hw x (hx.trans hst))
    have hq : twist Φ s ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hw s hst) 2
    rw [show deriv H s = _ from (h.flux_deriv_log s).deriv]
    calc
      _ ≤ β ^ 2 * amp F s ^ 2 * 6 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hq, pow_le_pow_left₀ (h.slope_nonneg s) hp 2,
          mul_nonneg (sq_nonneg K) (sq_nonneg (exp s))]
      _ ≤ _ := by
        have := h.amp_pos s
        gcongr
        exact h.amp_mono hst
  apply le_of_mul_le_mul_left _ hβ
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (h.amp_pos t))
  rw [← mul_assoc |β|, ← sq, sq_abs]
  unfold H at hu
  linarith only [hu, h.initial_momentum hβ' ht, mul_le_mul_of_nonneg_left
    (h.momentum_lower t) (sq_nonneg (amp F t))]

/-- On an interval of length proportional to the inverse twist, the
angular momentum still grows at most linearly in logarithmic radius. -/
theorem twist_early (hβ : 0 < |β|) (hβ' : |β| ≤ 1 / 16) {t : ℝ} (ht : 0 ≤ t)
    (hsmall : |β| * t ≤ 1 / 16) : |twist Φ t| ≤ |β| * (3 + 6 * t) := by
  have hc : Continuous (fun s ↦ |twist Φ s|) :=
    continuous_abs.comp (continuous_exp.mul
      ((h.phase.continuous_deriv (by simp)).comp continuous_exp)).neg
  have hb : |β| ≤ 1 := by linarith
  apply h.twist_while_small hβ hb ht
  intro s hs
  rcases le_total s 0 with hs₀ | hs₀
  · exact (h.twist_left s hs₀).trans hb
  by_contra! hbig
  have hk : IsCompact {r ∈ Icc 0 s | 1 ≤ |twist Φ r|} :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hc)
  obtain ⟨r, ⟨hr, hge⟩, hmin⟩ := hk.exists_isLeast ⟨s, right_mem_Icc.mpr hs₀, hbig.le⟩
  have he : |twist Φ r| = 1 := by
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc hr.1 hc.continuousOn
      (show 1 ∈ Icc |twist Φ 0| |twist Φ r| from ⟨(h.twist_left 0 le_rfl).trans hb, hge⟩)
    exact (hmin ⟨⟨hx.1, hx.2.trans hr.2⟩, hx'.ge⟩ |>.antisymm hx.2) ▸ hx'
  have hw (x : ℝ) (hx : x ≤ r) : |twist Φ x| ≤ 1 := by
    rcases le_total x 0 with hx₀ | hx₀
    · exact (h.twist_left x hx₀).trans hb
    rcases hx.eq_or_lt with rfl | hlt
    · exact he.le
    exact (lt_of_not_ge fun hge ↦ hlt.not_ge (hmin ⟨⟨hx₀, hx.trans hr.2⟩, hge⟩)).le
  linarith only [h.twist_while_small hβ hb hr.1 hw, he, hβ', hsmall,
    mul_le_mul_of_nonneg_left (hr.2.trans hs) hβ.le]

theorem twist_le_one (hβ : |β| ≤ 1 / 16) {t : ℝ} (ht : |β| * t ≤ 1 / 16) :
    |twist Φ t| ≤ 1 := by
  rcases le_total t 0 with ht₀ | ht₀
  · linarith [h.twist_left t ht₀]
  rcases (abs_nonneg β).eq_or_lt with hz | hp
  · have hl := h.twist_le t
    rw [← hz, zero_mul] at hl
    linarith
  linarith only [h.twist_early hp hβ ht₀ ht, hβ, ht]

theorem early_deficit (hβ : |β| ≤ 1 / 16) {t : ℝ} (ht : |β| * t ≤ 1 / 16) :
    exp t ^ 2 * (1 - amp F t ^ 2) ≤ 4 * exp 1 ^ 2 := by
  have hw (s : ℝ) (hs : s ≤ t) := h.twist_le_one hβ
    ((mul_le_mul_of_nonneg_left hs (abs_nonneg β)).trans ht)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (logSlope F)
    (fun s ↦ potential F Φ s - logSlope F s ^ 2)
    (sub_lt_self t zero_lt_one) (fun s _ ↦ (h.slope_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ h.slope_deriv s)
  rw [show t - (t - 1) = 1 by ring, div_one, potential] at he
  have hp := h.logSlope_le_two (fun x hx ↦ hw x (hx.trans (sub_le_self t zero_le_one)))
  have hu : exp s ^ 2 * (1 - amp F s ^ 2) ≤ 4 := by
    have hq : twist Φ s ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hw s hs.2.le) 2
    linarith only [he, hp, hq, h.slope_nonneg t, sq_nonneg (logSlope F s)]
  have he' : exp t ≤ exp s * exp 1 := by
    rw [← exp_add, exp_le_exp]
    linarith [hs.1]
  have hv : 0 ≤ 1 - amp F t ^ 2 := sub_nonneg.mpr (by nlinarith [h.amp_le t, h.amp_pos t])
  calc
    _ ≤ (exp s * exp 1) ^ 2 * (1 - amp F s ^ 2) := by
      have := h.amp_pos s
      gcongr
      exact h.amp_mono hs.2.le
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (exp 1))]

/-- An exponential upper bound suffices here. No asymptotic prefactor is needed. -/
theorem wavenumber_exp_bound (hβ : |β| ≤ 1 / 16) (hne : β ≠ 0) :
    |K| ≤ 2 * exp 1 * exp (-(1 / 16 / |β|)) := by
  let t := 1 / 16 / |β|
  have ht : |β| * t ≤ 1 / 16 := (mul_div_cancel₀ _ (abs_ne_zero.mpr hne)).le
  have he : exp t * |K| ≤ 2 * exp 1 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_abs]
    have hb : K ^ 2 ≤ 1 - amp F t ^ 2 := by
      unfold amp
      linarith [h.bound _ (exp_pos t)]
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans
      ((h.early_deficit hβ ht).trans_eq (by ring))
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
  exact he

end SpiralWave.CGL.IsRadialProfile
