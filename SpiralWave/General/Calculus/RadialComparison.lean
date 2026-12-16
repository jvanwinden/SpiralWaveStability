/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import Mathlib

/-! # Comparison of positive radial functions at a singular endpoint -/

@[expose] public noncomputable section

namespace SpiralWave
open Set
open scoped ContDiff

/-- The factor of the radius in the Wronskian comes from the planar Laplacian. -/
def radialWronskian (f g : ℝ → ℝ) (r : ℝ) :=
  r * (deriv f r * g r - deriv g r * f r)

variable {f g : ℝ → ℝ} {a b x R : ℝ}

theorem radialWronskian_deriv (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (r : ℝ) :
    deriv (radialWronskian f g) r =
      (r * deriv (deriv f) r + deriv f r) * g r -
        (r * deriv (deriv g) r + deriv g r) * f r := by
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hg' : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have h₁ := (hf'.differentiable one_ne_zero r).hasDerivAt.fun_mul
    (hg.differentiable (by decide) r).hasDerivAt
  have h₂ := (hg'.differentiable one_ne_zero r).hasDerivAt.fun_mul
    (hf.differentiable (by decide) r).hasDerivAt
  exact ((hasDerivAt_id' r).fun_mul (h₁.fun_sub h₂)).deriv.trans (by ring)

private theorem ratio_slope (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hab : a < b) (hp : ∀ t ∈ Icc a b, 0 < g t) :
    ∃ c ∈ Ioo a b, radialWronskian f g c =
      c * g c ^ 2 * ((f b / g b - f a / g a) / (b - a)) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) := (hf t).hasDerivAt.fun_div
    (hg t).hasDerivAt (hp t ht).ne'
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun t ↦ f t / g t)
    (fun t ↦ (deriv f t * g t - f t * deriv g t) / g t ^ 2) hab
    (fun t ht ↦ (hd _ ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd _ (Ioo_subset_Icc_self ht))
  refine ⟨c, hc, ?_⟩
  have hc' := hp c (Ioo_subset_Icc_self hc)
  rw [← he, radialWronskian]
  field_simp

/-- If the Wronskian is strictly increasing wherever `f > g`, the ordering
at the endpoints extends to the whole interval. The ratio `f/g` need not
be defined at zero. -/
theorem radial_comparison (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hp : ∀ r ∈ Ioc 0 R, 0 < g r) (h₀ : f 0 ≤ g 0) (hR : f R ≤ g R)
    (hw : ∀ r ∈ Ioo 0 R, g r < f r → 0 < deriv (radialWronskian f g) r)
    (hx : x ∈ Icc 0 R) : f x ≤ g x := by
  by_contra! h
  have hc := isClosed_le hf.continuous hg.continuous
  obtain ⟨a, ⟨⟨ha, hax⟩, hfa⟩, hmax⟩ := (isCompact_Icc.inter_right hc).exists_isGreatest
    (show (Icc 0 x ∩ {t | f t ≤ g t}).Nonempty from ⟨0, ⟨le_rfl, hx.1⟩, h₀⟩)
  obtain ⟨b, ⟨⟨hxb, hb⟩, hfb⟩, hmin⟩ := (isCompact_Icc.inter_right hc).exists_isLeast
    (show (Icc x R ∩ {t | f t ≤ g t}).Nonempty from ⟨R, ⟨hx.2, le_rfl⟩, hR⟩)
  change f a ≤ g a at hfa
  change f b ≤ g b at hfb
  have ax : a < x := hax.lt_of_ne (by rintro rfl; exact h.not_ge hfa)
  have xb : x < b := hxb.lt_of_ne (by rintro rfl; exact h.not_ge hfb)
  have hxp := ha.trans_lt ax
  have hm : StrictMonoOn (radialWronskian f g) (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · have h₁ := hf.continuous_deriv (by decide)
      have h₂ := hg.continuous_deriv (by decide)
      exact (continuous_id'.mul ((h₁.mul hg.continuous).sub (h₂.mul hf.continuous))).continuousOn
    rw [interior_Icc]
    intro t ht
    apply hw t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
    by_contra! ht'
    rcases le_total t x with htx | hxt
    · exact ht.1.not_ge (hmax ⟨⟨ha.trans ht.1.le, htx⟩, ht'⟩)
    · exact ht.2.not_ge (hmin ⟨⟨hxt, ht.2.le.trans hb⟩, ht'⟩)
  have hratio {s t : ℝ} (hst : s < t) :=
    ratio_slope (hf.differentiable (by decide)) (hg.differentiable (by decide)) hst
  have hgt : 1 < f x / g x := (one_lt_div (hp x ⟨hxp, hx.2⟩)).mpr h
  have hx' : x ∈ Icc a b := ⟨hax, hxb⟩
  have hW : 0 < radialWronskian f g x := by
    rcases ha.eq_or_lt with he | hap
    · subst a
      simpa only [radialWronskian, zero_mul] using hm ⟨le_rfl, hax.trans hxb⟩ hx' ax
    have hga := hp a ⟨hap, hax.trans hx.2⟩
    obtain ⟨c, hc, he⟩ := hratio ax fun t ht ↦ hp t ⟨hap.trans_le ht.1, ht.2.trans hx.2⟩
    have hcp := hap.trans hc.1
    have hgc := hp c ⟨hcp, hc.2.le.trans hx.2⟩
    apply lt_trans _ (hm ⟨hc.1.le, hc.2.le.trans hxb⟩ hx' hc.2)
    rw [he]
    exact mul_pos (by positivity) (div_pos (sub_pos.mpr
      (((div_le_one hga).mpr hfa).trans_lt hgt)) (sub_pos.mpr ax))
  obtain ⟨c, hc, he⟩ := hratio xb fun t ht ↦ hp t ⟨hxp.trans_le ht.1, ht.2.trans hb⟩
  have hcp := hxp.trans hc.1
  have hgb := hp b ⟨hxp.trans xb, hb⟩
  have hW' := hW.trans (hm hx' ⟨hax.trans hc.1.le, hc.2.le⟩ hc.1)
  rw [he] at hW'
  exact hW'.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      (((div_le_one hgb).mpr hfb).trans hgt.le)) (sub_nonneg.mpr hxb)))

end SpiralWave
