/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import Mathlib

/-! # A one-sided differential inequality on a real interval -/

public section

namespace SpiralWave
open Set

/-- An inequality for the derivative is needed only below the barrier. -/
theorem nonneg_of_deriv_ge_on_neg {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (ha : 0 ≤ f a) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, f t < 0 → DifferentiableAt ℝ f t ∧ f t < deriv f t) : 0 ≤ f b := by
  by_contra! h
  have hk : IsCompact {t ∈ Icc a b | 0 ≤ f t} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const hc)
      (fun _ hx ↦ hx.1)
  obtain ⟨s, ⟨hs, hs₀⟩, hmax⟩ := hk.exists_isGreatest ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hsb : s < b := hs.2.lt_of_ne (by rintro rfl; exact h.not_ge hs₀)
  have he : StrictMonoOn (fun t ↦ Real.exp (-t) * f t) (Icc s b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (Continuous.continuousOn (by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (-t))) |>.mul
        (hc.mono (Icc_subset_Icc_left hs.1))) ?_
    rw [interior_Icc]
    intro t ht
    have ht₀ : f t < 0 := lt_of_not_ge fun hge ↦
      ht.1.not_ge (hmax ⟨⟨hs.1.trans ht.1.le, ht.2.le⟩, hge⟩)
    have hdt := hd t ⟨hs.1.trans_lt ht.1, ht.2⟩ ht₀
    have hder := (hasDerivAt_id' t).fun_neg.exp.fun_mul hdt.1.hasDerivAt
    rw [hder.deriv]
    linarith only [mul_lt_mul_of_pos_left hdt.2 (Real.exp_pos (-t))]
  have hl := he (left_mem_Icc.mpr hsb.le) (right_mem_Icc.mpr hsb.le) hsb
  exact hl.not_ge ((mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h.le).trans
    (mul_nonneg (Real.exp_pos _).le hs₀))

open Filter
open scoped Topology

/-- At the right endpoint of a nonnegative arc ending at zero, the
derivative cannot point upwards. -/
theorem nonpos_at_left_contact {a b d : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ∀ t ∈ Ioo a b, 0 ≤ f t) (hz : f b = 0) (hd : HasDerivAt f d b) : d ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  rw [slope_def_field, hz, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hf t ht) (sub_nonpos.mpr ht.2.le)

/-- If the sign of a derivative is governed by a coefficient vanishing at
a left contact, that coefficient has nonnegative derivative there. -/
theorem nonneg_at_tangency {a b d : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hf : ∀ t ∈ Ioo a b, 0 ≤ f t) (hz : f b = 0)
    (hc : ContinuousOn f (Icc a b))
    (hpos : ∀ t ∈ Ioo a b, 0 < g t → 0 < deriv f t)
    (hg : g b = 0) (hd : HasDerivAt g d b) : 0 ≤ d := by
  by_contra! h
  have he := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1.eventually
    (gt_mem_nhds h)
  obtain ⟨x, hx, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hab).mp he
  obtain ⟨s, hxs, hsb⟩ := exists_between (max_lt hab (mem_Iio.mp hx))
  have hs : s ∈ Ioo a b := ⟨(max_lt_iff.mp hxs).1, hsb⟩
  have hm : StrictMonoOn f (Icc s b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc_left hs.1.le)) ?_
    rw [interior_Icc]
    intro t ht
    apply hpos t ⟨hs.1.trans ht.1, ht.2⟩
    have hl : slope g b t < 0 := hsub ⟨(max_lt_iff.mp hxs).2.trans ht.1, ht.2⟩
    rw [slope_def_field, hg, sub_zero, div_lt_iff_of_neg (sub_neg.mpr ht.2), zero_mul] at hl
    exact hl
  have hlt := hm (left_mem_Icc.mpr hs.2.le) (right_mem_Icc.mpr hs.2.le) hs.2
  rw [hz] at hlt
  exact hlt.not_ge (hf s hs)

/-- A positive function stays positive if its derivative points strictly
upwards at every possible zero. -/
theorem positive_of_deriv_pos_at_zero {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (ha : 0 < f a) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioc a b, f t = 0 → 0 < deriv f t) : 0 < f b := by
  by_contra! h
  have hk : IsCompact {t ∈ Icc a b | f t ≤ 0} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le hc continuousOn_const)
      (fun _ hx ↦ hx.1)
  obtain ⟨s, ⟨hs, hs₀⟩, hmin⟩ := hk.exists_isLeast ⟨b, right_mem_Icc.mpr hab, h⟩
  have has := hs.1.lt_of_ne (by rintro rfl; exact ha.not_ge hs₀)
  have he (t : ℝ) (ht : t ∈ Ioo a s) : 0 < f t :=
    lt_of_not_ge fun hn ↦ ht.2.not_ge (hmin ⟨⟨ht.1.le, ht.2.le.trans hs.2⟩, hn⟩)
  have hz : f s = 0 := by
    obtain ⟨x, hx, hx₀⟩ := intermediate_value_Icc' has.le (hc.mono (Icc_subset_Icc_right hs.2))
      (show 0 ∈ Icc (f s) (f a) from ⟨hs₀, ha.le⟩)
    have hxs := hmin ⟨⟨hx.1, hx.2.trans hs.2⟩, hx₀.le⟩
    exact (hxs.antisymm hx.2) ▸ hx₀
  have hpos := hd s ⟨has, hs.2⟩ hz
  have hf := differentiableAt_of_deriv_ne_zero hpos.ne'
  exact hpos.not_ge (nonpos_at_left_contact has (fun _ ht ↦ (he _ ht).le) hz hf.hasDerivAt)

/-- A positive interior maximum of the difference would force ordered
second derivatives at a point of equal slopes. -/
theorem second_order_comparison {a b : ℝ} {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : Differentiable ℝ (deriv f)) (hg' : Differentiable ℝ (deriv g))
    (ha : f a ≤ g a) (hb : f b ≤ g b)
    (h : ∀ t ∈ Ioo a b, g t < f t → deriv f t = deriv g t →
      deriv (deriv g) t < deriv (deriv f) t) {s : ℝ} (hs : s ∈ Icc a b) : f s ≤ g s := by
  by_contra! hgt
  let H (t : ℝ) := g t - f t
  have hd (t : ℝ) : HasDerivAt H (deriv g t - deriv f t) t :=
    (hg t).hasDerivAt.fun_sub (hf t).hasDerivAt
  have hc : Continuous H := hg.continuous.sub hf.continuous
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn ⟨s, hs⟩ hc.continuousOn
  have hn : g t < f t := sub_neg.mp ((hm hs).trans_lt (sub_neg.mpr hgt))
  have ht₀ := ht.1.lt_of_ne (by rintro rfl; exact hn.not_ge ha)
  have ht₁ := ht.2.lt_of_ne (by rintro rfl; exact hn.not_ge hb)
  have hz := (hm.isLocalMin (Icc_mem_nhds ht₀ ht₁)).hasDerivAt_eq_zero (hd t)
  have he := h t ⟨ht₀, ht₁⟩ hn (sub_eq_zero.mp hz).symm
  have hmin : ∀ x ∈ Ioo a t, 0 ≤ H x - H t :=
    fun x hx ↦ sub_nonneg.mpr (hm ⟨hx.1.le, hx.2.le.trans ht.2⟩)
  have hpos (x : ℝ) (_ : x ∈ Ioo a t) (hx : 0 < deriv g x - deriv f x) :
      0 < deriv (fun u ↦ H u - H t) x := by
    rw [((hd x).sub_const (H t)).deriv]
    exact hx
  exact (sub_neg.mpr he).not_ge (nonneg_at_tangency ht₀ hmin (sub_self _)
    (hc.sub continuous_const).continuousOn hpos hz
    ((hg' t).hasDerivAt.fun_sub (hf' t).hasDerivAt))

end SpiralWave
