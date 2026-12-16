/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Shooting.Edges
public import SpiralWave.CGL.Core.Shooting.Polar

/-! # Selection of a global degree-one profile -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Shooting
open Complex Filter Function Set
open scoped Topology

namespace IsShot

variable {b a L R : ℝ} {Y : ℝ → ℂ} (h : IsShot b a L Y)
include h

private theorem interior (ha : 0 < a) (hL : L ≤ 1) (hs : StaysNonneg (growth Y) (gap Y L) R)
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    (growth Y r = 0 → curvature Y r = 0) ∧ (gap Y L r = 0 → growth Y r = 0) := by
  have hn := h.nonzero ha hs r (Ioo_subset_Icc_self hr)
  have he := h.segment ha hL hs
  have hr' := Ioo_subset_Ioc_self hr
  constructor
  · intro hg
    have hz := (growth_zero_iff hr.1 hn).mp hg
    have hm : IsLocalMin (slope Y) r := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hsr
      exact hz.le.trans (he.nonneg s (Ioo_subset_Ioc_self hsr))
    have hd := hm.hasDerivAt_eq_zero (he.radial r hr')
    rwa [div_eq_zero_iff, or_iff_left hr.1.ne', mul_eq_zero,
      or_iff_right (he.pos r hr').ne', sub_eq_zero, ← curvature_eq hn] at hd
  intro hz
  have hm : IsLocalMin (gap Y L) r := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hsr
    exact hz.le.trans (hs s (Ioo_subset_Icc_self hsr)).2
  have hd := hm.hasDerivAt_eq_zero ((h.amplitude_sq_deriv r).const_sub L)
  exact (mul_eq_zero.mp (neg_eq_zero.mp hd)).resolve_left (mul_pos zero_lt_two hr.1).ne'

private theorem separate (hb : b ∈ Icc 0 (1 / 10 ^ 8)) (ha : 0 < a) (hL : L ≤ 1)
    (hR : 0 < R) (hs : StaysNonneg (growth Y) (gap Y L) R)
    (hg : growth Y R = 0) (hz : gap Y L R = 0)
    {r : ℝ} (hr : 0 < r) (ht : StaysNonneg (growth Y) (gap Y L) r)
    (hu : growth Y r = 0) : curvature Y r ≠ 0 := by
  intro hd
  have hn := h.nonzero ha ht r (right_mem_Icc.mpr hr.le)
  have hp := (growth_zero_iff hr hn).mp hu
  have he := (curvature_eq hn).mp hd
  rcases lt_or_ge r R with hlt | hge
  · have hn' := h.nonzero ha hs R (right_mem_Icc.mpr hR.le)
    exact (h.segment ha hL hs).no_return hb hr hlt le_rfl hp he
      ((growth_zero_iff hR hn').mp hg)
  have H := h.segment ha hL ht
  have hlt := (H.tangency_bounds hb (right_mem_Ioc.mpr hr) hp he).2
  have hm := H.mono ⟨hR.le, hge⟩ (right_mem_Icc.mpr hr.le) hge
  exact hlt.not_ge ((sub_eq_zero.mp hz).le.trans
    (pow_le_pow_left₀ (H.pos R ⟨hR, hge⟩).le hm 2))

end IsShot

/-- Some shot has nondecreasing amplitude bounded by the chosen far-field
level for all radii. Its complex factor never vanishes. -/
theorem exists_global_shot {b : ℝ} (hb : b ∈ Icc 0 (1 / 10 ^ 8)) :
    ∃ a > 0, ∃ L ∈ Icc (1 / 2 : ℝ) 1, ∃ Y : ℝ → ℂ, IsShot b a L Y ∧
      (∀ r : ℝ, Y (r ^ 2) ≠ 0) ∧
      ∀ R ≥ 0, RadialSegment b L (amplitude Y) (slope Y) (twist Y) R := by
  obtain ⟨Y, hc, hd, he⟩ := exists_shots b
  let u := fun p ↦ growth (Y p)
  let v := fun p : ℝ × ℝ ↦ gap (Y p) p.2
  let w := fun p ↦ curvature (Y p)
  have hY : Continuous (fun z : (ℝ × ℝ) × ℝ ↦ Y z.1 (z.2 ^ 2)) :=
    hc.comp (continuous_fst.prodMk (continuous_snd.pow 2))
  have hdY : Continuous (fun z : (ℝ × ℝ) × ℝ ↦ deriv (Y z.1) (z.2 ^ 2)) :=
    hd.comp (continuous_fst.prodMk (continuous_snd.pow 2))
  have hu : Continuous (uncurry u) := by unfold uncurry u growth; fun_prop
  have hv : Continuous (uncurry v) := by unfold uncurry v gap amplitude; fun_prop
  have hw : Continuous (uncurry w) := by unfold uncurry w curvature amplitude; fun_prop
  have h₀ : (0 : ℝ) < 1 / 1000 := by norm_num
  have h₁ : (1 / 1000 : ℝ) ≤ 3 := by norm_num
  have h₂ : (1 / 2 : ℝ) < 1 := by norm_num
  suffices ∃ p ∈ Icc (1 / 1000 : ℝ) 3 ×ˢ Icc (1 / 2 : ℝ) 1,
      ∀ t ≥ 0, 0 ≤ u p t ∧ 0 ≤ v p t by
    obtain ⟨p, hp, hall⟩ := this
    have hpos := h₀.trans_le hp.1.1
    have hs (R : ℝ) : StaysNonneg (growth (Y p)) (gap (Y p) p.2) R :=
      fun r hr ↦ hall r hr.1
    refine ⟨p.1, hpos, p.2, hp.2, Y p, he p hp, fun r ↦ ?_,
      fun R _ ↦ (he p hp).segment hpos hp.2.2 (hs R)⟩
    simpa only [sq_abs] using
      (he p hp).nonzero hpos (hs |r|) |r| (right_mem_Icc.mpr (abs_nonneg r))
  refine two_parameter_shooting h₁ h₂ hu hv hw ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hpos := h₀.trans_le hp.1.1
    have hl := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hp.2.1
    simp [u, v, growth, gap, amplitude, (he p hp).initial, norm_real, Real.norm_eq_abs,
      abs_of_pos hpos, hl, sq_pos_of_pos hpos]
  · intro L hL R hR hs
    have h := he (1 / 1000, L) ⟨left_mem_Icc.mpr h₁, hL⟩
    exact (h.segment h₀ hL.2 hs).left_edge hb hL.1 hR (h.ratio_limit h₀)
  · intro L hL R hR hs
    have h := he (3, L) ⟨right_mem_Icc.mpr h₁, hL⟩
    have ha := h₀.trans_le h₁
    have hn := h.nonzero ha hs R (right_mem_Icc.mpr hR.le)
    exact fun hg ↦ (h.segment ha hL.2 hs).right_edge hR (h.ratio_limit ha)
      ((growth_zero_iff hR hn).mp hg)
  · intro a ha R hR hs hg hd
    have h := he (a, 1 / 2) ⟨ha, left_mem_Icc.mpr h₂.le⟩
    have hp := h₀.trans_le ha.1
    have hn := h.nonzero hp hs R (right_mem_Icc.mpr hR.le)
    obtain ⟨hl, hh⟩ := (h.segment hp h₂.le hs).tangency_bounds hb (right_mem_Ioc.mpr hR)
      ((growth_zero_iff hR hn).mp hg) ((curvature_eq hn).mp hd)
    exact (show ¬(99 / 100 : ℝ) < 1 / 2 by norm_num) (hl.trans_lt hh)
  · intro a ha R hR hs hg hv
    have h := he (a, 1) ⟨ha, right_mem_Icc.mpr h₂.le⟩
    have hp := h₀.trans_le ha.1
    have hn := h.nonzero hp hs R (right_mem_Icc.mpr hR.le)
    have hacc := (h.segment hp le_rfl hs).acceleration_nonpos (right_mem_Ioc.mpr hR)
      ((growth_zero_iff hR hn).mp hg)
    change 1 - amplitude (Y (a, 1)) R ^ 2 = 0 at hv
    change 1 + twist (Y (a, 1)) R ^ 2 ≤ R ^ 2 * (1 - amplitude (Y (a, 1)) R ^ 2) at hacc
    rw [hv, mul_zero] at hacc
    exact hacc.not_gt (by positivity)
  · exact fun p hp _ _ hs _ hr ↦ (he p hp).interior (h₀.trans_le hp.1.1) hp.2.2 hs hr
  · exact fun p hp _ hR hs hg hz _ hr ht hu ↦
      (he p hp).separate hb (h₀.trans_le hp.1.1) hp.2.2 hR hs hg hz hr ht hu

end SpiralWave.CGL.Shooting
