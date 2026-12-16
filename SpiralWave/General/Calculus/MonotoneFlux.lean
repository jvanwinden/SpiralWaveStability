/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import Mathlib

/-! # Vanishing of a monotone flux on the line -/

public section

namespace SpiralWave
open Filter Set
open scoped Topology

/-- A monotone flux comparable to the derivative of a nonnegative mass.
At the left endpoint it suffices to control the error by the derivative
of the flux and to have bounded mass and error. No endpoint conditions
on either derivative are needed. -/
theorem monotone_flux_zero {J M : ℝ → ℝ} {B L : ℝ}
    (hJ : Differentiable ℝ J) (hM : Differentiable ℝ M) (hm : Monotone J)
    (hn : ∀ t, 0 ≤ M t) (hL : 0 ≤ L)
    (hl : ∀ t ≤ 0, M t ≤ B ∧ |deriv M t / 2 - J t| ≤ B ∧
      deriv M t / 2 - J t ≤ L * deriv J t)
    (hr : Tendsto M atTop (𝓝 0)) (he : Tendsto (fun t ↦ deriv M t / 2 - J t) atTop (𝓝 0)) :
    J = 0 := by
  have hb (t : ℝ) (ht : t ≤ 0) : -2 * B ≤ J t := by
    obtain ⟨s, hs, hd⟩ := exists_deriv_eq_slope M (show t - 1 < t by linarith)
      hM.continuous.continuousOn hM.differentiableOn
    rw [show t - (t - 1) = 1 by ring, div_one] at hd
    linarith only [hd, hm hs.2.le, hn t, (hl t ht).1, (hl (t - 1) (by linarith)).1,
      (abs_le.mp (hl s (hs.2.le.trans ht)).2.1).2]
  have hpos (t : ℝ) (ht : t ≤ 0) : 0 ≤ J t := by
    let W (s : ℝ) := M s / 2 - L * J s
    have hu (s : ℝ) (hs : s ≤ 0) : W s ≤ B / 2 + L * (2 * B) := by
      unfold W
      linarith only [(hl s hs).1, mul_le_mul_of_nonneg_left (hb s hs) hL]
    have hd (s : ℝ) : HasDerivAt W (deriv M s / 2 - L * deriv J s) s :=
      ((hM s).hasDerivAt.div_const 2).fun_sub ((hJ s).hasDerivAt.const_mul L)
    by_contra! hneg
    have hz : Tendsto (fun u ↦ J t * u) atTop atBot := tendsto_id.const_mul_atTop_of_neg hneg
    obtain ⟨u, h₁, h₂⟩ := ((eventually_gt_atTop 0).and
      (hz.eventually (eventually_lt_atBot (W t - (B / 2 + L * (2 * B)))))).exists
    obtain ⟨s, hs, hd'⟩ := exists_hasDerivAt_eq_slope W _ (show t - u < t by linarith)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
    rw [show t - (t - u) = u by ring, eq_div_iff h₁.ne'] at hd'
    have hle : deriv M s / 2 - L * deriv J s ≤ J t := by
      linarith only [(hl s (hs.2.le.trans ht)).2.2, hm hs.2.le]
    linarith only [hd', h₂, hu (t - u) (by linarith), mul_le_mul_of_nonneg_right hle h₁.le]
  funext t
  apply le_antisymm _ ((hpos (min t 0) (min_le_right _ _)).trans (hm (min_le_left _ _)))
  change J t ≤ 0
  by_contra! ht
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((hr.eventually (gt_mem_nhds ht)).and
      (he.eventually (lt_mem_nhds (show -J t / 2 < 0 by linarith))))
  let y := max t R
  obtain ⟨s, hs, hd⟩ := exists_deriv_eq_slope M (show y < y + 1 by linarith)
    hM.continuous.continuousOn hM.differentiableOn
  rw [show y + 1 - y = 1 by ring, div_one] at hd
  have hy : R ≤ y := le_max_right _ _
  linarith only [hd, hn y, (hR (y + 1) (by linarith)).1, (hR s (hy.trans hs.1.le)).2,
    hm ((le_max_left t R).trans hs.1.le)]

end SpiralWave
