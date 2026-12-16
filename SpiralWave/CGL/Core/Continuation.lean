/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Comparison
public import SpiralWave.CGL.Core.Profile

/-! # Continuation from zero twist

The comparisons are uniform in the choice of profiles. No continuity of
the parameters used to select the profiles is needed.
-/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Filter Function Set
open scoped Topology

variable {k : ℝ → ℝ} {F Φ : ℝ → ℝ → ℝ}
  (h : ∀ᶠ β in 𝓝 0, IsRadialProfile β (k β) (F β) (Φ β))

private theorem exists_disk {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∃ R > x, ∀ᶠ β in 𝓝 (0 : ℝ), 12 < R ^ 2 * (a - (β * R) ^ 2) := by
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).atTop_mul_const ha
  obtain ⟨R, hx, hR⟩ := ((eventually_gt_atTop x).and (ht.eventually (eventually_gt_atTop 12))).exists
  refine ⟨R, hx, ?_⟩
  apply ContinuousAt.eventually_lt <;> first | fun_prop | simpa using hR

include h

theorem wavenumber_continuation :
    ContinuousAt k 0 ∧ k 0 = 0 ∧ ∀ᶠ β in 𝓝[≠] 0, k β ≠ 0 := by
  have hk := h.self_of_nhds.zero_twist.1
  refine ⟨Metric.continuousAt_iff'.mpr ?_, hk, ?_⟩
  · intro ε hε
    obtain ⟨R, hR, hsmall⟩ := exists_disk (sq_pos_of_pos hε) 0
    filter_upwards [h, hsmall] with β hβ hs
    rw [hk, Real.dist_eq, sub_zero, ← abs_of_pos hε, ← sq_lt_sq]
    apply lt_of_mul_lt_mul_left _ (sq_nonneg R)
    linarith only [hs, hβ.amplitude_deficit hR, mul_le_mul_of_nonneg_left
      (hβ.bound R hR) (sq_nonneg R)]
  · filter_upwards [h.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with β hβ hne
    exact hβ.wavenumber_ne_zero hne

theorem amplitude_continuous {x : ℝ} (hx : 0 ≤ x) :
    ContinuousAt (fun β ↦ F β x) 0 := by
  have hV := h.self_of_nhds
  rw [hV.zero_twist.1] at hV
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hc : Continuous (fun d ↦ d * F 0 (d * x)) :=
      continuous_id'.mul (hV.amplitude.continuous.comp (continuous_id'.mul continuous_const))
    have he : ∀ᶠ d in 𝓝 (1 : ℝ), a < d * F 0 (d * x) :=
      hc.continuousAt.eventually_const_lt (by simpa using ha)
    obtain ⟨d, hd₁, hd, had⟩ := ((frequently_lt_nhds (1 : ℝ)).and_eventually
      ((lt_mem_nhds zero_lt_one : ∀ᶠ d : ℝ in 𝓝 1, 0 < d).and he)).exists
    obtain ⟨R, hxR, hs⟩ := exists_disk (show 0 < 1 - d ^ 2 by nlinarith) x
    filter_upwards [h, hs] with β hβ hsmall
    exact had.trans_le (hβ.scaled_vortex_le hV hd (hx.trans_lt hxR) hsmall ⟨hx, hxR.le⟩)
  · intro b hb
    filter_upwards [h] with β hβ
    by_cases hz : β = 0
    · subst β
      exact hb
    exact (hβ.le_vortex hV hz hx).trans_lt hb

private theorem phase_continuous {x : ℝ} (hx : 0 ≤ x) :
    ContinuousAt (fun β ↦ Φ β x) 0 := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  have he : ∀ᶠ β in 𝓝 (0 : ℝ), |β| * x ^ 2 < ε := by
    apply ContinuousAt.eventually_lt <;> first | fun_prop | simpa using hε
  filter_upwards [h, he] with β hβ hs
  rw [Real.dist_eq, h.self_of_nhds.zero_twist.2 _ hx, sub_zero]
  rcases hx.eq_or_lt with rfl | hp
  · simpa [hβ.gauge] using hε
  exact (hβ.phase_bound hp).trans_lt hs

theorem spiral_continuation :
    (∀ᶠ β in 𝓝 0, IsSmoothSpiral (cgl_f β) cgl_D (frequency β (k β))
      1 (profile (F β) (Φ β)) (k β) (wave (k β))) ∧
    (∀ x, ContinuousAt (fun β ↦ profile (F β) (Φ β) x) 0) ∧
    (∃ V : ℝ → ℝ, ∀ x, profile (F 0) (Φ 0) x = V ‖x‖ • x) := by
  refine ⟨h.mono fun _ hβ ↦ hβ.spiral, ?_, fun r ↦ F 0 r / r, ?_⟩
  · intro x
    have hφ := (continuous_rotationCLM.continuousAt.comp (phase_continuous h (norm_nonneg x)))
    exact ((amplitude_continuous h (norm_nonneg x)).div_const ‖x‖).smul
      (hφ.clm_apply (continuousAt_const (y := x)))
  intro x
  rw [profile, h.self_of_nhds.zero_twist.2 _ (norm_nonneg x), rotate_zero]

end SpiralWave.CGL
