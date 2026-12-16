/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Rotation.Endpoints

/-! # Vanishing of the amplitude and phase gradient in mode zero -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Rotation
open Real LogRadius Filter
open scoped Topology

variable {β K : ℝ} {F Φ W : ℝ → ℝ} {A C a c : ℝ → ℂ} {ν z : ℂ}

private theorem mean_control {b δ D : ℝ} (hb : 0 < b) (hδ : 0 < δ) (hd : δ ≤ D)
    {d y : ℂ} (hm : b ^ 5 * ‖d - y‖ ^ 2 ≤ 10 ^ 143 * D) :
    1 + ‖d‖ ^ 2 ≤ ((1 + 2 * ‖y‖ ^ 2) / δ + 2 * 10 ^ 143 / b ^ 5) * D := by
  have he : ‖d‖ ^ 2 ≤ 2 * ‖d - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    have hu := norm_add_le (d - y) y
    rw [sub_add_cancel] at hu
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2, sq_nonneg (‖d - y‖ - ‖y‖)]
  have hs : 1 + 2 * ‖y‖ ^ 2 ≤ (1 + 2 * ‖y‖ ^ 2) / δ * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have ht : 2 * ‖d - y‖ ^ 2 ≤ 2 * 10 ^ 143 / b ^ 5 * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [hm]
  linarith only [he, hs, ht]

private theorem no_increase (h : IsRadialProfile β K F Φ)
    (m : WeightedSystem β F Φ 0 ν A C a c 0 (source β F Φ z))
    (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 300) (hν : 0 ≤ ν.re)
    (hleft : ∃ B, ∀ t ≤ 0, ‖A t‖ + ‖C t‖ ≤ B)
    (hright : Tendsto (fun t ↦ exp t * (‖A t‖ + ‖C t‖)) atTop (𝓝 0))
    (hw : ∀ t, HasDerivAt W (energy β A a c t) t) (x y : ℝ) : W y ≤ W x := by
  by_contra! hlt
  obtain ⟨T, ht, ht', hlen⟩ := h.decay_scale (small_twist hs) hb
  let δ := W y - W x
  have hδ : 0 < δ := sub_pos.mpr hlt
  let Q := C T / (weight β F Φ T : ℂ)
  let B := (1 + 2 * ‖Q‖ ^ 2) / δ + 2 * 10 ^ 143 / |β| ^ 5
  have hB : 0 < B := by unfold B; positivity
  let ε := 1 / (10 ^ 22 * B)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε * B = 1 / 10 ^ 22 := by unfold ε; field_simp
  have hl := small_boundary h m hb hs hν (L := atBot) (.inr rfl) hleft hright hε
  have hr := small_boundary h m hb hs hν (L := atTop) (.inl rfl) hleft hright hε
  obtain ⟨l, hl', hl₀, hlx⟩ := (hl.and_eventually
    ((eventually_le_atBot 0).and (eventually_le_atBot x))).exists
  obtain ⟨u, hu', huT, huy⟩ := (hr.and_eventually
    ((eventually_ge_atTop T).and (eventually_ge_atTop y))).exists
  have w : Window β K F Φ l T u := ⟨h, small_twist hs, hb, hl₀, ht, huT, ht', hlen⟩
  have hd : δ ≤ W u - W l := sub_le_sub (total_mono hw huy) (total_mono hw hlx)
  obtain ⟨d, hmean, hflux⟩ := w.integrated m hs hν hw
  have hu : 1 + ‖d‖ ^ 2 ≤ B * (W u - W l) := mean_control hb hδ hd hmean
  have hε' := mul_le_mul_of_nonneg_left hu hε.le
  rw [← mul_assoc, he] at hε'
  linarith only [(abs_le.mp (hl' d)).1, (abs_le.mp (hu' d)).2, hflux, hε', hδ, hd]

theorem vanishing (h : IsRadialProfile β K F Φ)
    (m : WeightedSystem β F Φ 0 ν A C a c 0 (source β F Φ z))
    (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 300) (hν : 0 ≤ ν.re)
    (hleft : ∃ B, ∀ t ≤ 0, ‖A t‖ + ‖C t‖ ≤ B)
    (hright : Tendsto (fun t ↦ exp t * (‖A t‖ + ‖C t‖)) atTop (𝓝 0)) :
    A = 0 ∧ a = 0 ∧ c = 0 := by
  have ha : Continuous a := continuous_iff_continuousAt.mpr fun t ↦ (m.first t).continuousAt
  have hc : Continuous c := continuous_iff_continuousAt.mpr fun t ↦ (m.second t).continuousAt
  have hA : Continuous A := continuous_iff_continuousAt.mpr fun t ↦ (m.amplitude t).continuousAt
  obtain ⟨W, hw⟩ := exists_primitive (show Continuous (energy β A a c) by unfold energy; fun_prop)
  have hle := no_increase h m hb hs hν hleft hright hw
  have hw' : W = fun _ ↦ W 0 := funext fun t ↦ le_antisymm (hle 0 t) (hle t 0)
  have hz (t : ℝ) : A t = 0 ∧ a t = 0 ∧ c t = 0 := by
    have he := hw t
    rw [hw'] at he
    have hu := he.unique (hasDerivAt_const t (W 0))
    rw [energy, add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
      add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at hu
    have hx : 0 < 1 + exp t := by positivity
    simpa [hx.ne', hb.ne', abs_pos.mp hb, and_assoc, and_left_comm, and_comm] using hu
  exact ⟨funext fun t ↦ (hz t).1, funext fun t ↦ (hz t).2.1, funext fun t ↦ (hz t).2.2⟩

end SpiralWave.CGL.Core.Rotation
