/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import Mathlib

/-! # Small derivatives of a flux at infinity -/

public section

namespace SpiralWave
open Filter Set

private theorem bounded_flux_point {M J : ℝ → ℝ} {B : ℝ} (hM : Differentiable ℝ M)
    (a : ℝ) (hb : ∀ t ∈ Icc a (a + 1), |M t| ≤ B ∧ |deriv M t / 2 - J t| ≤ B) :
    ∃ t ∈ Ioo a (a + 1), |J t| ≤ 2 * B := by
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope M (show a < a + 1 by linarith)
    hM.continuous.continuousOn hM.differentiableOn
  rw [show a + 1 - a = 1 by ring, div_one] at he
  have ha := abs_le.mp (hb a (left_mem_Icc.mpr (by linarith))).1
  have h₁ := abs_le.mp (hb (a + 1) (right_mem_Icc.mpr (by linarith))).1
  have h₂ := abs_le.mp (hb t (Ioo_subset_Icc_self ht)).2
  exact ⟨t, ht, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- If a flux differs from half the derivative of a bounded mass
by a bounded term, its derivative cannot stay strictly positive
on either half-line. -/
theorem frequently_small_deriv_of_flux {M J : ℝ → ℝ} {B ε : ℝ} {l : Filter ℝ}
    (hl : l = atTop ∨ l = atBot) (hM : Differentiable ℝ M) (hJ : Differentiable ℝ J)
    (hb : ∀ᶠ t in l, |M t| ≤ B ∧ |deriv M t / 2 - J t| ≤ B)
    (hε : 0 < ε) : ∃ᶠ t in l, deriv J t < ε := by
  by_contra hf
  have hu := hb.and (not_frequently.mp hf)
  let L := (4 * |B| + 1) / ε
  have hp : 0 < L := by unfold L; positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ t ∈ Icc a (a + L + 2),
      (|M t| ≤ B ∧ |deriv M t / 2 - J t| ≤ B) ∧ ¬deriv J t < ε := by
    rcases hl with rfl | rfl
    · obtain ⟨a, ha⟩ := eventually_atTop.1 hu
      exact ⟨a, fun t ht ↦ ha t ht.1⟩
    obtain ⟨a, ha⟩ := eventually_atBot.1 hu
    exact ⟨a - L - 2, fun t ht ↦ ha t (by linarith [ht.2])⟩
  obtain ⟨s, hs, hs'⟩ := bounded_flux_point (J := J) (B := B) hM a
    (fun t ht ↦ (ha t ⟨ht.1, by linarith [ht.2]⟩).1)
  obtain ⟨u, hu, hu'⟩ := bounded_flux_point (J := J) (B := B) hM (a + L + 1)
    (fun t ht ↦ (ha t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1)
  have he : s < u := by linarith [hs.2, hu.1]
  obtain ⟨t, ht, hd⟩ := exists_deriv_eq_slope J he hJ.continuous.continuousOn hJ.differentiableOn
  have ht' := le_of_not_gt (ha t ⟨hs.1.le.trans ht.1.le, by linarith [ht.2, hu.2]⟩).2
  rw [hd, le_div_iff₀ (sub_pos.mpr he)] at ht'
  have hlen : ε * L = 4 * |B| + 1 := mul_div_cancel₀ _ hε.ne'
  linarith only [ht', (abs_le.mp hs').1, (abs_le.mp hu').2, hlen, le_abs_self B,
    mul_lt_mul_of_pos_left (show L < u - s by linarith [hu.1, hs.2]) hε]

end SpiralWave
