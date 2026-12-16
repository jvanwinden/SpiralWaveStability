/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.SignedBounds

/-! # The obstruction to a nonzero shift or a generalized eigenfunction -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate
open Filter
open scoped Topology

/-- A primitive of the pairing that returns arbitrarily close to zero at both ends. -/
structure VanishingPairing (Z X : ℝ → State) (P : ℝ → ℂ) : Prop where
  derivative : ∀ t, HasDerivAt P ((exp t : ℂ) ^ 2 * dot (Z t).1 (X t).1) t
  left : ∀ ε > (0 : ℝ), ∃ᶠ t in atBot, ‖P t‖ < ε
  right : ∀ ε > (0 : ℝ), ∃ᶠ t in atTop, ‖P t‖ < ε

theorem dot_bound (z x : Pair) : ‖dot z x‖ ≤ 2 * ‖z‖ * ‖x‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, mul_assoc, two_mul]
  gcongr <;> first | exact norm_fst_le _ | exact norm_snd_le _

variable {Z X Y : ℝ → State} {β K : ℝ} {F Φ : ℝ → ℝ} {d : ℂ}

private theorem bracket_small {l : Filter ℝ} {B C : ℝ} (hz : FluxControl l Z)
    (hy : FluxControl l Y) (hl : l = atTop ∨ l = atBot)
    (hb : ∀ᶠ t in l, ‖(Z t).1‖ ≤ B) (hc : ∀ᶠ t in l, ‖(Y t).1‖ ≤ C)
    (d : ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ᶠ t in l, ‖d * bracket (Z t) (Y t)‖ < ε := by
  obtain ⟨L, hn, hh, he, hf⟩ := hz.joint hy hl
  have ht := ((hf.const_mul (2 * B)).add ((he.const_mul 2).mul_const C)).const_mul ‖d‖
  simp only [mul_zero, zero_mul, add_zero] at ht
  refine Filter.Frequently.filter_mono ?_ hh
  apply Filter.Eventually.frequently
  filter_upwards [ht.eventually (gt_mem_nhds hε), hb.filter_mono hh, hc.filter_mono hh]
    with t ht' h₁ h₂
  rw [norm_mul]
  refine lt_of_le_of_lt ?_ ht'
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add ((dot_bound _ _).trans (by gcongr))
    ((dot_bound _ _).trans (by gcongr)))

private theorem mass_norm_bound {x : Pair} {a : ℝ} (h : mass x ≤ a) : ‖x‖ ≤ a + 1 := by
  linarith only [mass_lower x, h, sq_nonneg (‖x‖ - 1 / 2)]

theorem vanishing_pairing (h : IsRadialProfile β K F Φ) (hb : 0 < |β|)
    (hs : |β| ≤ 1 / 10 ^ 12) (mz : Solution .transpose β K F Φ 0 Z 0)
    (sz : Signs .transpose β F Z) (hx : Admissible X) (hy : Admissible Y) (hd : d ≠ 0)
    (my : Solution .primal β K F Φ 0 Y (fun t ↦ d • (X t).1)) :
    ∃ P, VanishingPairing Z X P := by
  refine ⟨fun t ↦ d⁻¹ * bracket (Z t) (Y t), ?_, ?_, ?_⟩
  · intro t
    apply ((lagrange mz my t).const_mul d⁻¹).congr_deriv
    simp only [zero_smul, zero_add, dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
  · intro ε hε
    have hz := sz.left_control mz h hs le_rfl
    have hy' := my.left_control h hs le_rfl hy (hx.smul d) (fun _ ↦ rfl)
    obtain ⟨B, he⟩ := hy.interior_bound .primal (by linarith : |β| ≤ 1) F
    have hc := (eventually_le_atBot (0 : ℝ)).mono he
    have ha := (eventually_le_atBot (-50 : ℝ)).mono fun t ht ↦
      mass_norm_bound (sz.left_bound mz h hs ht)
    have hu := bracket_small hz hy' (.inr rfl) ha hc d⁻¹ hε
    simpa only [interior, frame_bracket] using hu
  intro ε hε
  have hz := sz.right_control mz h hb hs le_rfl
  have hy' := my.right_control h hb hs le_rfl hy (hx.smul d) (fun _ ↦ rfl)
  have he := (eventually_ge_atTop (200 : ℝ)).mono fun t ht ↦
    mass_norm_bound ((sz.right_bound mz h hb hs le_rfl ht).trans
      (mul_le_mul_of_nonpos_left (mz.right_mono h hb hs le_rfl le_rfl ht ht) (by norm_num)))
  exact bracket_small hz hy' (.inl rfl) he (hy.right_bound.mono fun _ hu ↦ hu.1) d⁻¹ hε

end SpiralWave.CGL.Core.Translation
