/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Rotation.Energy

/-! # The finite-interval rotation estimate -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Rotation
open Real LogRadius
open scoped InnerProductSpace

variable {β K l T u : ℝ} {F Φ E W : ℝ → ℝ} {A C a c : ℝ → ℂ} {ν z : ℂ}

theorem energy_nonneg (β : ℝ) (A a c : ℝ → ℂ) (t : ℝ) : 0 ≤ energy β A a c t := by
  unfold energy
  positivity

theorem total_mono (hw : ∀ t, HasDerivAt W (energy β A a c t) t) : Monotone W := by
  apply monotone_of_deriv_nonneg (fun t ↦ (hw t).differentiableAt)
  intro t
  rw [(hw t).deriv]
  exact energy_nonneg _ _ _ _ _

private theorem remainder_small {b x y : ℝ} (hb : 0 ≤ b) (hs : b ≤ 1 / 10 ^ 300)
    (hx : 0 ≤ x) (hy : b ^ 3 * y ≤ 10 ^ 147 * x) :
    10 ^ 105 * b ^ 6 * y ≤ b ^ 2 * x / 10 ^ 21 := by
  rw [show (300 : ℕ) = 150 + 150 from rfl, pow_add] at hs
  have he := mul_le_mul_of_nonneg_right hs (mul_nonneg (sq_nonneg b) hx)
  linarith only [mul_le_mul_of_nonneg_left hy (pow_nonneg hb 3), he, mul_nonneg (sq_nonneg b) hx]

namespace Window
variable (w : Window β K F Φ l T u)
include w

theorem energy_control (hw : ∀ t, HasDerivAt W (energy β A a c t) t)
    (he : ∀ t, HasDerivAt E (‖c t‖ ^ 2) t) :
    |β| ^ 2 * (E u - E l) ≤ W u - W l := by
  rw [mul_sub]
  refine increment_le w.ordered fun t _ ↦ ⟨_, _, (he t).const_mul _, hw t, ?_⟩
  rw [energy]
  exact le_add_of_nonneg_left (by positivity)

private theorem test_phase {d : ℂ} {P : ℝ → ℂ}
    (m : WeightedSystem β F Φ 0 ν A C a c 0 (source β F Φ z))
    (hs : |β| ≤ 1 / 10 ^ 300) (hν : 0 ≤ ν.re)
    (hp : IsMean β K F Φ l u C d P)
    (hw : ∀ t, HasDerivAt W (energy β A a c t) t) {V : ℝ → ℝ}
    (hv : ∀ t, HasDerivAt V ((envelope t ^ 2 + (|β * K| * exp t) ^ 2) *
      ‖subtractPhase β F Φ C d t‖ ^ 2) t) :
    let J := flux β F Φ A (subtractPhase β F Φ C d) a c
    (W u - W l) / 10 ^ 20 - 10 ^ 105 * |β| ^ 6 * (V u - V l) ≤ J u - J l := by
  let s := z + ν * d
  let J := flux β F Φ A (subtractPhase β F Φ C d) a c
  let B := 10 ^ 34 * |β| ^ 2 / |β * K| ^ 2
  have hm := subtract_system w.profile m d
  have hd : Differentiable ℝ J := flux_differentiable w.profile hm
  let f (t : ℝ) := W t / 10 ^ 20 - 10 ^ 105 * |β| ^ 6 * V t + B * ⟪s, P t⟫_ℝ
  have he : f u - f l ≤ J u - J l := by
    refine increment_le w.ordered fun t _ ↦ ⟨_, _, (((hw t).div_const _).fun_sub
      ((hv t).const_mul _)).fun_add ((((hasDerivAt_const t s).inner ℝ
        (hp.deriv t))).const_mul B), (hd t).hasDerivAt, ?_⟩
    rw [inner_zero_left, add_zero, real_inner_smul_right]
    have hn := abs_pos.mpr (w.profile.outgoing (abs_pos.mp w.pos)).ne
    have hu : B * ((|β * K| * exp t) ^ 2 * weight β F Φ t *
        ⟪s, subtractPhase β F Φ C d t⟫_ℝ) = 10 ^ 34 * |β| ^ 2 *
        (exp t ^ 2 * weight β F Φ t * ⟪s, subtractPhase β F Φ C d t⟫_ℝ) := by
      unfold B
      field_simp
    rw [hu]
    exact flux_lower w.profile hm w.pos hs hν t
  unfold f at he
  rw [hp.equal] at he
  change _ ≤ J u - J l
  linarith only [he]

theorem integrated (m : WeightedSystem β F Φ 0 ν A C a c 0 (source β F Φ z))
    (hs : |β| ≤ 1 / 10 ^ 300) (hν : 0 ≤ ν.re)
    (hw : ∀ t, HasDerivAt W (energy β A a c t) t) :
    ∃ d : ℂ, |β| ^ 5 * ‖d - C T / ↑(weight β F Φ T)‖ ^ 2 ≤ 10 ^ 143 * (W u - W l) ∧
      (W u - W l) / 10 ^ 21 ≤ flux β F Φ A (subtractPhase β F Φ C d) a c u -
        flux β F Φ A (subtractPhase β F Φ C d) a c l := by
  have hc : Continuous c := continuous_iff_continuousAt.mpr fun t ↦ (m.second t).continuousAt
  obtain ⟨E, he⟩ := exists_primitive (hc.norm.pow 2)
  obtain ⟨d, P, V, hp, hd, hv, hu⟩ := w.poincare m.phase he
  have hl := w.energy_control hw he
  refine ⟨d, ?_, ?_⟩
  · linarith only [hl, mul_le_mul_of_nonneg_left hd (sq_nonneg |β|)]
  have he' := remainder_small w.pos.le hs (sub_nonneg.mpr (energy_mono he w.ordered)) hu
  linarith only [he', hl, w.test_phase m hs hν hp hw hv, total_mono hw w.ordered]

end Window
end SpiralWave.CGL.Core.Rotation
