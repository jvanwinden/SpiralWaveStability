/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Rotation.Mean

/-! # The phase Poincaré inequality with the constant phase removed -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Rotation.Window
open Real LogRadius Set

variable {β K l T u : ℝ} {F Φ E : ℝ → ℝ} {C c : ℝ → ℂ}
variable (w : Window β K F Φ l T u)
include w

private theorem left_envelope (hc : ∀ t, HasDerivAt C (drift β F Φ t * C t + c t) t)
    (he : ∀ t, HasDerivAt E (‖c t‖ ^ 2) t) (hz : C T = 0)
    {d : ℂ} (hd : |β| ^ 3 * ‖d‖ ^ 2 ≤ 10 ^ 143 * (E u - E l))
    {t : ℝ} (ht : t ∈ Icc l 0) :
    |β| ^ 3 * (envelope t ^ 2 * ‖subtractPhase β F Φ C d t‖ ^ 2) ≤
      10 ^ 144 * (E u - E l) * exp t := by
  have hn := sub_nonneg.mpr (energy_mono he w.ordered)
  have hg := pow_le_one₀ (w.profile.weight_pos t).le (w.profile.weight_le t) (n := 2)
  have hx : |β| ^ 3 * ‖subtractPhase β F Φ C d t‖ ^ 2 ≤
      10 ^ 144 * (E u - E l) * exp (-t) := by
    have hb := pow_le_one₀ w.pos.le (w.small.trans (by norm_num : (1 : ℝ) / 65536 ≤ 1)) (n := 3)
    linarith only [w.near_origin hc he hz ht, hd, hn, mul_le_mul_of_nonneg_left hg hn,
      mul_le_mul_of_nonneg_right hb (mul_nonneg hn (exp_pos (-t)).le),
      mul_le_mul_of_nonneg_left (one_le_exp (neg_nonneg.mpr ht.2)) hn,
      mul_le_mul_of_nonneg_left (subtract_bound w.profile C d t) (pow_nonneg w.pos.le 3)]
  have he' : exp (-t) * exp t ^ 2 = exp t := by rw [sq, ← mul_assoc, ← exp_add, neg_add_cancel,
    exp_zero, one_mul]
  rw [envelope, min_eq_left (exp_le_exp.mpr (by linarith [ht.2])), mul_left_comm, mul_comm
    (exp t ^ 2)]
  exact (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans_eq (by rw [mul_assoc, he'])

private theorem middle_envelope (hc : ∀ t, HasDerivAt C (drift β F Φ t * C t + c t) t)
    (he : ∀ t, HasDerivAt E (‖c t‖ ^ 2) t) (hz : C T = 0)
    {d : ℂ} (hd : |β| ^ 3 * ‖d‖ ^ 2 ≤ 10 ^ 143 * (E u - E l))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |β| ^ 3 * (envelope t ^ 2 * ‖subtractPhase β F Φ C d t‖ ^ 2) ≤
      10 ^ 144 * (E u - E l) * exp (-t) := by
  have hn := sub_nonneg.mpr (energy_mono he w.ordered)
  have hg := pow_le_one₀ (w.profile.weight_pos t).le (w.profile.weight_le t) (n := 2)
  have hx : |β| ^ 3 * ‖subtractPhase β F Φ C d t‖ ^ 2 ≤ 10 ^ 144 * (E u - E l) := by
    linarith only [w.middle hc he hz ht, hd, hn, mul_le_mul_of_nonneg_left hg hn,
      mul_le_mul_of_nonneg_left (subtract_bound w.profile C d t) (pow_nonneg w.pos.le 3)]
  have he' : envelope t ^ 2 = exp (-t) := by
    rw [envelope, min_eq_right (exp_le_exp.mpr (by linarith [ht.1])), sq, ← exp_add, add_halves]
  rw [he', mul_comm (exp (-t)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (exp_pos _).le

private theorem envelope_bound (hc : ∀ t, HasDerivAt C (drift β F Φ t * C t + c t) t)
    (he : ∀ t, HasDerivAt E (‖c t‖ ^ 2) t) (hz : C T = 0)
    {d : ℂ} (hd : |β| ^ 3 * ‖d‖ ^ 2 ≤ 10 ^ 143 * (E u - E l))
    {U Z : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt U ((|β * K| * exp t) ^ 2 * ‖subtractPhase β F Φ C d t‖ ^ 2) t)
    (hu' : |β| ^ 3 * (U u - U l) ≤ 10 ^ 146 * (E u - E l))
    (hz' : ∀ t, HasDerivAt Z (envelope t ^ 2 * ‖subtractPhase β F Φ C d t‖ ^ 2) t) :
    |β| ^ 3 * (Z u - Z l + (U u - U l)) ≤ 10 ^ 147 * (E u - E l) := by
  let B := 10 ^ 144 * (E u - E l)
  have hn := sub_nonneg.mpr (energy_mono he w.ordered)
  have hb : 0 ≤ B := by unfold B; positivity
  have h₁ : |β| ^ 3 * Z 0 - |β| ^ 3 * Z l ≤ B * exp 0 - B * exp l :=
    increment_le w.left fun t ht ↦ ⟨_, _, (hz' t).const_mul _, (hasDerivAt_exp t).const_mul _,
      w.left_envelope hc he hz hd ht⟩
  have h₂ : |β| ^ 3 * Z T - |β| ^ 3 * Z 0 ≤ -B * exp (-T) - -B * exp (-0) := by
    refine increment_le w.nonneg fun t ht ↦ ⟨_, _, (hz' t).const_mul _,
      ((hasDerivAt_id' t).fun_neg.exp.const_mul (-B)), ?_⟩
    simpa only [neg_mul, mul_neg, mul_one, neg_neg] using w.middle_envelope hc he hz hd ht
  have h₃ : Z u - Z T ≤ U u - U T := by
    refine increment_le w.right fun t ht ↦ ⟨_, _, hz' t, hu t, ?_⟩
    have hu'' : 64 ≤ |β * K| * exp t := w.scale.ge.trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht.1) (abs_nonneg _))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (envelope_pos _).le
      ((envelope_le t).trans ((by norm_num : (1 : ℝ) ≤ 64).trans hu'')) 2) (sq_nonneg _)
  have hm : U l ≤ U T := by
    apply monotone_of_deriv_nonneg (fun t ↦ (hu t).differentiableAt) _ (w.left.trans w.nonneg)
    intro t
    rw [(hu t).deriv]
    positivity
  have hl := mul_nonneg hb (exp_pos l).le
  have hr := mul_nonneg hb (exp_pos (-T)).le
  rw [exp_zero] at h₁
  rw [neg_zero, exp_zero] at h₂
  unfold B at h₁ h₂ hl hr
  linarith only [h₁, h₂, hu', hn, hl, hr, mul_le_mul_of_nonneg_left h₃ (pow_nonneg w.pos.le 3),
    mul_le_mul_of_nonneg_left hm (pow_nonneg w.pos.le 3)]

/-- The factor on the left is cubic in the small parameter. This loss
is absorbed by the sixth power in the energy inequality. -/
theorem poincare (hc : ∀ t, HasDerivAt C (drift β F Φ t * C t + c t) t)
    (he : ∀ t, HasDerivAt E (‖c t‖ ^ 2) t) :
    ∃ (d : ℂ) (P : ℝ → ℂ) (V : ℝ → ℝ), IsMean β K F Φ l u C d P ∧
      |β| ^ 3 * ‖d - C T / ↑(weight β F Φ T)‖ ^ 2 ≤ 10 ^ 143 * (E u - E l) ∧
      (∀ t, HasDerivAt V ((envelope t ^ 2 + (|β * K| * exp t) ^ 2) *
        ‖subtractPhase β F Φ C d t‖ ^ 2) t) ∧
      |β| ^ 3 * (V u - V l) ≤ 10 ^ 147 * (E u - E l) := by
  let z := C T / (weight β F Φ T : ℂ)
  let Y := subtractPhase β F Φ C z
  have hy := subtract_deriv w.profile hc z
  have hY : Continuous Y := continuous_iff_continuousAt.mpr fun t ↦ (hy t).continuousAt
  have hg : Continuous (weight β F Φ) := continuous_iff_continuousAt.mpr
    fun t ↦ (w.profile.weight_deriv t).continuousAt
  obtain ⟨M, hm⟩ := exists_primitive
    (show Continuous (fun t ↦ (|β * K| * exp t) ^ 2 * weight β F Φ t ^ 2) by fun_prop)
  obtain ⟨d, P, hp⟩ := w.exists_mean hY hm
  have hz : Y T = 0 := subtract_at w.profile C T
  obtain ⟨hd, U, hu, hu'⟩ := w.mean_bounds hy he hz hm hp
  have hf : Continuous (fun t ↦ envelope t ^ 2 * ‖subtractPhase β F Φ Y d t‖ ^ 2) := by
    unfold envelope subtractPhase
    fun_prop
  obtain ⟨Z, hZ⟩ := exists_primitive hf
  have hs := w.envelope_bound hy he hz hd hu hu' hZ
  refine ⟨z + d, P, fun t ↦ Z t + U t, ⟨?_, hp.equal⟩, ?_, ?_, ?_⟩
  · rw [← subtract_twice]
    exact hp.deriv
  · rwa [add_comm z, add_sub_cancel_right]
  · intro t
    rw [← subtract_twice, add_mul]
    exact (hZ t).fun_add (hu t)
  dsimp only
  linarith only [hs]

end SpiralWave.CGL.Core.Rotation.Window
