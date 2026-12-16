/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Rotation.Weight
public import SpiralWave.CGL.Core.Modes.HigherFlux
public import SpiralWave.General.Calculus.PrimitiveComparison

/-! # Phase estimates on an interval crossing the decay scale -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Rotation
open Real LogRadius Set
open scoped InnerProductSpace

/-- The left and right endpoints may be sent to infinity independently.
The intermediate point corresponds to radius 64 divided by the decay rate. -/
structure Window (β K : ℝ) (F Φ : ℝ → ℝ) (l T u : ℝ) : Prop where
  profile : IsRadialProfile β K F Φ
  small : |β| ≤ 1 / 65536
  pos : 0 < |β|
  left : l ≤ 0
  one : 1 ≤ T
  right : T ≤ u
  scale : |β * K| * exp T = 64
  length : |β| * T ≤ 3

variable {β K l T u : ℝ} {F Φ E M : ℝ → ℝ} {C c : ℝ → ℂ}

theorem energy_mono (he : ∀ t, HasDerivAt E (‖c t‖ ^ 2) t) : Monotone E :=
  monotone_of_deriv_nonneg (fun t ↦ (he t).differentiableAt) fun t ↦
    (he t).deriv.symm ▸ sq_nonneg _

theorem ratio_deriv (h : IsRadialProfile β K F Φ) {t : ℝ}
    (hc : HasDerivAt C (drift β F Φ t * C t + c t) t) :
    HasDerivAt (fun s ↦ C s / (weight β F Φ s : ℂ)) (c t / ↑(weight β F Φ t)) t := by
  have hn := Complex.ofReal_ne_zero.mpr (h.weight_pos t).ne'
  apply (hc.div (h.weight_deriv t).ofReal_comp hn).congr_deriv
  rw [Complex.ofReal_mul]
  field_simp
  ring

namespace Window
variable (w : Window β K F Φ l T u)
include w

theorem nonneg : 0 ≤ T := zero_le_one.trans w.one

theorem ordered : l ≤ u := w.left.trans (w.nonneg.trans w.right)

theorem rate : |β * K| ≤ 1 := by
  have hb := w.small
  have hk := w.profile.wavenumber_small hb w.pos
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (by linarith)

theorem lower {t : ℝ} (ht : t ∈ Icc 0 T) : |β| / 10 ^ 70 ≤ weight β F Φ t :=
  w.profile.weight_lower w.small ht.1
    ((mul_le_mul_of_nonneg_left ht.2 w.pos.le).trans w.length)
    ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht.2) (abs_nonneg _)).trans_eq w.scale)

theorem mass_lower
    (hm : ∀ t, HasDerivAt M ((|β * K| * exp t) ^ 2 * weight β F Φ t ^ 2) t) :
    |β| ^ 2 / 10 ^ 140 ≤ M u - M l := by
  have hmono : Monotone M := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hm t).differentiableAt) fun t ↦ ?_
    rw [(hm t).deriv]
    positivity
  have h₀ : 0 ≤ T - 1 := sub_nonneg.mpr w.one
  have he : |β| ^ 2 / 10 ^ 140 * T - |β| ^ 2 / 10 ^ 140 * (T - 1) ≤ M T - M (T - 1) := by
    refine increment_le (by linarith) fun t ht ↦
      ⟨_, _, (hasDerivAt_id' t).const_mul _, hm t, ?_⟩
    have hg := pow_le_pow_left₀ (by positivity) (w.lower (t := t) ⟨h₀.trans ht.1, ht.2⟩) 2
    have hq : 1 ≤ |β * K| * exp t := by
      have hl := mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (show T ≤ t + 1 by linarith [ht.1])) (abs_nonneg (β * K))
      rw [w.scale, exp_add, ← mul_assoc] at hl
      linarith only [hl, mul_le_mul_of_nonneg_left (show exp 1 ≤ 3 by linarith [exp_one_lt_d9])
        (show 0 ≤ |β * K| * exp t by positivity)]
    rw [div_pow] at hg
    linarith only [hg, le_mul_of_one_le_left (sq_nonneg (weight β F Φ t)) (one_le_pow₀ hq (n := 2))]
  linarith only [he, hmono (w.left.trans h₀), hmono w.right]

/-- On the tail, the logarithmic drift controls the full weighted mass. -/
theorem tail {H : ℝ → ℝ}
    (hc : ∀ t, HasDerivAt C (drift β F Φ t * C t + c t) t)
    (he : ∀ t, HasDerivAt E (‖c t‖ ^ 2) t)
    (hh : ∀ t, HasDerivAt H ((|β * K| * exp t) ^ 2 * ‖C t‖ ^ 2) t) :
    H u - H T ≤ 16 * (E u - E T) + 256 * ‖C T‖ ^ 2 := by
  let J := tailFlux |β * K| C
  have hu : H u / 4 - H T / 4 ≤ (J u + 4 * E u) - (J T + 4 * E T) := by
    refine increment_le w.right fun t ht ↦ ⟨_, _, (hh t).div_const _,
      (tail_deriv t (hc t)).fun_add ((he t).const_mul _), ?_⟩
    have hq : 64 ≤ |β * K| * exp t := w.scale.ge.trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht.1) (abs_nonneg _))
    have hg := mul_le_mul_of_nonneg_left (w.profile.drift_far w.small hq)
      (show 0 ≤ |β * K| * exp t by positivity)
    have hl : (|β * K| * exp t) ^ 2 / 2 ≤ -(|β * K| * exp t) -
        2 * (|β * K| * exp t) * drift β F Φ t := by
      linarith only [hg, mul_le_mul_of_nonneg_left hq (by positivity), hq]
    have hs := mul_le_mul_of_nonneg_left (abs_le.mp (abs_real_inner_le_norm (c t) (C t))).2
      (show 0 ≤ |β * K| * exp t by positivity)
    linarith only [hs, mul_le_mul_of_nonneg_right hl (sq_nonneg ‖C t‖),
      sq_nonneg (|β * K| * exp t * ‖C t‖ - 4 * ‖c t‖)]
  unfold J tailFlux at hu
  rw [w.scale] at hu
  linarith only [hu, show 0 ≤ |β * K| * exp u * ‖C u‖ ^ 2 by positivity]

theorem mass_upper
    (hm : ∀ t, HasDerivAt M ((|β * K| * exp t) ^ 2 * weight β F Φ t ^ 2) t) :
    M u - M l ≤ 3000 := by
  let R (t : ℝ) := |β * K| * exp t
  have hd (t : ℝ) : HasDerivAt R (R t) t := (hasDerivAt_exp t).const_mul _
  have h₁ : M T - M l ≤ R T ^ 2 / 2 - R l ^ 2 / 2 := by
    refine increment_le (w.left.trans w.nonneg) fun t _ ↦
      ⟨_, _, hm t, ((hd t).fun_pow 2).div_const _, ?_⟩
    have hg := pow_le_one₀ (w.profile.weight_pos t).le (w.profile.weight_le t) (n := 2)
    change R t ^ 2 * _ ≤ _
    norm_num
    linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg (R t))]
  have h₂ : M u - M T ≤ 16 * (0 - 0) + 256 * ‖(weight β F Φ T : ℂ)‖ ^ 2 := by
    refine w.tail (E := fun _ ↦ 0) (c := 0) (C := fun t ↦ ↑(weight β F Φ t))
      (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
    · simpa only [Complex.ofReal_mul, Pi.zero_apply, add_zero, mul_comm] using
        (w.profile.weight_deriv t).ofReal_comp
    · simpa using hasDerivAt_const t (0 : ℝ)
    simpa only [Complex.norm_real, norm_eq_abs, sq_abs] using hm t
  rw [Complex.norm_real, norm_eq_abs, sq_abs] at h₂
  rw [show R T = 64 from w.scale] at h₁
  linarith only [h₁, h₂, sq_nonneg (R l),
    pow_le_one₀ (w.profile.weight_pos T).le (w.profile.weight_le T) (n := 2)]

end Window
end SpiralWave.CGL.Core.Rotation
