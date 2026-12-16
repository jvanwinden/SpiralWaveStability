/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Drift

/-! # Coupling after integration by parts in logarithmic radius -/

@[expose] public noncomputable section

namespace SpiralWave.CGL

open Real LogRadius

namespace LogRadius

/-- Multiplier produced by transferring the weighted derivative from
amplitude to phase in the phase equation. -/
def coupling (β K : ℝ) (F Φ : ℝ → ℝ) (t : ℝ) :=
  β * (exp t ^ 2 * (1 - K ^ 2 - amp F t ^ 2) - 2 * twist Φ t ^ 2)

/-- Decays at both ends of the logarithmic line. -/
def envelope (t : ℝ) := min (exp t) (exp (-t / 2))

theorem envelope_pos (t : ℝ) : 0 < envelope t := lt_min (exp_pos _) (exp_pos _)

theorem envelope_le (t : ℝ) : envelope t ≤ 1 := by
  rcases le_total t 0 with ht | ht
  · exact (min_le_left _ _).trans (exp_le_one_iff.mpr ht)
  exact (min_le_right _ _).trans (exp_le_one_iff.mpr (by linarith))

end LogRadius

namespace IsRadialProfile

variable {β K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile β K F Φ)
include h

theorem twist_coupling (t : ℝ) :
    HasDerivAt (twist Φ) (coupling β K F Φ t - 2 * drift β F Φ t * twist Φ t) t := by
  apply (h.twist_deriv t).congr_deriv
  unfold coupling drift
  ring

theorem twist_sublinear (hβ : |β| ≤ 1 / 65536) (hb : 0 < |β|) (t : ℝ) :
    twist Φ t ^ 2 ≤ 131072 * exp (t / 2) + 32 * (|K| * exp t) ^ 2 := by
  have he : |twist Φ t| ≤ 256 * exp (t / 4) + 4 * (|K| * exp t) := by
    rcases le_total t 0 with ht | ht
    · have h₁ := exp_le_one_iff.mpr ht
      have h₂ := exp_le_exp.mpr (show t ≤ t / 4 by linarith)
      have h₃ := mul_le_mul hβ (mul_le_of_le_one_left (exp_pos t).le h₁)
        (mul_self_nonneg (exp t)) (by norm_num)
      linarith only [h.twist_le t, h₃, h₂, exp_pos (t / 4), mul_nonneg (abs_nonneg K) (exp_pos t).le]
    rcases le_total (|β| * t) (1 / 16) with hs | hs
    · linarith only [h.twist_le_one (by linarith) hs,
        one_le_exp (show 0 ≤ t / 4 by positivity), mul_nonneg (abs_nonneg K) (exp_pos t).le]
    have h₆ : 6 ≤ t := le_of_mul_le_mul_left (by linarith) hb
    have hu := h.twist_upper (by linarith) h₆
    rw [abs_mul] at hu
    apply le_of_mul_le_mul_left _ hb
    linarith only [hu, hs, mul_le_mul_of_nonneg_left (add_one_le_exp (t / 4)) hb.le, hb]
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  rw [show t / 2 = t / 4 + t / 4 by ring, exp_add]
  linarith only [hs, sq_nonneg (256 * exp (t / 4) - 4 * (|K| * exp t))]

theorem deficit_sublinear (hβ : |β| ≤ 1 / 65536) (hb : 0 < |β|) {t : ℝ}
    (ht : 0 ≤ t) :
    exp t ^ 2 * (1 - amp F t ^ 2) ≤ 2000000 * exp (t / 2) + 300 * (|K| * exp t) ^ 2 := by
  have hd (s : ℝ) := h.slope_deriv s
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope (logSlope F) (show t - 1 < t by linarith)
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt)
  rw [(hd s).deriv, potential, show t - (t - 1) = 1 by ring, div_one] at he
  have hu : exp s ^ 2 * (1 - amp F s ^ 2) ≤
      131077 * exp (t / 2) + 32 * (|K| * exp t) ^ 2 := by
    have hw := h.twist_sublinear hβ hb s
    have h₁ : exp (s / 2) ≤ exp (t / 2) := exp_le_exp.mpr (by linarith [hs.2])
    have h₂ : (|K| * exp s) ^ 2 ≤ (|K| * exp t) ^ 2 := by gcongr; exact hs.2.le
    linarith only [he, hw, h₁, h₂, one_le_exp (show 0 ≤ t / 2 by positivity),
      h.logSlope_le_four hβ (t - 1), h.slope_nonneg t, sq_nonneg (logSlope F s)]
  have he' : exp t ≤ 3 * exp s := by
    have hx : exp (t - s) ≤ 3 :=
      (exp_le_exp.mpr (by linarith [hs.1] : t - s ≤ 1)).trans (by linarith [exp_one_lt_d9])
    rwa [exp_sub, div_le_iff₀ (exp_pos s)] at hx
  have hn := sub_nonneg.mpr (pow_le_one₀ (h.amp_pos t).le (h.amp_le t) (n := 2))
  have hl := mul_le_mul (pow_le_pow_left₀ (exp_pos t).le he' 2)
    (sub_le_sub_left (pow_le_pow_left₀ (h.amp_pos s).le (h.amp_mono hs.2.le) 2) 1) hn
    (sq_nonneg _)
  linarith only [hu, hl, exp_pos (t / 2), sq_nonneg (|K| * exp t)]

theorem coupling_bound (hβ : |β| ≤ 1 / 65536) (hb : 0 < |β|) (t : ℝ) :
    |coupling β K F Φ t| ≤ 3000000 * |β| * (1 + exp t) * (envelope t + |β * K| * exp t) := by
  rw [coupling, abs_mul, mul_comm 3000000, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb.le
  have hn : 0 ≤ 1 - K ^ 2 - amp F t ^ 2 := sub_nonneg.mpr (h.bound _ (exp_pos t))
  have hl := mul_nonneg (sq_nonneg (exp t)) hn
  have hh : exp t ^ 2 * (1 - K ^ 2 - amp F t ^ 2) ≤ exp t ^ 2 * (1 - amp F t ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg K]) (sq_nonneg _)
  have he : 0 ≤ (1 + exp t) * (|β * K| * exp t) := by positivity
  rcases le_total t 0 with ht | ht
  · rw [envelope, min_eq_left (exp_le_exp.mpr (by linarith))]
    have hs : |twist Φ t| ≤ exp t := by
      have := mul_le_mul hβ (pow_le_of_le_one (exp_pos t).le (exp_le_one_iff.mpr ht)
        (by decide : (2 : ℕ) ≠ 0)) (sq_nonneg _) (by norm_num)
      linarith only [this, h.twist_le t, exp_pos t]
    have hw := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at hw
    apply abs_le.mpr
    constructor <;> linarith only [he, hl, hh, hw, sq_nonneg (twist Φ t), exp_pos t,
      sq_nonneg (exp t), mul_nonneg (sq_nonneg (exp t)) (sq_nonneg (amp F t))]
  rw [envelope, min_eq_right (exp_le_exp.mpr (by linarith))]
  have he' : exp t * exp (-t / 2) = exp (t / 2) := by rw [← exp_add]; congr 1; ring
  have hk : (|K| * exp t) ^ 2 ≤ exp t * (|β * K| * exp t) := by
    rw [abs_mul]
    have hm := mul_le_mul_of_nonneg_right
      (show |K| ≤ |β| by linarith [h.wavenumber_small hβ hb, abs_nonneg K])
      (show 0 ≤ |K| * exp t ^ 2 by positivity)
    linarith only [hm]
  have hw := h.twist_sublinear hβ hb t
  have hd := h.deficit_sublinear hβ hb ht
  apply abs_le.mpr
  constructor <;> linarith only [hl, hh, he', hk, hw, hd, exp_pos (t / 2),
    exp_pos (-t / 2), sq_nonneg (twist Φ t), sq_nonneg (|K| * exp t),
    mul_nonneg (abs_nonneg (β * K)) (exp_pos t).le]

end IsRadialProfile
end SpiralWave.CGL
