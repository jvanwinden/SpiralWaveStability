/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Energy

/-! # Estimates on the coefficients at large radius -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate

def errorScale (β t : ℝ) : ℝ := 10 ^ 12 * (exp (-t / 2) + β ^ 2)

def decayScale (β K t : ℝ) : ℝ := |β * K| * exp t

theorem errorScale_pos (β t : ℝ) : 0 < errorScale β t := by unfold errorScale; positivity

theorem decayScale_nonneg (β K t : ℝ) : 0 ≤ decayScale β K t := by unfold decayScale; positivity

theorem errorScale_small {β t : ℝ} (hb : |β| ≤ 1 / 10 ^ 12) (ht : 200 ≤ t) :
    errorScale β t ≤ 1 / 1000 := by
  have he : (2 : ℝ) ^ 100 ≤ exp (t / 2) := by
    have hu : 2 ≤ exp 1 := by linarith [exp_one_gt_d9]
    refine (pow_le_pow_left₀ (by norm_num) hu 100).trans ?_
    rw [← exp_natCast_mul]
    exact exp_le_exp.mpr (by norm_num; linarith)
  have hl : exp (-t / 2) ≤ 1 / 2 ^ 100 := by
    rw [neg_div, exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) he
  unfold errorScale
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hs
  linarith only [hs, hl]

/-- The factor 1 + q in the coupling bounds permits q to grow without limit. -/
structure Exterior (B : Coeff) (β r q δ : ℝ) : Prop where
  radius : 1 ≤ r
  decay : 0 ≤ q
  scale : 0 < δ
  small : δ ≤ 1 / 1000
  parameter : |β| ≤ 1 / 10 ^ 12
  slope : |B.H| ≤ δ
  d : |B.d| ≤ δ * r
  e : |B.e| ≤ δ * r
  u : |B.u| ≤ δ * r
  v : |B.v| ≤ δ * r
  amplitude : 1 + q ^ 2 + r ^ 2 - δ * r ^ 2 ≤ B.U.re
  amplitude_im : |B.U.im| ≤ 2 * |β|
  phase : 1 + q ^ 2 - δ ≤ B.V.re
  phase_im : |B.V.im| ≤ 2 * |β|
  phase_error : ‖B.V - exponent β ^ 2‖ ≤ q ^ 2 + δ
  R : ‖B.R‖ ≤ δ * r * (1 + q)
  S : ‖B.S‖ ≤ δ * r * (1 + q)

theorem Exterior.transpose {B : Coeff} {β r q δ : ℝ} (h : Exterior B β r q δ) :
    Exterior B.transpose β r q δ :=
  ⟨h.radius, h.decay, h.scale, h.small, h.parameter, h.slope, h.e, h.d, h.v, h.u, h.amplitude,
    h.amplitude_im, h.phase, h.phase_im, h.phase_error, h.S, h.R⟩

variable {β K t : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile β K F Φ)
  (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 12) (ht : 200 ≤ t)

include h hb hs ht

private theorem exterior_slope : logSlope F t ≤ errorScale β t / 2 := by
  let T := 1 / 16 / |β|
  have he : exp (-2 * T) ≤ 1024 * β ^ 2 := by
    have hu := IsRadialProfile.exp_scale hb
    rw [sq_abs] at hu
    refine (exp_le_exp.mpr (show -2 * T ≤ -T by linarith [show 0 < T by unfold T; positivity])).trans ?_
    rwa [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  have he' : exp (-2 * t) ≤ exp (-t / 2) := exp_le_exp.mpr (by linarith)
  have he₆ : exp 6 ≤ 729 := by
    have hu := pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 3 by linarith [exp_one_lt_d9]) 6
    rw [← exp_natCast_mul] at hu
    norm_num at hu
    exact hu
  have hT : |β| * T ≤ 1 / 16 := (mul_div_cancel₀ _ hb.ne').le
  refine (h.logSlope_decay (by linarith) hT (by linarith : 6 ≤ t)).trans ?_
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le he₆ 2)
    zero_le_two) (add_le_add he' he) (by positivity) (by norm_num)
  unfold errorScale
  linarith only [hu, sq_nonneg β, exp_pos (-t / 2)]

private theorem exterior_twist : |twist Φ t| ≤ errorScale β t * exp t / 100 := by
  have hw := h.twist_sublinear (by linarith) hb t
  have hk := h.wavenumber_quadratic (by linarith) hb
  have hx : |twist Φ t| ≤ 131073 * exp (t / 2) + 6 * (|K| * exp t) := by
    have ha := one_le_exp (show 0 ≤ t / 2 by linarith)
    have hh := mul_le_mul_of_nonneg_right ha (exp_pos (t / 2)).le
    nlinarith only [hw, hh, sq_abs (twist Φ t), sq_nonneg (|K| * exp t),
      mul_nonneg (exp_pos (t / 2)).le (mul_nonneg (abs_nonneg K) (exp_pos t).le),
      abs_nonneg (twist Φ t), exp_pos (t / 2), mul_nonneg (abs_nonneg K) (exp_pos t).le]
  have he : exp (-t / 2) * exp t = exp (t / 2) := by rw [← exp_add]; congr 1; ring
  unfold errorScale
  linarith only [he, hx, mul_le_mul_of_nonneg_right hk (exp_pos t).le,
    mul_nonneg (sq_nonneg β) (exp_pos t).le, exp_pos (t / 2)]

private theorem exterior_coupling :
    |coupling β K F Φ t| ≤ errorScale β t * exp t * (1 + decayScale β K t) / 100 := by
  have hw := h.twist_sublinear (by linarith) hb t
  have hf := h.deficit_sublinear (by linarith) hb (by linarith : 0 ≤ t)
  have hl : 0 ≤ exp t ^ 2 * (1 - K ^ 2 - amp F t ^ 2) :=
    mul_nonneg (sq_nonneg (exp t)) (sub_nonneg.mpr (h.bound _ (exp_pos t)))
  have hu := mul_nonneg (sq_nonneg (exp t)) (sq_nonneg K)
  rw [coupling, abs_mul]
  have hx : |exp t ^ 2 * (1 - K ^ 2 - amp F t ^ 2) - 2 * twist Φ t ^ 2| ≤
      2000000 * exp (t / 2) + 300 * (|K| * exp t) ^ 2 := by
    apply abs_le.mpr
    constructor <;> linarith only [hw, hf, hl, hu, exp_pos (t / 2),
      sq_nonneg (twist Φ t), sq_nonneg (|K| * exp t)]
  have hk := h.wavenumber_quadratic (by linarith) hb
  have he : exp (-t / 2) * exp t = exp (t / 2) := by rw [← exp_add]; congr 1; ring
  unfold errorScale decayScale
  rw [abs_mul]
  linarith only [mul_le_mul_of_nonneg_left hx hb.le, he, exp_pos (t / 2),
    mul_le_mul_of_nonneg_right hs (exp_pos (t / 2)).le,
    mul_le_mul_of_nonneg_right hk (show 0 ≤ |β| * |K| * exp t ^ 2 by positivity),
    show 0 ≤ β ^ 2 * exp t by positivity,
    show 0 ≤ β ^ 2 * |β| * |K| * exp t ^ 2 by positivity,
    show 0 ≤ exp (-t / 2) * |β| * |K| * exp t ^ 2 by positivity]

omit h hb ht in
private theorem exterior_entries {r q δ f P w Y R : ℝ} (hr : 1 ≤ r) (hq : 0 ≤ q)
    (hqr : q ≤ r) (hd : 0 < δ) (hd' : δ ≤ 1 / 1000) (he₁ : 1 ≤ δ * r * (1 + q) / 100)
    (hdβ : 40 * β ^ 2 ≤ δ)
    (hf : 1 ≤ 2 * f ^ 2) (hp : 0 ≤ P) (hp' : P ≤ δ / 2)
    (hw : |w| ≤ δ * r / 100) (hy : |Y| ≤ 4 * (1 + q)) (hc : |R| ≤ δ * r * (1 + q) / 100) :
    let a := 1 + β ^ 2
    let V := exponent β ^ 2 + Complex.ofReal (q ^ 2 - a * β ^ 2 * P ^ 2)
    let U := V + Complex.ofReal (2 * r ^ 2 * f ^ 2 - 4 * a * w ^ 2 - 4 * β * w * Y) +
      4 * Complex.I * β
    Exterior ⟨a * P, 0, 4 * β * w, 2 * a * w, 2 * w, U, V, 2 * Complex.I -
      Complex.ofReal (2 * w * Y), -(2 * a : ℝ) * (Complex.I + Complex.ofReal (R + w * Y))⟩
      β r q δ := by
  intro a V U
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 2 := by unfold a; linarith
  have hr' : 0 ≤ r := by linarith
  have hb' : |β| ≤ 1 := by linarith
  have he : a * β ^ 2 * P ^ 2 ≤ 2 * β ^ 2 := by
    refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp (by linarith))).trans ?_
    gcongr
  have hv : V.re = 1 - β ^ 2 + (q ^ 2 - a * β ^ 2 * P ^ 2) ∧ V.im = -(2 * β) := by
    simp [V, exponent, sq, Complex.mul_re, Complex.mul_im]
    ring
  have hu : U.re = V.re + (2 * r ^ 2 * f ^ 2 - 4 * a * w ^ 2 - 4 * β * w * Y) ∧
      U.im = V.im + 4 * β := by
    simp [U, sq, Complex.mul_re, Complex.mul_im]
  have hwY : |w * Y| ≤ δ * r * (1 + q) / 25 := by
    rw [abs_mul]
    linarith only [mul_le_mul hw hy (abs_nonneg _) (by positivity)]
  refine ⟨hr, hq, hd, hd', hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change |a * P| ≤ _
    rw [abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ha' hp, hp']
  · change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    positivity
  · change |4 * β * w| ≤ _
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith only [hw, mul_le_mul_of_nonneg_right hb' (abs_nonneg w), abs_nonneg w]
  · change |2 * a * w| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * a)]
    linarith only [hw, mul_le_mul_of_nonneg_right ha' (abs_nonneg w), abs_nonneg w]
  · change |2 * w| ≤ _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hw, abs_nonneg w]
  · change _ ≤ U.re
    rw [hu.1, hv.1]
    have hn : w ^ 2 ≤ δ * r ^ 2 / 100 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) hw 2
      rw [sq_abs] at hh
      linarith only [hh, mul_le_mul_of_nonneg_right hd' (show 0 ≤ δ * r ^ 2 by positivity),
        show 0 ≤ δ * r ^ 2 by positivity]
    have hm : β * w * Y ≤ δ * r ^ 2 * 2 / 25 := by
      rw [mul_assoc]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      linarith only [mul_le_mul hb' hwY (abs_nonneg _) zero_le_one,
        mul_le_mul_of_nonneg_left (show 1 + q ≤ 2 * r by linarith) (mul_nonneg hd.le hr')]
    linarith only [hm, hn, mul_le_mul_of_nonneg_right ha' (sq_nonneg w), he,
      mul_le_mul_of_nonneg_left hf (sq_nonneg r), hdβ, sq_nonneg β,
      le_mul_of_one_le_right hd.le (one_le_pow₀ hr (n := 2))]
  · change |U.im| ≤ _
    rw [hu.2, hv.2, show -(2 * β) + 4 * β = 2 * β by ring, abs_mul, abs_of_pos zero_lt_two]
  · change _ ≤ V.re
    rw [hv.1]
    linarith only [he, hdβ, sq_nonneg β]
  · change |V.im| ≤ _
    rw [hv.2, abs_neg, abs_mul, abs_of_pos zero_lt_two]
  · change ‖V - _‖ ≤ _
    rw [show V - exponent β ^ 2 = ↑(q ^ 2 - a * β ^ 2 * P ^ 2) by unfold V; ring,
      Complex.norm_real, norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [sq_nonneg q, sq_nonneg β],
      by linarith [show 0 ≤ a * β ^ 2 * P ^ 2 by positivity]⟩
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real, norm_eq_abs, mul_assoc,
      abs_mul, abs_of_pos zero_lt_two]
    linarith only [he₁, hwY]
  rw [norm_mul, norm_neg, Complex.norm_real, norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * a)]
  refine (mul_le_mul (by linarith : 2 * a ≤ 4) (norm_add_le _ _) (norm_nonneg _)
    (by norm_num)).trans ?_
  rw [Complex.norm_I, Complex.norm_real, norm_eq_abs]
  linarith only [he₁, hc, hwY, abs_add_le R (w * Y)]

theorem exterior (side : Side) :
    Exterior (coeff side β K F Φ t) β (exp t) (decayScale β K t) (errorScale β t) := by
  have hr := one_le_exp (show 0 ≤ t by linarith)
  have hq := decayScale_nonneg β K t
  have hqr : decayScale β K t ≤ exp t := by
    unfold decayScale
    apply mul_le_of_le_one_left (exp_pos _).le
    rw [abs_mul]
    have hk := h.wavenumber_small (by linarith) hb
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith : |β| ≤ 1)).trans (by linarith)
  have h₁ : 1 ≤ errorScale β t * exp t * (1 + decayScale β K t) / 100 := by
    have he : exp (-t / 2) * exp t = exp (t / 2) := by rw [← exp_add]; congr 1; ring
    have hl := le_mul_of_one_le_right (mul_nonneg (errorScale_pos β t).le (exp_pos t).le)
      (le_add_of_nonneg_right hq : 1 ≤ 1 + decayScale β K t)
    unfold errorScale at hl ⊢
    linarith only [he, hl, one_le_exp (show 0 ≤ t / 2 by linarith),
      mul_nonneg (sq_nonneg β) (exp_pos t).le]
  have h₂ : 40 * β ^ 2 ≤ errorScale β t := by
    unfold errorScale
    linarith only [sq_nonneg β, exp_pos (-t / 2)]
  have hf : 1 ≤ 2 * amp F t ^ 2 := by
    nlinarith [(h.amp_six (by linarith)).trans (h.amp_mono (by linarith : 6 ≤ t))]
  have hy : |momentum β F Φ t| ≤ 4 * (1 + decayScale β K t) := by
    rw [abs_of_nonneg (h.momentum_nonneg t)]
    exact h.momentum_upper (by linarith) (by linarith)
  have hp := exterior_entries hs hr hq hqr (errorScale_pos _ _) (errorScale_small hs ht)
    h₁ h₂ hf (h.slope_nonneg t) (exterior_slope h hb hs ht) (exterior_twist h hb hs ht)
    hy (exterior_coupling h hb hs ht)
  rw [show decayScale β K t ^ 2 = (β * K) ^ 2 * exp t ^ 2 by
    rw [decayScale, mul_pow, sq_abs]] at hp
  cases side
  · exact hp
  exact hp.transpose

end SpiralWave.CGL.Core.Translation
