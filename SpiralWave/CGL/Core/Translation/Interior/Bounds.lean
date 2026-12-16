/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Interior.Motion

/-! # Global error bounds after removal of the singular angular part -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate

variable {β K : ℝ} {F Φ : ℝ → ℝ} {X : ℝ → State} {side : Side} {ν : ℂ} {f : ℝ → Pair}

private theorem residual_bound (side : Side) {a b c d B : ℝ} (ha : |a| ≤ B)
    (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B) (x : Pair) :
    ‖residual side a b c d x‖ ≤ 2 * B * ‖x‖ := by
  have he {u v : ℝ} (hu : |u| ≤ B) (hv : |v| ≤ B) :
      ‖(u : ℂ) * x.1 + (v : ℂ) * x.2‖ ≤ 2 * B * ‖x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs,
      mul_assoc, two_mul]
    have hn := (abs_nonneg _).trans ha
    gcongr
    · exact norm_fst_le _
    exact norm_snd_le _
  rw [Prod.norm_def]
  cases side
  · exact max_le (he ha hb) (he hc hd)
  exact max_le (he ha hc) (he hb hd)

private theorem kinetic (side : Side) (hb : |β| ≤ 1) (t : ℝ) :
    let B := coeff side β K F Φ t
    ∀ x : Pair, ‖B.velocity x‖ ≤ 4 * |twist Φ t| * ‖x‖ ∧
      ‖B.drag x‖ ≤ 8 * |twist Φ t| * ‖x‖ := by
  intro B x
  have ha : |4 * β * twist Φ t| ≤ 4 * |twist Φ t| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    gcongr
    linarith
  have hc : |2 * (1 + β ^ 2) * twist Φ t| ≤ 4 * |twist Φ t| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (1 + β ^ 2))]
    gcongr
    nlinarith [sq_abs β, abs_nonneg β]
  have hd : |2 * twist Φ t| ≤ 4 * |twist Φ t| := by
    rw [abs_mul, abs_of_pos zero_lt_two]
    gcongr
    norm_num
  have hz : |(0 : ℝ)| ≤ 4 * |twist Φ t| := by rw [abs_zero]; positivity
  have he : |B.d| ≤ 4 * |twist Φ t| ∧ |B.e| ≤ 4 * |twist Φ t| ∧
      |B.u| ≤ 4 * |twist Φ t| ∧ |B.v| ≤ 4 * |twist Φ t| := by
    cases side
    · exact ⟨hz, ha, hc, hd⟩
    exact ⟨ha, hz, hd, hc⟩
  have hu {a : ℝ} (h : |a| ≤ 4 * |twist Φ t|) {z : ℂ} (hz : ‖z‖ ≤ ‖x‖) :
      ‖(a : ℂ) * z‖ ≤ 4 * |twist Φ t| * ‖x‖ := by
    rw [norm_mul, Complex.norm_real, norm_eq_abs]
    gcongr
  rw [Prod.norm_def (B.velocity x), Prod.norm_def (B.drag x)]
  refine ⟨max_le (hu he.1 (norm_fst_le x)) (hu he.2.2.1 (norm_fst_le x)), max_le ?_ ?_⟩
  · change ‖-(B.e * x.1 + B.v * x.2)‖ ≤ _
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    linarith only [hu he.2.1 (norm_fst_le x), hu he.2.2.2 (norm_snd_le x)]
  change ‖(0 : ℂ)‖ ≤ _
  rw [norm_zero]
  positivity

variable (h : IsRadialProfile β K F Φ) (hb : |β| ≤ 1 / 65536)
include h hb

private theorem remainder_bound (side : Side) (t : ℝ) (x : Pair) :
    ‖remainder side β K F Φ t x‖ ≤ 200 * exp t ^ 2 * ‖x‖ := by
  have hb' : |β| ≤ 1 := by linarith
  have hw := (h.twist_le t).trans (mul_le_of_le_one_left (sq_nonneg _) hb')
  have hw' : twist Φ t ^ 2 ≤ exp t ^ 2 := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) (h.twist_quarter hb t) 2
    rw [sq_abs] at hu
    linarith only [hu, sq_nonneg (exp t)]
  have he : 0 ≤ 1 - K ^ 2 - amp F t ^ 2 := sub_nonneg.mpr (h.bound _ (exp_pos t))
  have hf : exp t ^ 2 * amp F t ^ 2 ≤ exp t ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (h.amp_pos t).le (h.amp_le t))
  have hk : (β * K) ^ 2 * exp t ^ 2 ≤ exp t ^ 2 := by
    rw [mul_pow]
    have hh := pow_le_pow_left₀ (abs_nonneg _) hb' 2
    rw [sq_abs, one_pow] at hh
    exact mul_le_of_le_one_left (sq_nonneg _) ((mul_le_of_le_one_left (sq_nonneg _) hh).trans
      (by linarith [sq_nonneg (amp F t)]))
  have ha : 1 + β ^ 2 ≤ 2 := by nlinarith [abs_nonneg β, sq_abs β]
  have hy : |twist Φ t * momentum β F Φ t| ≤ 5 * exp t ^ 2 := by
    rw [abs_mul, abs_of_nonneg (h.momentum_nonneg t)]
    have hu : momentum β F Φ t ≤ |twist Φ t| + 4 := by
      unfold momentum
      rw [← abs_of_nonneg (h.twist_nonneg t), abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hb')
        ((mul_le_of_le_one_left (h.slope_nonneg t) (by linarith)).trans (h.logSlope_le_four hb t))
    linarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg (twist Φ t)), hw, hw', sq_abs (twist Φ t)]
  have hc : |coupling β K F Φ t| ≤ 3 * exp t ^ 2 := by
    rw [coupling, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hb').trans ?_
    apply abs_le.mpr
    constructor <;> linarith only [hw', sq_nonneg (twist Φ t), sq_nonneg (exp t),
      mul_nonneg (sq_nonneg (exp t)) he, mul_nonneg (sq_nonneg (exp t)) (sq_nonneg K),
      mul_nonneg (sq_nonneg (exp t)) (sq_nonneg (amp F t))]
  have hv : |(β * K) ^ 2 * exp t ^ 2 +
      (1 + β ^ 2) * (twist Φ t ^ 2 - exp t ^ 2 * (1 - amp F t ^ 2))| ≤ 5 * exp t ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (β * K) ^ 2 * exp t ^ 2), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 + β ^ 2)]
    have hu : |twist Φ t ^ 2 - exp t ^ 2 * (1 - amp F t ^ 2)| ≤ 2 * exp t ^ 2 := by
      apply abs_le.mpr
      constructor <;> linarith only [hf, hw', sq_nonneg (twist Φ t), sq_nonneg (exp t),
        mul_nonneg (sq_nonneg (exp t)) (sq_nonneg (amp F t))]
    linarith only [hk, mul_le_mul ha hu (abs_nonneg _) zero_le_two]
  unfold remainder
  refine le_trans (residual_bound side (B := 100 * exp t ^ 2) ?_ ?_ ?_ ?_ x) (le_of_eq (by ring))
  · have hh : |β * (twist Φ t * momentum β F Φ t)| ≤ 5 * exp t ^ 2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hb').trans hy
    replace hh := abs_le.mp hh
    apply abs_le.mpr
    constructor <;> linarith only [hh.1, hh.2, (abs_le.mp hv).1, (abs_le.mp hv).2, hf,
      mul_le_mul ha hw' (sq_nonneg _) zero_le_two, sq_nonneg (exp t),
      mul_nonneg (sq_nonneg (exp t)) (sq_nonneg (amp F t)),
      mul_nonneg (by positivity : 0 ≤ 1 + β ^ 2) (sq_nonneg (twist Φ t))]
  · rw [abs_neg, mul_assoc, abs_mul, abs_of_pos zero_lt_two]
    linarith only [hy, sq_nonneg (exp t)]
  · rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (1 + β ^ 2))]
    have hu := abs_add_le (coupling β K F Φ t) (twist Φ t * momentum β F Φ t)
    linarith only [mul_le_mul (by linarith : 2 * (1 + β ^ 2) ≤ 4)
      (hu.trans (add_le_add hc hy)) (abs_nonneg _) (by norm_num), sq_nonneg (exp t)]
  linarith only [hv, sq_nonneg (exp t)]

theorem Solution.interior_errors (m : Solution side β K F Φ ν X f) (t : ℝ) :
    let Y := interior side β F X t
    ∃ a b : Pair, HasDerivAt (interior side β F X)
      (Y.2 + a, angular side Y.1 + (ν * (exp t : ℂ) ^ 2) • Y.1 + b +
        (exp t : ℂ) ^ 2 • shear side β (f t)) t ∧
      ‖a‖ ≤ 16 * exp t * ‖Y.1‖ ∧ ‖a‖ ≤ 16 * exp t ^ 2 * ‖Y.1‖ ∧
      ‖b‖ ≤ 2000 * exp t ^ 2 * ‖Y.1‖ + 32 * exp t * ‖Y.2‖ := by
  intro Y
  let B := coeff side β K F Φ t
  refine ⟨_, _, m.motion h t, ?_⟩
  have hb' : |β| ≤ 1 := by linarith
  have h₁ : ‖(X t).1‖ ≤ 2 * ‖Y.1‖ := shear_lower side hb' _
  have hs : ‖(slope β F t : ℂ)‖ ≤ 8 := by
    rw [Complex.norm_real, norm_eq_abs]
    exact slope_bound h hb t
  have h₂ : ‖(X t).2‖ ≤ 2 * ‖Y.2‖ + 16 * ‖Y.1‖ := by
    have hu : ‖(X t).2 + (slope β F t : ℂ) • (X t).1‖ ≤ 2 * ‖Y.2‖ := shear_lower side hb' _
    have hv := norm_sub_le ((X t).2 + (slope β F t : ℂ) • (X t).1) ((slope β F t : ℂ) • (X t).1)
    rw [add_sub_cancel_right, norm_smul] at hv
    linarith only [hu, hv, mul_le_mul hs h₁ (norm_nonneg _) (by norm_num)]
  have hw := (h.twist_le t).trans (mul_le_of_le_one_left (sq_nonneg _) hb')
  have hw' : |twist Φ t| ≤ exp t := by linarith only [h.twist_quarter hb t, exp_pos t]
  have hv : ‖B.velocity (X t).1‖ ≤ 8 * |twist Φ t| * ‖Y.1‖ := by
    refine (kinetic (K := K) (F := F) (Φ := Φ) side hb' t (X t).1).1.trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg (twist Φ t))]
  have he := (shear_bound side hb' (B.velocity (X t).1)).trans
    (mul_le_mul_of_nonneg_left hv zero_le_two)
  refine ⟨by linarith only [he, mul_le_mul_of_nonneg_right hw' (norm_nonneg Y.1)],
    by linarith only [he, mul_le_mul_of_nonneg_right hw (norm_nonneg Y.1)], ?_⟩
  have hu : ‖B.drag (X t).2‖ ≤ 16 * exp t * ‖Y.2‖ + 128 * exp t ^ 2 * ‖Y.1‖ := by
    refine (kinetic (K := K) (F := F) (Φ := Φ) side hb' t (X t).2).2.trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₂ (abs_nonneg (twist Φ t)),
      mul_le_mul_of_nonneg_right hw' (norm_nonneg Y.2), mul_le_mul_of_nonneg_right hw (norm_nonneg Y.1)]
  refine (shear_bound side hb' _).trans ?_
  unfold acceleration
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add_left (norm_add_le _ _) _)) zero_le_two).trans ?_
  rw [norm_smul]
  linarith only [hu, remainder_bound h hb side t (X t).1,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg (exp t)), mul_le_mul hs hv (norm_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_right hw (norm_nonneg Y.1),
    mul_nonneg (sq_nonneg (exp t)) (norm_nonneg Y.1)]

end SpiralWave.CGL.Core.Translation
