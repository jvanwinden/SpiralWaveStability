/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Calculus.DifferentialBarrier

/-!
# A tangency cannot be followed by a second contact

Write `p = r F'` and `w = -r Φ'` for positive twist. At a tangency of
`p` with zero, freeze the amplitude at its value `A`. Integrating the
angular equation with this constant amplitude gives an explicit quadratic.
Its centrifugal term is strictly increasing past the tangency.

A comparison for the angular flux, corrected by the increase in amplitude
and its radial derivative, shows that the true radial acceleration is
strictly positive at any later zero of `p`.
-/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Shooting
open Set

variable {s r b L A u : ℝ}

/-- Angular momentum from a constant amplitude, starting with `w(s) = u`. -/
private def frozen (s b L A u r : ℝ) :=
  u + b * (L - A ^ 2) * (r ^ 2 - s ^ 2) / 2

private theorem frozen_gt (hs : 0 < s) (hr : s < r)
    (hu : 0 ≤ u) (hD : 1 + u ^ 2 = s ^ 2 * (1 - A ^ 2))
    (hD' : 1 - A ^ 2 ≤ b * (L - A ^ 2) * u) :
    Real.sqrt (r ^ 2 * (1 - A ^ 2) - 1) < frozen s b L A u r := by
  have hd : 0 < 1 - A ^ 2 := pos_of_mul_pos_right
    (hD ▸ (show 0 < 1 + u ^ 2 by positivity)) (sq_nonneg s)
  have hc := pos_of_mul_pos_left (hd.trans_le hD') hu
  have hx := sub_pos.mpr (pow_lt_pow_left₀ hr hs.le (by decide : 2 ≠ 0))
  have hz : 0 < b * (L - A ^ 2) * (r ^ 2 - s ^ 2) / 2 := by positivity
  apply (Real.sqrt_lt' (add_pos_of_nonneg_of_pos hu hz)).mpr
  linarith only [hD, mul_le_mul_of_nonneg_left hD' hx.le, sq_pos_of_pos hz]

/-- Comparison with the frozen momentum, allowing a nonnegative error
`e` in the lower bound for the flux. -/
private theorem acceleration_bound {f p w e : ℝ}
    (hs : 0 < s) (hr : s < r) (ha : 9 / 10 ≤ A) (ha' : 99 / 100 ≤ A ^ 2)
    (hf : A ≤ f) (hf' : f ≤ 1) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hu : 0 ≤ u) (hD : 1 + u ^ 2 = s ^ 2 * (1 - A ^ 2))
    (hD' : 1 - A ^ 2 ≤ b * (L - A ^ 2) * u)
    (hflux : A ^ 2 * frozen s b L A u r ≤ f ^ 2 * w + p + r * (f - A) + e) :
    r ^ 2 * (f - A) - r * (p + e) / 4 <
      f * (1 + w ^ 2 - r ^ 2 * (1 - f ^ 2)) := by
  let δ := Real.sqrt (r ^ 2 * (1 - A ^ 2) - 1)
  have hr₀ := hs.trans hr
  have hf₀ : 0 < f := by linarith
  have hδ₀ : 0 < δ := by
    have hd : 0 < 1 - A ^ 2 := pos_of_mul_pos_right
      (hD ▸ (show 0 < 1 + u ^ 2 by positivity)) (sq_nonneg s)
    apply Real.sqrt_pos.mpr
    linarith only [hD, sq_nonneg u, mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hr hs.le (by decide : 2 ≠ 0)) hd]
  have hδ := hδ₀.le
  have hδ₂ : r ^ 2 * (1 - A ^ 2) - 1 ≤ δ ^ 2 := by
    unfold δ
    rw [Real.sq_sqrt']
    exact le_max_left _ _
  have hδr : δ < r / 10 := by
    apply (Real.sqrt_lt' (by positivity : 0 < r / 10)).mpr
    linarith only [mul_le_mul_of_nonneg_left ha' (sq_nonneg r)]
  have hδf : 2 * δ ≤ r * f / 4 := by
    linarith only [hδr, mul_le_mul_of_nonneg_left (ha.trans hf) hr₀.le, hr₀]
  have hbase := mul_lt_mul_of_pos_left (frozen_gt hs hr hu hD hD')
    (show 0 < A ^ 2 by linarith)
  have hstep : f ^ 2 * (δ - w) < 2 * r * (f - A) + p + e := by
    have hinc : (f + A) * δ ≤ r :=
      calc
        _ ≤ 2 * (r / 10) := mul_le_mul (by linarith) hδr.le hδ (by norm_num)
        _ ≤ r := by linarith
    change A ^ 2 * δ < _ at hbase
    linarith only [hbase, hflux, mul_le_mul_of_nonneg_right hinc (sub_nonneg.mpr hf)]
  have hdiff : f * (δ ^ 2 - w ^ 2) < r * (2 * r * (f - A) + p + e) / 4 := by
    apply lt_of_mul_lt_mul_left _ hf₀.le
    have hn : 0 ≤ 2 * r * (f - A) + p + e :=
      add_nonneg (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hf)) hp) he
    have h₂ := mul_le_mul_of_nonneg_right hδf hn
    linarith only [h₂, mul_lt_mul_of_pos_left hstep (mul_pos zero_lt_two hδ₀), sq_nonneg (f * (δ - w))]
  have hl : 3 / 2 ≤ f * (f + A) := by
    have h₀ : 9 / 10 ≤ f := ha.trans hf
    nlinarith
  linarith only [hdiff, mul_le_mul_of_nonneg_left hδ₂ hf₀.le,
    mul_le_mul_of_nonneg_right hl (mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hf))]

private theorem flux_loss {f : ℝ} (hb : b ∈ Icc 0 (1 / 10)) (hL : 0 ≤ L)
    (ha : 0 ≤ A) (hf : A ≤ f) (hf' : f ≤ 1) :
    -(f - A) ≤ b * (f ^ 2 * (L - f ^ 2) - A ^ 2 * (L - A ^ 2)) := by
  have h₁ : b * ((f + A) * (f ^ 2 + A ^ 2 - L)) ≤ 1 := by
    have h₂ : (f + A) * (f ^ 2 + A ^ 2 - L) ≤ 2 * 2 :=
      mul_le_mul_of_nonneg_left (show f ^ 2 + A ^ 2 - L ≤ 2 by nlinarith) (by linarith : 0 ≤ f + A)
        |>.trans (mul_le_mul_of_nonneg_right (by linarith) (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left h₂ hb.1, hb.2]
  linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hf)]

variable {F p w : ℝ → ℝ} {t : ℝ}

/-- At a zero of the slope which is also a zero of its derivative,
the centrifugal term must start increasing. The next zero, if any,
has strictly positive acceleration. Here `p = r F'` and `w = -r Φ'`. -/
theorem after_contact (hb : b ∈ Icc 0 (1 / 10)) (hL : 0 ≤ L)
    (hs : 0 < s) (ht : s < t)
    (ha : 9 / 10 ≤ F s) (ha' : 99 / 100 ≤ F s ^ 2)
    (hf : ∀ r ∈ Icc s t, F s ≤ F r ∧ F r ≤ 1)
    (hp : ∀ r ∈ Icc s t, 0 ≤ p r)
    (hd : ∀ r ∈ Icc s t, HasDerivAt F (p r / r) r)
    (hr : ∀ r ∈ Icc s t, HasDerivAt p
      (F r * (1 + w r ^ 2 - r ^ 2 * (1 - F r ^ 2)) / r) r)
    (hw : ∀ r ∈ Icc s t, HasDerivAt (fun x ↦ F x ^ 2 * w x)
      (b * r * F r ^ 2 * (L - F r ^ 2)) r)
    (hu : 0 ≤ w s) (hD : 1 + w s ^ 2 = s ^ 2 * (1 - F s ^ 2))
    (hD' : 1 - F s ^ 2 ≤ b * (L - F s ^ 2) * w s)
    (hps : p s = 0) (hpt : p t = 0) : 0 < deriv p t := by
  let G (x : ℝ) := F x ^ 2 * w x + p x + x * (F x - F s) -
    F s ^ 2 * frozen s b L (F s) (w s) x
  have hg (x : ℝ) (hx : x ∈ Icc s t) : HasDerivAt G
      (b * x * F x ^ 2 * (L - F x ^ 2) +
        F x * (1 + w x ^ 2 - x ^ 2 * (1 - F x ^ 2)) / x +
        (F x - F s + p x) - F s ^ 2 * (b * (L - F s ^ 2) * x)) x := by
    have hz : 0 < x := hs.trans_le hx.1
    have hc : HasDerivAt (frozen s b L (F s) (w s))
        (b * (L - F s ^ 2) * x) x := by
      unfold frozen
      convert (((((hasDerivAt_id' x).fun_pow 2).sub_const (s ^ 2)).const_mul
        (b * (L - F s ^ 2))).div_const 2).const_add (w s) using 1
      norm_num
      ring
    have hf' := (hasDerivAt_id' x).fun_mul ((hd x hx).sub_const (F s))
    rw [one_mul, mul_div_cancel₀ _ hz.ne'] at hf'
    exact (((hw x hx).fun_add (hr x hx)).fun_add hf').fun_sub (hc.const_mul (F s ^ 2))
  have hG : 0 ≤ G t := by
    refine nonneg_of_deriv_ge_on_neg ht.le (by simp [G, hps, frozen])
      (fun r hx ↦ (hg r hx).continuousAt.continuousWithinAt) ?_
    intro r hr' hneg
    have hpos := hs.trans hr'.1
    have hx := Ioo_subset_Icc_self hr'
    obtain ⟨hl, hh⟩ := hf r hx
    refine ⟨(hg _ hx).differentiableAt, ?_⟩
    rw [(hg _ hx).deriv]
    have hacc := acceleration_bound (w := w r) hs hr'.1 ha ha' hl hh (hp r hx)
      (neg_nonneg.mpr hneg.le) hu hD hD' (by unfold G; linarith)
    have hflux := flux_loss hb hL (by linarith) hl hh
    apply lt_of_mul_lt_mul_left _ hpos.le
    conv_rhs => rw [mul_sub, mul_add, mul_add, mul_div_cancel₀ _ hpos.ne']
    linarith only [hacc, mul_le_mul_of_nonneg_left hflux (sq_nonneg r),
      mul_nonneg hpos.le (hp _ hx), mul_nonpos_of_nonneg_of_nonpos hpos.le hneg.le,
      mul_nonneg hpos.le (sub_nonneg.mpr hl)]
  have he := right_mem_Icc.mpr ht.le
  obtain ⟨hl, hh⟩ := hf t he
  have hacc := acceleration_bound (w := w t) hs ht ha ha' hl hh (hp t he)
    (le_refl 0) hu hD hD' (by unfold G at hG; linarith)
  rw [(hr t he).deriv]
  apply div_pos _ (hs.trans ht)
  rw [hpt] at hacc
  linarith only [hacc, mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hl)]

end SpiralWave.CGL.Shooting
