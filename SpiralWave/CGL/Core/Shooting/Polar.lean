/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Shooting.Initial
public import SpiralWave.CGL.Core.Segment
public import SpiralWave.General.Topology.Shooting

/-! # Polar variables for the regular initial value problem

The contact functions use polynomial expressions in the solution and its
derivative. Only on admissible intervals do we divide by the solution.
-/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Shooting
open Complex Filter Function Set
open scoped ComplexConjugate ContDiff Topology

variable (Y : ℝ → ℂ)

def amplitude (r : ℝ) := r * ‖Y (r ^ 2)‖

/-- The normalized radial derivative of the degree-one profile. -/
def logSlope (r : ℝ) : ℂ :=
  1 + 2 * ↑(r ^ 2) * (deriv Y (r ^ 2) / Y (r ^ 2))

def slope (r : ℝ) := amplitude Y r * (logSlope Y r).re

def twist (r : ℝ) := -(logSlope Y r).im

def growth (r : ℝ) :=
  ‖Y (r ^ 2)‖ ^ 2 + 2 * r ^ 2 * (deriv Y (r ^ 2) * conj (Y (r ^ 2))).re

def gap (L r : ℝ) := L - amplitude Y r ^ 2

def curvature (r : ℝ) :=
  (1 - r ^ 2 * (1 - amplitude Y r ^ 2)) * (‖Y (r ^ 2)‖ ^ 2) ^ 2 +
    (2 * r ^ 2 * (deriv Y (r ^ 2) * conj (Y (r ^ 2))).im) ^ 2

variable {Y} {b a L R : ℝ}

private theorem normalized_deriv {z y : ℂ} (hz : z ≠ 0) :
    y / z * ↑(‖z‖ ^ 2) = y * conj z := by
  rw [← normSq_eq_norm_sq, ← mul_conj, ← mul_assoc, div_mul_cancel₀ _ hz]

private theorem growth_eq {r : ℝ} (hn : Y (r ^ 2) ≠ 0) :
    growth Y r = (logSlope Y r).re * ‖Y (r ^ 2)‖ ^ 2 := by
  unfold growth logSlope
  rw [← normalized_deriv hn]
  simp only [add_re, one_re, mul_re, mul_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat]
  ring

theorem curvature_eq {r : ℝ} (hn : Y (r ^ 2) ≠ 0) :
    curvature Y r = 0 ↔
      1 + twist Y r ^ 2 = r ^ 2 * (1 - amplitude Y r ^ 2) := by
  have he : curvature Y r = (1 + twist Y r ^ 2 - r ^ 2 * (1 - amplitude Y r ^ 2)) *
      (‖Y (r ^ 2)‖ ^ 2) ^ 2 := by
    unfold curvature twist logSlope
    rw [← normalized_deriv hn]
    simp only [add_im, one_im, mul_re, mul_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat]
    ring
  rw [he, mul_eq_zero, or_iff_left (pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))),
    sub_eq_zero]

namespace IsShot

variable (h : IsShot b a L Y)
include h

theorem ratio_limit (ha : 0 < a) :
    Tendsto (fun r ↦ amplitude Y r / r) (𝓝[>] 0) (𝓝 a) := by
  have hc : Continuous (fun r : ℝ ↦ ‖Y (r ^ 2)‖) :=
    (h.smooth.continuous.comp (continuous_id'.pow 2)).norm
  have he : ‖Y ((0 : ℝ) ^ 2)‖ = a := by
    simp [h.initial, norm_real, Real.norm_eq_abs, abs_of_pos ha]
  refine (he ▸ hc.continuousWithinAt (x := 0) (s := Ioi 0) :
    Tendsto (fun r ↦ ‖Y (r ^ 2)‖) (𝓝[>] 0) (𝓝 a)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (mul_div_cancel_left₀ _ (mem_Ioi.mp hr).ne').symm

theorem amplitude_sq_deriv (r : ℝ) :
    HasDerivAt (fun s ↦ amplitude Y s ^ 2) (2 * r * growth Y r) r := by
  have hd := ((h.smooth.differentiable (by simp) (r ^ 2)).hasDerivAt.norm_sq.comp r
    ((hasDerivAt_id' r).fun_pow 2))
  simp only [amplitude, mul_pow]
  apply (((hasDerivAt_id' r).fun_pow 2).fun_mul hd).congr_deriv
  norm_num [Complex.inner, growth]
  ring

theorem nonzero (ha : 0 < a) (hs : StaysNonneg (growth Y) (gap Y L) R) :
    ∀ r ∈ Icc 0 R, Y (r ^ 2) ≠ 0 := by
  have hm : MonotoneOn (fun r ↦ amplitude Y r ^ 2) (Icc 0 R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r _ ↦ (h.amplitude_sq_deriv r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (h.amplitude_sq_deriv r).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro r hr
    rw [(h.amplitude_sq_deriv r).deriv]
    exact mul_nonneg (mul_nonneg zero_le_two hr.1.le) (hs r (Ioo_subset_Icc_self hr)).1
  intro r hr
  rcases hr.1.eq_or_lt with he | hp
  · simp [← he, h.initial, ha.ne']
  have hev := (h.ratio_limit ha).eventually (lt_mem_nhds ha)
  obtain ⟨s, hs', hpos⟩ := ((show ∀ᶠ s in 𝓝[>] 0, s ∈ Ioo 0 r from
    Ioo_mem_nhdsGT hp).and hev).exists
  have hps := (div_pos_iff_of_pos_right hs'.1).mp hpos
  have hpr := (sq_pos_of_pos hps).trans_le
    (hm ⟨hs'.1.le, hs'.2.le.trans hr.2⟩ hr hs'.2.le)
  intro hz
  simp [amplitude, hz] at hpr

theorem amplitude_deriv {r : ℝ} (hr : 0 < r) (hn : Y (r ^ 2) ≠ 0) :
    HasDerivAt (amplitude Y) (slope Y r / r) r := by
  have hc : ContDiffAt ℝ ∞ (fun s : ℝ ↦ Y (s ^ 2)) r :=
    h.smooth.contDiffAt.comp r (contDiffAt_id.pow 2)
  have hd : DifferentiableAt ℝ (amplitude Y) r :=
    (contDiffAt_id.mul (hc.norm ℝ hn)).differentiableAt (by simp)
  have he := (hd.hasDerivAt.fun_pow 2).unique (h.amplitude_sq_deriv r)
  rw [growth_eq hn] at he
  refine hd.hasDerivAt.congr_deriv ?_
  have hnorm := norm_ne_zero_iff.mpr hn
  norm_num [slope, amplitude] at he ⊢
  rw [eq_div_iff hr.ne']
  apply mul_left_cancel₀ hnorm
  linarith only [he]

private theorem logSlope_deriv {r : ℝ} (hr : 0 < r) (hn : Y (r ^ 2) ≠ 0)
    (hx : amplitude Y r ^ 2 ≤ 1) :
    HasDerivAt (logSlope Y)
      ((1 - (logSlope Y r) ^ 2 - ↑(r ^ 2) *
        ((1 - ↑(amplitude Y r ^ 2)) + I * b * (L - ↑(amplitude Y r ^ 2)))) / ↑r) r := by
  have h₁ := (h.smooth.differentiable (by simp) (r ^ 2)).hasDerivAt
  have h₂ : ContDiff ℝ ∞ (deriv Y) := h.smooth.deriv'
  have ht := (hasDerivAt_id' r).fun_pow 2
  have hd := (((ht.ofReal_comp.const_mul (2 : ℂ)).fun_mul
    ((((h₂.differentiable (by simp) _).hasDerivAt.div h₁ hn).scomp (h := fun x ↦ x ^ 2) r ht))).const_add 1)
  apply hd.congr_deriv
  have hR : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [amplitude, mul_pow] at hx
  have he := h.equation _ (sq_nonneg r) hx
  unfold logSlope
  rw [amplitude, mul_pow]
  norm_num [real_smul] at he ⊢
  field_simp
  linear_combination 4 * (r : ℂ) ^ 2 * Y (r ^ 2) * he

private theorem polar_derivatives {r : ℝ} (hr : 0 < r) (hn : Y (r ^ 2) ≠ 0)
    (hx : amplitude Y r ^ 2 ≤ 1) :
    HasDerivAt (slope Y)
      (amplitude Y r * (1 + twist Y r ^ 2 - r ^ 2 * (1 - amplitude Y r ^ 2)) / r) r ∧
    HasDerivAt (fun x ↦ amplitude Y x ^ 2 * twist Y x)
      (b * r * amplitude Y r ^ 2 * (L - amplitude Y r ^ 2)) r := by
  have hd := h.logSlope_deriv hr hn hx
  let d := deriv (logSlope Y) r
  have hd' : HasDerivAt (logSlope Y) d r := hd.differentiableAt.hasDerivAt
  have he := (eq_div_iff (ofReal_ne_zero.mpr hr.ne')).mp hd.deriv
  have h₁ := congrArg Complex.re he
  have h₂ := congrArg Complex.im he
  have ha := h.amplitude_deriv hr hn
  have hreal : HasDerivAt (fun x ↦ (logSlope Y x).re) d.re r :=
    reCLM.hasFDerivAt.comp_hasDerivAt r hd'
  have him : HasDerivAt (twist Y) (-d.im) r :=
    (imCLM.hasFDerivAt.comp_hasDerivAt r hd').fun_neg
  change (d * _).re = _ at h₁
  change (d * _).im = _ at h₂
  simp only [sq, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
    one_re, one_im, I_re, I_im] at h₁ h₂
  constructor
  · apply (ha.fun_mul hreal).congr_deriv
    unfold slope twist
    have := hr.ne'
    field_simp
    linear_combination amplitude Y r * h₁
  · apply ((ha.fun_pow 2).fun_mul him).congr_deriv
    norm_num [slope, twist]
    have := hr.ne'
    field_simp
    linear_combination -(amplitude Y r ^ 2) * h₂

theorem segment (ha : 0 < a) (hL : L ≤ 1) (hs : StaysNonneg (growth Y) (gap Y L) R) :
    RadialSegment b L (amplitude Y) (slope Y) (twist Y) R := by
  have hn := h.nonzero ha hs
  have hc : Continuous (amplitude Y) :=
    continuous_id'.mul (h.smooth.continuous.comp (continuous_id'.pow 2)).norm
  have hlog : ContinuousOn (logSlope Y) (Icc 0 R) := by
    have hd := h.smooth.continuous_deriv (by simp)
    exact continuousOn_const.add ((continuousOn_const.mul
      (continuous_ofReal.comp (continuous_id'.pow 2)).continuousOn).mul
      (((hd.comp (continuous_id'.pow 2)).continuousOn).div
        (h.smooth.continuous.comp (continuous_id'.pow 2)).continuousOn hn))
  have hb (r : ℝ) (hr : r ∈ Ioc 0 R) : amplitude Y r ^ 2 ≤ L :=
    sub_nonneg.mp (hs r (Ioc_subset_Icc_self hr)).2
  have hp (r : ℝ) (hr : r ∈ Ioc 0 R) : 0 < amplitude Y r :=
    mul_pos hr.1 (norm_pos_iff.mpr (hn r (Ioc_subset_Icc_self hr)))
  have he := fun r (hr : r ∈ Ioc 0 R) ↦
    h.polar_derivatives hr.1 (hn r (Ioc_subset_Icc_self hr)) ((hb _ hr).trans hL)
  refine ⟨hL, hc.continuousOn, hc.continuousOn.mul (continuous_re.comp_continuousOn hlog),
    (continuous_im.comp_continuousOn hlog).neg, by simp [amplitude], hp, ?_, hb,
    fun r hr ↦ h.amplitude_deriv hr.1 (hn r (Ioc_subset_Icc_self hr)),
    fun r hr ↦ (he r hr).1, fun r hr ↦ (he r hr).2⟩
  intro r hr
  have hn' := hn r (Ioc_subset_Icc_self hr)
  have hg := (hs r (Ioc_subset_Icc_self hr)).1
  rw [growth_eq hn'] at hg
  exact mul_nonneg (hp _ hr).le
    (nonneg_of_mul_nonneg_left hg (sq_pos_of_pos (norm_pos_iff.mpr hn')))

end IsShot

theorem growth_zero_iff {r : ℝ} (hr : 0 < r) (hn : Y (r ^ 2) ≠ 0) :
    growth Y r = 0 ↔ slope Y r = 0 := by
  have hp : 0 < amplitude Y r := mul_pos hr (norm_pos_iff.mpr hn)
  rw [growth_eq hn, slope, mul_eq_zero, mul_eq_zero, or_iff_right hp.ne',
    or_iff_left (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))]

end SpiralWave.CGL.Shooting
