/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Limits
public import SpiralWave.CGL.Core.Radial
public import SpiralWave.CGL.Core.Shooting.Selection

/-! # Existence of a smooth monotone degree-one spiral -/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Filter Function Set Complex
open scoped ContDiff Topology

namespace Shooting

private def angle (Y : ℝ → ℂ) (t : ℝ) :=
  ∫ u in (0 : ℝ)..t, (deriv Y u / Y u).im

private theorem angle_smooth {Y : ℝ → ℂ} (hy : ContDiff ℝ ∞ Y)
    (hn : ∀ r : ℝ, Y (r ^ 2) ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (angle Y) t ∧ HasDerivAt (angle Y) (deriv Y t / Y t).im t := by
  have hn' (s : ℝ) (hs : 0 ≤ s) : Y s ≠ 0 := by
    simpa only [Real.sq_sqrt hs] using hn (Real.sqrt s)
  obtain ⟨a, ha, he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (show ∀ᶠ s in 𝓝[<] (0 : ℝ), Y s ≠ 0 from
      (hy.continuous.continuousAt.eventually_ne (hn' _ le_rfl)).filter_mono nhdsWithin_le_nhds)
  have hn'' (s : ℝ) (hs : s ∈ Ioi a) : Y s ≠ 0 :=
    (lt_or_ge s 0).elim (fun h ↦ he ⟨hs, h⟩) (hn' _)
  let f (s : ℝ) := (deriv Y s / Y s).im
  have hf : ContDiffOn ℝ ∞ f (Ioi a) := by
    have hd : ContDiff ℝ ∞ (deriv Y) := hy.deriv'
    intro s hs
    have hx := hd.contDiffAt.mul (hy.contDiffAt.inv (hn'' _ hs))
    simp only [f, div_eq_mul_inv]
    exact (imCLM.contDiff.contDiffAt.comp s hx).contDiffWithinAt
  have hd (s : ℝ) (hs : s ∈ Ioi a) : HasDerivAt (angle Y) (f s) s := by
    have hc := hf.continuousOn
    have hi : uIcc 0 s ⊆ Ioi a := fun x hx ↦ (lt_min ha hs).trans_le hx.1
    exact intervalIntegral.integral_hasDerivAt_right (hc.mono hi |>.intervalIntegrable)
      (hc.stronglyMeasurableAtFilter isOpen_Ioi s hs) (hc.continuousAt (Ioi_mem_nhds hs))
  have hs : ContDiffOn ℝ ∞ (angle Y) (Ioi a) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun s hs ↦ (hd _ hs).differentiableAt.differentiableWithinAt,
      hf.congr (fun s hs ↦ (hd _ hs).deriv)⟩
  have hat := (mem_Iio.mp ha).trans_le ht
  exact ⟨hs.contDiffAt (Ioi_mem_nhds hat), hd _ hat⟩

private theorem smooth_polar {Y : ℝ → ℂ} (hy : ContDiff ℝ ∞ Y)
    (hn : ∀ r : ℝ, Y (r ^ 2) ≠ 0) (ε : ℝ) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ (amplitude Y) ∧ ContDiff ℝ ∞ Φ ∧
      ContDiffAt ℝ ∞ (profile (amplitude Y) Φ) 0 ∧ Φ 0 = 0 ∧
      ∀ r > 0, deriv Φ r = -(ε * (twist Y r / r)) := by
  let Φ (r : ℝ) := ε * angle Y (r ^ 2)
  refine ⟨Φ, ?_, ?_, ?_, by simp [Φ, angle], ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro r
    have hc : ContDiffAt ℝ ∞ (fun s : ℝ ↦ Y (s ^ 2)) r :=
      hy.contDiffAt.comp r (contDiffAt_id.pow 2)
    exact contDiffAt_id.mul (hc.norm ℝ (hn r))
  · rw [contDiff_iff_contDiffAt]
    exact fun r ↦ contDiffAt_const.mul ((angle_smooth hy hn (sq_nonneg r)).1.comp (f := fun s : ℝ ↦ s ^ 2) r
      (contDiffAt_id.pow 2))
  · have he : profile (amplitude Y) Φ = fun x ↦
        ‖Y (‖x‖ ^ 2)‖ • rotationCLM (ε * angle Y (‖x‖ ^ 2)) x := by
      funext x
      by_cases hx : x = 0
      · simp [hx, profile]
      rw [profile, amplitude, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hx)]
      rfl
    rw [he]
    have hs : ContDiffAt ℝ ∞ (fun x : ℝ^2 ↦ ‖x‖ ^ 2) 0 := contDiffAt_id.norm_sq ℝ
    have hc := (hy.contDiffAt.comp 0 hs).norm ℝ (hn ‖(0 : ℝ^2)‖)
    have hR : ContDiff ℝ ∞ rotationCLM := by rw [funext rotationCLM_cos_sin]; fun_prop
    have hφ := (angle_smooth hy hn (sq_nonneg ‖(0 : ℝ^2)‖)).1.comp 0 hs
    exact hc.smul ((hR.contDiffAt.comp 0 (contDiffAt_const.mul hφ)).clm_apply contDiffAt_id)
  intro r hr
  have hd := ((angle_smooth hy hn (sq_nonneg r)).2.comp (h := fun s ↦ s ^ 2) r
    ((hasDerivAt_id' r).fun_pow 2)).const_mul ε
  rw [show deriv Φ r = _ from hd.deriv]
  simp only [twist, logSlope, mul_re, mul_im, add_im, one_im, ofReal_im, ofReal_re, im_ofNat, re_ofNat]
  norm_num
  have := hr.ne'
  field_simp

private theorem assemble {b L ε : ℝ} {F p w Φ : ℝ → ℝ} (hb : 0 ≤ b) (hε : ε ^ 2 = 1)
    (h : ∀ R ≥ 0, RadialSegment b L F p w R)
    (hf : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ Φ) (hc : ContDiffAt ℝ ∞ (profile F Φ) 0)
    (h₀ : Φ 0 = 0) (hd : ∀ r > 0, deriv Φ r = -(ε * (w r / r))) :
    IsRadialProfile (ε * b) (-(ε * Real.sqrt (1 - L))) F Φ := by
  have hK : 1 - (-(ε * Real.sqrt (1 - L))) ^ 2 = L := by
    rw [neg_sq, mul_pow, hε, Real.sq_sqrt (sub_nonneg.mpr (h 0 le_rfl).level)]
    ring
  have hF (r : ℝ) (hr : 0 < r) := (h r hr.le).first r (right_mem_Ioc.mpr hr)
  have he (r : ℝ) (hr : 0 < r) : r * deriv F r = p r := by
    rw [(hF r hr).deriv, mul_div_cancel₀ _ hr.ne']
  have hq (r : ℝ) (hr : 0 < r) : r * deriv Φ r = -(ε * w r) := by
    rw [hd _ hr, mul_neg, mul_left_comm, mul_div_cancel₀ _ hr.ne']
  obtain ⟨hl, hw⟩ := radial_limits h hb
  refine ⟨hf, hφ, hc, (h 0 le_rfl).zero, h₀,
    fun r hr ↦ (h _ hr.le).pos r (right_mem_Ioc.mpr hr),
    fun x hx y hy hxy ↦ (h y hy).mono ⟨hx, hxy⟩ (right_mem_Icc.mpr hy) hxy,
    ?_, ?_, by rwa [hK], ?_⟩
  · intro r hr
    have hf' : ContDiff ℝ ∞ (deriv F) := hf.deriv'
    have hp := (hasDerivAt_id' r).fun_mul (hf'.differentiable (by simp) r).hasDerivAt
    have hp' := hp.congr_of_eventuallyEq (f₁ := p)
      ((lt_mem_nhds hr : ∀ᶠ s in 𝓝 r, 0 < s).mono fun s hs ↦ (he s hs).symm)
    have hrad := hp'.unique ((h r hr.le).radial r (right_mem_Ioc.mpr hr))
    rw [eq_div_iff hr.ne'] at hrad
    have hs := congrArg (fun x : ℝ ↦ x ^ 2) (hq r hr)
    simp only [neg_sq, mul_pow, hε, one_mul] at hs
    linear_combination hrad - F r * hs
  · intro r hr
    rw [hK]
    have hφ' : ContDiff ℝ ∞ (deriv Φ) := hφ.deriv'
    have hd' := (hasDerivAt_id' r).fun_mul (hφ'.differentiable (by simp) r).hasDerivAt
    have hg := (((hf.differentiable (by simp) r).hasDerivAt.fun_pow 2).fun_mul hd')
    have hflux := (((h r hr.le).flux r (right_mem_Ioc.mpr hr)).const_mul ε).fun_neg
    have hconv := hflux.congr_of_eventuallyEq (f₁ := fun s ↦ F s ^ 2 * (s * deriv Φ s))
      ((lt_mem_nhds hr : ∀ᶠ s in 𝓝 r, 0 < s).mono fun s hs ↦ by
        simp only [hq s hs]; ring)
    have hg' := hg.unique hconv
    norm_num at hg'
    apply mul_left_cancel₀ ((h _ hr.le).pos r (right_mem_Ioc.mpr hr)).ne'
    linear_combination hg'
  exact (hw.const_mul ε).neg.congr'
    ((eventually_gt_atTop 0).mono fun r hr ↦ (hd _ hr).symm)

end Shooting

theorem exists_radial_profile {β : ℝ} (hβ : |β| ≤ 1 / 10 ^ 8) :
    ∃ K F Φ, IsRadialProfile β K F Φ := by
  obtain ⟨a, _, L, _, Y, hy, hn, hall⟩ :=
    Shooting.exists_global_shot (show |β| ∈ Icc 0 (1 / 10 ^ 8) from ⟨abs_nonneg _, hβ⟩)
  obtain ⟨ε, hε, he⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ε * |β| = β := by
    rcases le_total 0 β with hp | hn
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg hp, one_mul]⟩
    exact ⟨-1, by norm_num, by rw [abs_of_nonpos hn]; ring⟩
  obtain ⟨Φ, hf, hφ, hc, h₀, hd⟩ := Shooting.smooth_polar hy.smooth hn ε
  have h := Shooting.assemble (abs_nonneg β) hε hall hf hφ hc h₀ hd
  rw [he] at h
  exact ⟨_, _, _, h⟩

end SpiralWave.CGL
