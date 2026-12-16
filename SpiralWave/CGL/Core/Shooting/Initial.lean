/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Dynamics.EulerInitialValue

/-! # The regular CGL initial value problem

Use the physical complex coordinate for the two real components. Removing
the factor of degree one and using squared radius as time gives a regular
solution of a singular Euler equation. We truncate only outside the entire
shooting region to get a jointly continuous family on the full half-line.
-/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Shooting
open Complex Function Set
open scoped ContDiff

/-- The equation is only needed before the amplitude exceeds one. -/
structure IsShot (b a L : ℝ) (Y : ℝ → ℂ) : Prop where
  initial : Y 0 = a
  smooth : ContDiff ℝ ∞ Y
  equation : ∀ t ≥ 0, t * ‖Y t‖ ^ 2 ≤ 1 →
    (t : ℂ) * deriv (deriv Y) t + 2 * deriv Y t =
      -((1 - ↑(t * ‖Y t‖ ^ 2)) + I * b * (L - ↑(t * ‖Y t‖ ^ 2))) * Y t / 4

private def cutoff : ContDiffBump (0 : ℝ) := ⟨2, 4, by norm_num, by norm_num⟩

private def cubic (t : ℝ) (z : ℂ) :=
  (cutoff (t * ‖z‖ ^ 2) * (t * ‖z‖ ^ 2)) • z

private theorem cubic_smooth : ContDiff ℝ ∞ (uncurry cubic) := by
  have hc : ContDiff ℝ ∞ cutoff := cutoff.contDiff
  have hd : ContDiff ℝ ∞ (fun z : ℝ × ℂ ↦ ‖z.2‖ ^ 2) := contDiff_snd.norm_sq ℝ
  exact ((hc.comp (contDiff_fst.mul hd)).mul (contDiff_fst.mul hd)).smul contDiff_snd

private theorem cubic_scale {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    s • cubic (s ^ 2) z = cubic 1 (s • z) := by
  unfold cubic
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, mul_pow, one_mul, smul_comm]

private theorem cubic_lipschitz :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x y, ‖cubic t x - cubic t y‖ ≤ C * ‖x - y‖ := by
  have hc : HasCompactSupport (cubic 1) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℂ) 2) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    have he : cutoff (1 * ‖z‖ ^ 2) = 0 := by
      apply cutoff.zero_of_le_dist
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      change 4 ≤ _
      nlinarith
    exact hz (by rw [cubic, he, zero_mul, zero_smul])
  have hs : ContDiff ℝ ∞ (cubic 1) := cubic_smooth.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  have he (t : ℝ) (ht : 0 ≤ t) (x y : ℂ) : ‖cubic t x - cubic t y‖ ≤ C * ‖x - y‖ := by
    rcases ht.eq_or_lt with rfl | hp
    · simp [cubic]; positivity
    have hr := Real.sqrt_pos.mpr hp
    have hl := lipschitzWith_iff_norm_sub_le.mp hC (Real.sqrt t • x) (Real.sqrt t • y)
    rw [← cubic_scale hr.le, ← cubic_scale hr.le, Real.sq_sqrt ht, ← smul_sub, ← smul_sub,
      norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_left_comm (C : ℝ)] at hl
    exact le_of_mul_le_mul_left hl hr
  refine ⟨C, C.coe_nonneg, fun t x y ↦ ?_⟩
  rcases le_total 0 t with ht | ht
  · exact he t ht x y
  have hneg (z : ℂ) : cubic (-t) z = -cubic t z := by
    simp [cubic, neg_mul, cutoff.neg]
  simpa only [hneg, neg_sub_neg, norm_sub_rev (cubic t y)] using he (-t) (neg_nonneg.mpr ht) x y

private def linearCoeff (b L : ℝ) : ℂ := (1 + I * b * L) / 4

private def forcing (b : ℝ) (p : ℝ × ℝ) (t : ℝ) (z : ℂ) :=
  linearCoeff b 1 * cubic t z - linearCoeff b (max 0 (min p.2 1)) * z

private theorem forcing_lipschitz (b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p t x y, ‖forcing b p t x - forcing b p t y‖ ≤ K * ‖x - y‖ := by
  obtain ⟨C, hC, hc⟩ := cubic_lipschitz
  have hs : Continuous (linearCoeff b) := by unfold linearCoeff; fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hs.continuousOn (s := Icc 0 1))
  have hm := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
  refine ⟨‖linearCoeff b 1‖ * C + M, by positivity, ?_⟩
  intro p t x y
  unfold forcing
  rw [sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hc t x y) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hM _ ⟨le_max_left _ _,
      max_le zero_le_one (min_le_right _ _)⟩) (norm_nonneg _))

/-- The family can be evaluated on the whole parameter plane. Only its
restriction to the shooting rectangle needs to solve the CGL equation. -/
theorem exists_shots (b : ℝ) :
    ∃ Y : ℝ × ℝ → ℝ → ℂ, Continuous (uncurry Y) ∧ Continuous (uncurry (deriv ∘ Y)) ∧
      ∀ p ∈ Icc (1 / 1000 : ℝ) 3 ×ˢ Icc (1 / 2 : ℝ) 1, IsShot b p.1 p.2 (Y p) := by
  let a (p : ℝ × ℝ) : ℂ := ↑(max 0 (min p.1 3))
  have ha : Continuous a := by unfold a; fun_prop
  have hb (p : ℝ × ℝ) : ‖a p‖ ≤ 3 := by
    rw [show a p = ↑(max 0 (min p.1 3)) by rfl, norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (min_le_right _ _)
  have hc : Continuous (fun z : ((ℝ × ℝ) × ℝ) × ℂ ↦ forcing b z.1.1 z.1.2 z.2) := by
    have hc' : Continuous (fun z : ((ℝ × ℝ) × ℝ) × ℂ ↦ cubic z.1.2 z.2) :=
      cubic_smooth.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    unfold forcing linearCoeff
    fun_prop
  have hs (p : ℝ × ℝ) : ContDiff ℝ ∞ (uncurry (forcing b p)) :=
    (contDiff_const.mul cubic_smooth).sub (contDiff_const.mul contDiff_snd)
  obtain ⟨K, hK, hl⟩ := forcing_lipschitz b
  obtain ⟨Y, hy, hd, he⟩ := EulerIVP.exists_solution hc hK hl
    (fun p t ↦ by simp [forcing, cubic]) hs ha hb
  refine ⟨Y, hy, hd, fun p hp ↦ ⟨?_, (he p).2.1, ?_⟩⟩
  · rw [(he p).1]
    simp [a, min_eq_left hp.1.2, max_eq_right (le_trans (show (0 : ℝ) ≤ 1 / 1000 by norm_num) hp.1.1)]
  intro t ht h₁
  have hcut : cutoff (t * ‖Y p t‖ ^ 2) = 1 := by
    apply cutoff.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact h₁.trans (show (1 : ℝ) ≤ 2 by norm_num)
  have h := (he p).2.2 t
  rw [forcing, cubic, hcut, one_mul, min_eq_left hp.2.2, max_eq_right
    (le_trans (show (0 : ℝ) ≤ 1 / 2 by norm_num) hp.2.1)] at h
  simp only [real_smul, ofReal_ofNat, linearCoeff, ofReal_one] at h
  rw [h]
  ring

end SpiralWave.CGL.Shooting
