/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Modes.Symmetry
public import SpiralWave.General.Calculus.IntegralEstimates

/-! # The angular mode criterion for stability of a CGL core -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core
open Complex Cylinder Function LogRadius
open scoped ContDiff

/-- Growth of both physical components in logarithmic radius. -/
def Growth (η : ℝ) (x y : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ t, ‖x t‖ + ‖y t‖ ≤ C * Real.exp (η * Real.exp t)

/-- The only possible homogeneous solutions at nonnegative real part are
the symmetry directions in this mode. None can start a Jordan chain. -/
def StableMode (β : ℝ) (F Φ : ℝ → ℝ) (η : ℝ) (n : ℤ) : Prop :=
  ∀ (ν : ℂ) (x y : ℝ → ℂ), 0 ≤ ν.re → Growth η x y → IsMode β F Φ n ν x y 0 0 →
    (∃ c : ℂ, x = c • symmetryX F n ∧ y = c • symmetryY F Φ n) ∧
    ∀ u v, Growth η u v → IsMode β F Φ n ν u v x y → x = 0 ∧ y = 0

variable {β K η : ℝ} {μ : ℂ} {F Φ : ℝ → ℝ} {v b : ℝ^2 → ComplexState (ℝ^2)}

theorem mode_growth {α : ℕ} (h : IsRadialProfile β K F Φ) (hη : 0 < η)
    (hv : IsCoreResolventSolution (cgl_f β) cgl_D (frequency β K) (profile F Φ) α μ v b)
    (n : ℤ) : Growth η (mode n (radialComponent Φ v)) (mode n (tangentComponent Φ v)) := by
  obtain ⟨C, hc⟩ := hv.growth
  have hC : 0 ≤ C := (norm_nonneg _).trans (by simpa using hc 0)
  obtain ⟨A, _, ha⟩ := exists_polynomial_exponential_bound hη α
  have hb (x : ℝ^2) : ‖v x‖ ≤ C * A * Real.exp (η * ‖x‖) := by
    rw [mul_assoc]
    refine (hc x).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hax := ha ‖x‖ (norm_nonneg x)
    rwa [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm] at hax
  obtain ⟨hx, hy⟩ := components_smooth h.phase hv.smooth
  refine ⟨2 * ‖component‖ * (C * A), fun t ↦ ?_⟩
  have he (θ : ℝ) (e : ℝ^2) (he : ‖e‖ = 1) :
      ‖component e (v (polarPoint (Real.exp t) θ))‖ ≤
        ‖component‖ * (C * A * Real.exp (η * Real.exp t)) := by
    refine ((component _).le_opNorm _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg component))
    · simpa only [he, mul_one] using component.le_opNorm e
    simpa only [norm_polarPoint, abs_of_pos (Real.exp_pos _)] using hb (polarPoint (Real.exp t) θ)
  have hr := circleMode_bound (f := slice hx.continuous t) (fun θ ↦ he θ _ (radial_norm _)) n
  have ht := circleMode_bound (f := slice hy.continuous t) (fun θ ↦ he θ _ (tangent_norm _)) n
  rw [← mode_eq] at hr ht
  linarith only [hr, ht]

theorem stable_core_of_modes (h : IsRadialProfile β K F Φ) (hη : 0 < η)
    (hs : ∀ n, StableMode β F Φ η n) :
    IsStableCore (cgl_f β) cgl_D (frequency β K) (profile F Φ) := by
  intro μ v₁ v₂ hμ h₁
  have hm (n : ℤ) := mode_equations h h₁ contDiff_const n
  have hz : radialComponent Φ 0 = 0 := by
    funext t θ
    simp [radialComponent]
  have hz' : tangentComponent Φ 0 = 0 := by
    funext t θ
    simp [tangentComponent]
  have hzero (n : ℤ) : mode n 0 = 0 := by
    funext t
    change circleMode n 0 = _
    exact map_zero _
  simp only [hz, hz', hzero] at hm
  have hre (n : ℤ) : 0 ≤ (μ - I * n * ↑(frequency β K)).re := by
    simpa [mul_re, mul_im] using hμ
  have he (n : ℤ) := hs n _ _ _ (hre n) (mode_growth h hη h₁ n) (hm n)
  constructor
  · choose c hx hy using fun n ↦ (he n).1
    exact symmetry_of_modes h h₁.smooth c hx hy
  intro h₂
  exact zero_of_modes h h₁.smooth fun n ↦
    (he n).2 _ _ (mode_growth h hη h₂ n) (mode_equations h h₂ h₁.smooth n)

end SpiralWave.CGL.Core
