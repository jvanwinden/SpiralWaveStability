/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Modes.Equations
public import SpiralWave.General.Fourier.Cylinder

/-! # Reduction of the core resolvent equation to radial systems -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core
open Complex Cylinder Function LogRadius
open scoped ContDiff

/-- The diagonal second-order operator on the physical frame components. -/
def diagonal (F Φ : ℝ → ℝ) (n : ℤ) (ν : ℂ) (x : ℝ → ℂ) (t : ℝ) :=
  deriv (deriv x) t -
    ((n : ℂ) ^ 2 + ↑(potential F Φ t) + ν * ↑(Real.exp t) ^ 2) * x t

/-- Coupling from rotation of the frame. -/
def transport (F Φ : ℝ → ℝ) (n : ℤ) (x : ℝ → ℂ) (t : ℝ) :=
  -(twist Φ t : ℂ) * (deriv x t - ↑(logSlope F t) * x t) + I * n * x t

/-- The mode label is measured in the moving frame. The spectral shift
`ν` is relative to the temporal frequency of that mode. -/
structure IsMode (β : ℝ) (F Φ : ℝ → ℝ) (n : ℤ) (ν : ℂ) (x y f g : ℝ → ℂ) : Prop where
  radial : ContDiff ℝ 2 x
  tangent : ContDiff ℝ 2 y
  first : ∀ t, (Real.exp t : ℂ) ^ 2 * f t =
    diagonal F Φ n ν x t - 2 * (Real.exp t : ℂ) ^ 2 * ↑(amp F t) ^ 2 * x t -
      2 * transport F Φ n y t
  second : ∀ t, (Real.exp t : ℂ) ^ 2 * g t =
    diagonal F Φ n ν y t - 2 * β * (Real.exp t : ℂ) ^ 2 * ↑(amp F t) ^ 2 * x t +
      2 * transport F Φ n x t

variable {β K : ℝ} {α : ℕ} {μ : ℂ} {F Φ : ℝ → ℝ} {v b : ℝ^2 → ComplexState (ℝ^2)}

theorem mode_equations (h : IsRadialProfile β K F Φ)
    (hv : IsCoreResolventSolution (cgl_f β) cgl_D (frequency β K) (profile F Φ) α μ v b)
    (hb : ContDiff ℝ 2 b) (n : ℤ) :
    IsMode β F Φ n (μ - I * n * ↑(frequency β K))
      (mode n (radialComponent Φ v)) (mode n (tangentComponent Φ v))
      (mode n (radialComponent Φ b)) (mode n (tangentComponent Φ b)) := by
  obtain ⟨hx, hy⟩ := components_smooth h.phase hv.smooth
  obtain ⟨hf, hg⟩ := components_smooth h.phase hb
  have hdx : ContDiff ℝ 1 (uncurry (D (radialComponent Φ v))) := D_smooth hx
  have hdy : ContDiff ℝ 1 (uncurry (D (tangentComponent Φ v))) := D_smooth hy
  let X := slice hx.continuous
  let Y := slice hy.continuous
  let A (t : ℝ) : ℂ := ↑(amp F t)
  let W (t : ℝ) : ℂ := ↑(twist Φ t)
  let P (t : ℝ) : ℂ := ↑(logSlope F t)
  let B (t : ℝ) : ℂ := ↑(potential F Φ t)
  let r (t : ℝ) : ℂ := ↑(Real.exp t)
  let Ω : ℂ := ↑(frequency β K)
  refine ⟨mode_smooth hx n, mode_smooth hy n, ?_, ?_⟩
  · intro t
    have he : r t ^ 2 • slice hf.continuous t =
        slice (D_continuous hdx) t + angularSecond hx t - B t • X t -
        (2 * r t ^ 2 * A t ^ 2) • X t +
        (2 * W t) • (slice hdy.continuous t - P t • Y t) -
        (2 : ℂ) • angular hy t + r t ^ 2 • (Ω • angular hx t - μ • X t) := by
      ext1 θ
      exact (component_equations h hv t θ).1
    have hl := congrArg (circleMode n) he
    obtain ⟨hp, hq⟩ := components_periodic Φ v t
    simp only [X, Y, r, B, P, A, W, Ω, map_smul, map_add, map_sub, smul_eq_mul,
      ← mode_eq, mode_angularSecond hx hp, mode_angular hy hq, mode_angular hx hp,
      mode_DD hx, mode_D hy] at hl
    rw [hl, diagonal, transport]
    ring
  intro t
  have he : r t ^ 2 • slice hg.continuous t =
      slice (D_continuous hdy) t + angularSecond hy t - B t • Y t -
      (2 * β * r t ^ 2 * A t ^ 2) • X t -
      (2 * W t) • (slice hdx.continuous t - P t • X t) +
      (2 : ℂ) • angular hx t + r t ^ 2 • (Ω • angular hy t - μ • Y t) := by
    ext1 θ
    exact (component_equations h hv t θ).2
  have hl := congrArg (circleMode n) he
  obtain ⟨hp, hq⟩ := components_periodic Φ v t
  simp only [X, Y, r, B, P, A, W, Ω, map_smul, map_add, map_sub, smul_eq_mul,
    ← mode_eq, mode_angularSecond hy hq, mode_angular hy hq, mode_angular hx hp,
    mode_DD hy, mode_D hx] at hl
  rw [hl, diagonal, transport]
  ring

end SpiralWave.CGL.Core
