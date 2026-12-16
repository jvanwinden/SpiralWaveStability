/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Spiral
public import SpiralWave.CGL.Stability
public import SpiralWave.Nonlinear.Stability

@[expose] public noncomputable section

namespace SpiralWave
open Filter
open scoped Topology

section NonlinearStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (f : E → E) (D : E →ₗ[ℝ] E) (ω₀ : ℝ) (m : ℤ) (U : ℝ^2 → E) (K : ℝ) (w : ℝ → E)

/-- The spiral assumptions imply Lyapunov stability against BUC perturbations. -/
theorem relative_equilibrium_uniformly_stable
    (hparabolic : IsSmoothParabolic f D)
    (hspiral : IsSmoothSpiral f D ω₀ m U K w)
    (hwave : IsStableOutgoingWaveTrain f D K (m * ω₀) w)
    (hcore : IsStableCore f D ω₀ U) :
    ∃ C ≥ 1, ∀ᶠ E₀ in 𝓝[>] 0, ∀ u₀, UniformContinuous u₀ →
      (∀ x, ‖u₀ x - U x‖ ≤ E₀) → ∃ u,
        IsRDESolution f D u ∧ u 0 = u₀ ∧
        ∀ t ≥ 0, ∀ x, ‖u t x - U (rotate (-ω₀ * t) x)‖ ≤ C * E₀ :=
  uniform_stability f D ω₀ m U K w hparabolic hspiral hwave hcore

end NonlinearStability

section ComplexGinzburgLandau

/-- The wavenumber is a nontrivial continuation from zero. -/
theorem cgl_wavenumber_continuation :
    (ContinuousAt cgl_K 0) ∧
    (cgl_K 0 = 0) ∧
    (∀ᶠ β in 𝓝[≠] 0, cgl_K β ≠ 0) :=
  CGL.wavenumber_continuation CGL.selected_profile

/-- The profile is a (spiral) continuation from a degree-one vortex. -/
theorem cgl_spiral_continuation :
    (∀ᶠ β in 𝓝 0, IsSmoothSpiral (cgl_f β) cgl_D (cgl_ω₀ β)
      1 (cgl_U β) (cgl_K β) (cgl_w β)) ∧
    (∀ x, ContinuousAt (cgl_U · x) 0) ∧
    (∃ V : ℝ → ℝ, ∀ x, cgl_U 0 x = V ‖x‖ • x) :=
  CGL.spiral_continuation CGL.selected_profile

/-- The spiral satisfies the hypotheses of the nonlinear stability theorem. -/
theorem cgl_spiral_satisfies_hypotheses : ∀ᶠ β in 𝓝[≠] 0,
    IsSmoothParabolic (cgl_f β) cgl_D ∧
    IsSmoothSpiral (cgl_f β) cgl_D (cgl_ω₀ β) 1 (cgl_U β) (cgl_K β) (cgl_w β) ∧
    IsStableOutgoingWaveTrain (cgl_f β) cgl_D (cgl_K β) (cgl_ω₀ β) (cgl_w β) ∧
    IsStableCore (cgl_f β) cgl_D (cgl_ω₀ β) (cgl_U β) :=
  CGL.spiral_satisfies_hypotheses CGL.selected_profile

/-- Nonlinear stability of the spiral, as a consequence of the general theorem. -/
theorem cgl_spiral_stable :
    ∀ᶠ (β : ℝ) in 𝓝[≠] 0, ∃ C ≥ 1, ∀ᶠ E₀ in 𝓝[>] 0, ∀ u₀, UniformContinuous u₀ →
      (∀ x, ‖u₀ x - (cgl_U β) x‖ ≤ E₀) → ∃ u,
        IsRDESolution (cgl_f β) cgl_D u ∧ u 0 = u₀ ∧
        ∀ t ≥ 0, ∀ x, ‖u t x - (cgl_U β) (rotate (-(cgl_ω₀ β) * t) x)‖ ≤ C * E₀ := by
  filter_upwards [cgl_spiral_satisfies_hypotheses] with β ⟨hβ₁, hβ₂, hβ₃, hβ₄⟩
  apply relative_equilibrium_uniformly_stable <;> simpa

end ComplexGinzburgLandau

end SpiralWave
