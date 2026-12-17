module

public import Mathlib

/-!
# Nonlinear stability for reaction-diffusion relative equilibria

Reference solution: `U(R_{-ω₀ t} x)`.
Zero rotation, zero or multiple winding, and constant far fields are allowed.
The notation and setup mostly follow the conventions from [1].

* [1] B. Sandstede and A. Scheel, "Spiral waves: linear and nonlinear theory",
  Memoirs of the American Mathematical Society 285 (2023), doi:10.1090/memo/1413.

-/

@[expose] public noncomputable section

namespace SpiralWave

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)
local postfix:max "[ℂ]" => LinearMap.baseChange ℂ

open Bornology Complex Filter Function Set
open scoped ContDiff Laplacian TensorProduct Topology

-- State space
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
-- Nonlinearity and diffusion matrix.
variable (f : E → E) (D : E →ₗ[ℝ] E)
-- Angular velocity, signed winding number, and core profile.
variable (ω₀ : ℝ) (m : ℤ) (U : ℝ^2 → E)
-- Signed wave-train wavenumber, temporal frequency, and profile.
variable (K Ω : ℝ) (w : ℝ → E)

/-- Counterclockwise rotation as a real-linear map. -/
def rotate (θ : ℝ) : ℝ^2 →ₗ[ℝ] ℝ^2 :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ].toEuclideanLin

/-- Angular derivative `-x₂ ∂₁ + x₁ ∂₂`. -/
def aderiv (v : ℝ^2 → E) (x : ℝ^2) : E := fderiv ℝ v x !₂[-x 1, x 0]

section Spiral

/-- `U` is a smooth spiral which is asymptotic to `w`
in the far field. -/
structure IsSmoothSpiral : Prop where
  smooth : ContDiff ℝ ∞ U
  pde : ∀ x, D (Δ U x) + ω₀ • aderiv U x + f (U x) = 0
  periodic : Periodic w (2 * Real.pi)
  asymptotic : ∃ Φ : ℝ → ℝ,
    ContDiff ℝ 1 Φ ∧
    Tendsto (deriv Φ) atTop (𝓝 K) ∧
    TendstoUniformly (fun r θ ↦
      let x := !₂[r * Real.cos θ, r * Real.sin θ]
      let φ := Φ r + m * θ
      (U x - w φ, aderiv U x - m • deriv w φ)) 0 atTop

end Spiral

section WaveTrain

/-- Bloch equation `(L(ξ, ζ) - μ) v = b`. The ansatz is
`exp(μ t + i ξ x₁ + i ζ x₂) v(K x₁ - Ω t)`. -/
structure IsBlochResolventSolution (ξ ζ : ℝ) (μ : ℂ) (v b : ℝ → ℂ ⊗[ℝ] E) : Prop where
  smooth : ContDiff ℝ 2 v
  periodic : Periodic v (2 * Real.pi)
  equation : ∀ θ,
    K ^ 2 • D[ℂ] (iteratedDeriv 2 v θ) + Ω • deriv v θ + (fderiv ℝ f (w θ))[ℂ] (v θ) +
    (2 * K * ξ * I) • D[ℂ] (deriv v θ) - (ξ ^ 2 + ζ ^ 2) • D[ℂ] (v θ) - μ • v θ = b θ

/-- `w` is a smooth diffusively stable wave train with positive group velocity. -/
structure IsStableOutgoingWaveTrain : Prop where
  wavenumber : K ≠ 0
  smooth : ContDiff ℝ ∞ w
  periodic : Periodic w (2 * Real.pi)
  ode : ∀ θ, K ^ 2 • D (iteratedDeriv 2 w θ) + Ω • deriv w θ + f (w θ) = 0
  /-- Bloch modes to the right of a diffusive parabola are semisimple phase modes. -/
  spectrum : ∃ d > 0, ∀ ξ ζ μ v₁ v₂, |ξ| ≤ |K| / 2 → -d * (ξ ^ 2 + ζ ^ 2) ≤ μ.re →
    IsBlochResolventSolution f D K Ω w ξ ζ μ v₁ 0 →
      v₁ ∈ ℂ ∙ (1 ⊗ₜ deriv w ·) ∧
      (IsBlochResolventSolution f D K Ω w ξ ζ μ v₂ v₁ → v₁ = 0)
  /-- Positive outward group velocity; automatic for constant `w`. -/
  outgoing : ∃ c_g : ℝ, 0 < c_g ∧ ∃ χ,
    IsBlochResolventSolution f D K Ω w 0 0 0 χ
      (fun θ ↦ 1 ⊗ₜ ((2 * K) • D (iteratedDeriv 2 w θ) + c_g • deriv w θ))

end WaveTrain

/-! ## Core stability -/

section Core

/-- Rotating-frame equation `(L - μ) v = b` with growth rate at most `α`. -/
structure IsCoreResolventSolution (α : ℕ) (μ : ℂ) (v b : ℝ^2 → ℂ ⊗[ℝ] E) : Prop where
  smooth : ContDiff ℝ 2 v
  growth : ∃ C, ∀ x, ‖v x‖ ≤ C * (1 + ‖x‖) ^ α
  equation : ∀ x,
    D[ℂ] (Δ v x) + ω₀ • aderiv v x + (fderiv ℝ f (U x))[ℂ] (v x) - μ • v x = b x

/-- Complex span of infinitesimal rotation and translations. -/
def coreSymmetrySubspace : Submodule ℂ (ℝ^2 → ℂ ⊗[ℝ] E) :=
  Submodule.span ℂ {
    (1 ⊗ₜ aderiv U ·),
    (1 ⊗ₜ fderiv ℝ U · (!₂[1, 0])),
    (1 ⊗ₜ fderiv ℝ U · (!₂[0, 1]))}

/-- There are no bounded neutral modes except for the symmetry modes, and
the symmetry modes do not have generalized eigenvectors with linear growth. -/
def IsStableCore : Prop := ∀ μ v₁ v₂, 0 ≤ μ.re →
    IsCoreResolventSolution f D ω₀ U 0 μ v₁ 0 →
      (v₁ ∈ coreSymmetrySubspace U) ∧
      (IsCoreResolventSolution f D ω₀ U 1 μ v₂ v₁ → v₁ = 0)

end Core

section PDE

/-- Smooth reaction, normally elliptic diffusion, and finitely many components. -/
structure IsSmoothParabolic : Prop where
  smooth : ContDiff ℝ ∞ f
  elliptic : ∀ μ ∈ spectrum ℂ D[ℂ], μ.re > 0
  finite_dim : FiniteDimensional ℝ E

/-- `u` is a global classical solution with a BUC initial trace. -/
structure IsRDESolution (u : ℝ → ℝ^2 → E) : Prop where
  cont : ∀ T > 0, UniformContinuousOn (uncurry u) (Icc 0 T ×ˢ univ)
  bounded : ∀ T > 0, IsBounded (uncurry u '' (Icc 0 T ×ˢ univ))
  smooth : ContDiffOn ℝ ∞ (uncurry u) (Ioi 0 ×ˢ univ)
  pde : ∀ t > 0, ∀ x, deriv (fun s ↦ u s x) t = D (Δ (u t) x) + f (u t x)

end PDE

section NonlinearStability

/-- The spiral assumptions imply Lyapunov stability against BUC perturbations. -/
theorem relative_equilibrium_uniformly_stable
    (hparabolic : IsSmoothParabolic f D)
    (hspiral : IsSmoothSpiral f D ω₀ m U K w)
    (hwave : IsStableOutgoingWaveTrain f D K (m * ω₀) w)
    (hcore : IsStableCore f D ω₀ U) :
    ∃ C ≥ 1, ∀ᶠ E₀ in 𝓝[>] 0, ∀ u₀, UniformContinuous u₀ →
      (∀ x, ‖u₀ x - U x‖ ≤ E₀) → ∃ u,
        IsRDESolution f D u ∧ u 0 = u₀ ∧
        ∀ t ≥ 0, ∀ x, ‖u t x - U (rotate (-ω₀ * t) x)‖ ≤ C * E₀ := by
  sorry

end NonlinearStability

section ComplexGinzburgLandau

/-- The cubic CGL reaction in real coordinates. -/
def cgl_f (β : ℝ) (u : ℝ^2) : ℝ^2 :=
  u - ‖u‖ ^ 2 • u - β • ‖u‖ ^ 2 • !₂[-u 1, u 0]

/-- Unit diffusion in both real components. -/
def cgl_D : ℝ^2 →ₗ[ℝ] ℝ^2 := LinearMap.id

/-- Signed radial wavenumber of the selected spiral. -/
def cgl_K (β : ℝ) : ℝ := by sorry

/-- Counterclockwise far-field wave train at the selected wavenumber. -/
def cgl_w (β θ : ℝ) : ℝ^2 :=
  Real.sqrt (1 - (cgl_K β) ^ 2) • !₂[Real.cos θ, Real.sin θ]

/-- Angular velocity of the rotating core. -/
def cgl_ω₀ (β : ℝ) : ℝ := β * (1 - (cgl_K β) ^ 2)

/-- Core profile of the spiral. -/
def cgl_U (β : ℝ) : ℝ^2 → ℝ^2 := by sorry

/-- The wavenumber is a nontrivial continuation from zero. -/
theorem cgl_wavenumber_continuation :
    (ContinuousAt cgl_K 0) ∧
    (cgl_K 0 = 0) ∧
    (∀ᶠ β in 𝓝[≠] 0, cgl_K β ≠ 0) := by
  sorry

/-- The profile is a (spiral) continuation from a degree-one vortex. -/
theorem cgl_spiral_continuation :
    (∀ᶠ β in 𝓝 0, IsSmoothSpiral (cgl_f β) cgl_D (cgl_ω₀ β)
      1 (cgl_U β) (cgl_K β) (cgl_w β)) ∧
    (∀ x, ContinuousAt (cgl_U · x) 0) ∧
    (∃ V : ℝ → ℝ, ∀ x, cgl_U 0 x = V ‖x‖ • x) := by
  sorry

/-- The spiral satisfies the hypotheses of the nonlinear stability theorem. -/
theorem cgl_spiral_satisfies_hypotheses : ∀ᶠ β in 𝓝[≠] 0,
    IsSmoothParabolic (cgl_f β) cgl_D ∧
    IsSmoothSpiral (cgl_f β) cgl_D (cgl_ω₀ β) 1 (cgl_U β) (cgl_K β) (cgl_w β) ∧
    IsStableOutgoingWaveTrain (cgl_f β) cgl_D (cgl_K β) (cgl_ω₀ β) (cgl_w β) ∧
    IsStableCore (cgl_f β) cgl_D (cgl_ω₀ β) (cgl_U β) := by
  sorry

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
