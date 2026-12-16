/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import Mathlib

/-!
# Nonlinear stability for reaction-diffusion relative equilibria

Reference solution: `U(R_{-ω₀ t} x)`.
Zero rotation, zero winding, and constant far fields are allowed.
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
def aderiv (v : ℝ^2 → E) (x : ℝ^2) := fderiv ℝ v x !₂[-x 1, x 0]

/-! ## Spiral -/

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

/-! ## Wave train stability -/

section WaveTrain

/-- Bloch equation `(L(ξ, ζ) - μ) v = b`.
The ansatz is `exp(μ t + i ξ x₁ + i ζ x₂) v(K x₁ - Ω t)`. -/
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

section CoreStability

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

end CoreStability

section PDE

/-- Smooth reaction, normally elliptic diffusion, and finitely many components. -/
structure IsSmoothParabolic : Prop where
  smooth : ContDiff ℝ ∞ f
  elliptic : ∀ μ ∈ spectrum ℂ D[ℂ], μ.re > 0
  finite_dim : FiniteDimensional ℝ E

/-- Global classical solution with a BUC initial trace. -/
structure IsRDESolution (u : ℝ → ℝ^2 → E) : Prop where
  cont : ∀ T > 0, UniformContinuousOn (uncurry u) (Icc 0 T ×ˢ univ)
  bounded : ∀ T > 0, IsBounded (uncurry u '' (Icc 0 T ×ˢ univ))
  smooth : ContDiffOn ℝ ∞ (uncurry u) (Ioi 0 ×ˢ univ)
  pde : ∀ t > 0, ∀ x, deriv (fun s ↦ u s x) t = D (Δ (u t) x) + f (u t x)

end PDE

end SpiralWave
