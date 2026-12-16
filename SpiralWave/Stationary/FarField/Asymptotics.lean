/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Periodic.PeriodicInversion
public import SpiralWave.General.Geometry.PolarGeometry

@[expose] public noncomputable section

namespace SpiralWave
open Complex Filter Function InnerProductSpace Set
open scoped ContDiff Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section
variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

/-- Uniform far-field convergence gives a common planar approximation for
the profile and its angular derivative, uniform in the observing angle. -/
theorem IsSmoothSpiral.uniform_local_planar_approximation
    (h : IsSmoothSpiral f D ω₀ m U K w) (hw : ContDiff ℝ ∞ w) :
    let V := fun x ↦ (U x, aderiv U x)
    let W := fun t ↦ (w t, m • deriv w t)
    ∃ B ≥ 0, (∀ a b, ‖W a - W b‖ ≤ B * |a - b|) ∧ ∃ Φ : ℝ → ℝ,
      ∀ S ≥ 0, ∀ ε > 0, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ θ β : ℝ, ∀ y : ℝ^2, ‖y‖ ≤ S →
        ‖V (rotate β (polarPoint R θ + y)) -
          W (Φ R + m * (θ + β) + K * ⟪polarPoint 1 θ, y⟫_ℝ)‖ < ε := by
  intro V W
  have hp : Periodic W (2 * Real.pi) := fun t ↦
    Prod.ext (h.periodic t) (congrArg (m • ·) (periodic_deriv h.periodic t))
  obtain ⟨B, hB, hLip⟩ := exists_periodic_lipschitz_bound Real.two_pi_pos.ne'
    (show ContDiff ℝ ∞ W from hw.prodMk (hw.deriv'.const_smul m)) hp
  obtain ⟨Φ, hd, ht, hu⟩ := h.asymptotic
  exact ⟨B, hB, hLip, Φ, fun _ hS _ hε ↦ polar_asymptotic_planar_approximation
    (U := V) (w := W) (hd.differentiable (by simp)) ht hu hB hLip hS hε⟩

theorem IsSmoothSpiral.bounded_profile_and_aderiv
    (h : IsSmoothSpiral f D ω₀ m U K w) (hw : ContDiff ℝ ∞ w) :
    (∃ C : ℝ, ∀ x, ‖U x‖ ≤ C) ∧ (∃ C : ℝ, ∀ x, ‖aderiv U x‖ ≤ C) := by
  obtain ⟨_, _, _, Φ, hlocal⟩ := h.uniform_local_planar_approximation hw
  obtain ⟨R, _, hR⟩ := hlocal 0 le_rfl 1 zero_lt_one
  let W := fun t ↦ (w t, m • deriv w t)
  have hp : Periodic W (2 * Real.pi) := fun t ↦
    Prod.ext (h.periodic t) (congrArg (m • ·) (periodic_deriv h.periodic t))
  obtain ⟨B, hB⟩ := (hp.isBounded_of_continuous Real.two_pi_pos.ne'
    (hw.continuous.prodMk ((hw.continuous_deriv (by simp)).const_smul m))).exists_norm_le
  obtain ⟨C, hc⟩ := bounded_of_polar_bound (h.smooth.continuous.prodMk
    (contDiff_aderiv h.smooth).continuous) (R := R) (B := 1 + B) (by
      intro r hr θ
      have he := hR r hr θ 0 0 (by simp)
      rw [add_zero, rotate_zero] at he
      exact (norm_le_norm_sub_add _ _).trans (add_le_add he.le (hB _ (mem_range_self _))))
  exact ⟨⟨C, fun x ↦ (le_max_left _ _).trans (hc x)⟩,
    ⟨C, fun x ↦ (le_max_right _ _).trans (hc x)⟩⟩

/-! Local uniform convergence of the actual spiral's linearized reaction coefficients. -/
local instance localPlanarCoefficientNormedAddCommGroup : NormedAddCommGroup (H →L[ℝ] H) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem IsSmoothSpiral.uniform_local_planar_coefficient
    (h : IsSmoothSpiral f D ω₀ m U K w) (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w) :
    ∃ Φ : ℝ → ℝ,
      ∀ S ≥ 0, ∀ ε > 0, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ θ t : ℝ, ∀ y : ℝ^2, ‖y‖ ≤ S →
        ‖fderiv ℝ f (U (rotate (-ω₀ * t) (polarPoint R θ + y))) -
          fderiv ℝ f (w (Φ R + (m : ℝ) * θ + K * ⟪polarPoint 1 θ, y⟫_ℝ - ((m : ℝ) * ω₀) * t))‖ < ε := by
  obtain ⟨_, _, _, Φ, hprofile⟩ := h.uniform_local_planar_approximation hw
  have hc := h.periodic.compact_of_continuous Real.two_pi_pos.ne' hw.continuous
  refine ⟨Φ, fun S hS ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hd⟩ := uniform_at_compact hc (hf.continuous_fderiv (by simp)) hε
  obtain ⟨R₀, hR₀, hlocal⟩ := hprofile S hS δ hδ
  refine ⟨R₀, hR₀, fun R hR θ t y hy ↦ ?_⟩
  have hh := hlocal R hR θ (-ω₀ * t) y hy
  rw [show Φ R + (m : ℝ) * (θ + -ω₀ * t) + K * ⟪polarPoint 1 θ, y⟫_ℝ =
    Φ R + m * θ + K * ⟪polarPoint 1 θ, y⟫_ℝ - m * ω₀ * t by ring] at hh
  rw [Prod.norm_def, max_lt_iff] at hh
  rw [← dist_eq_norm]
  exact hd _ _ (mem_range_self _) (by rw [dist_eq_norm]; exact hh.1)
end
end SpiralWave
