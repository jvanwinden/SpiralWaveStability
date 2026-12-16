/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.PDE.LinearComparison
public import SpiralWave.General.PDE.SecondVariationComparison
public import SpiralWave.General.PDE.TimeDependentMildSmooth

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function Set
open scoped ContDiff Laplacian NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-! Smooth globally Lipschitz reaction cutoffs and their removal. -/

section
variable {f g : H → H} {D : H →ₗ[ℝ] H}

/-- A smooth reaction can be replaced by a smooth globally Lipschitz reaction
which agrees on any prescribed positive-radius state-space ball. -/
theorem exists_reaction_cutoff (hf : ContDiff ℝ ∞ f) {R : ℝ} (hR : 0 < R) :
    ∃ g : H → H, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∃ L : ℝ≥0, LipschitzWith L g ∧ ∀ x, ‖x‖ ≤ R → g x = f x := by
  let b : ContDiffBump (0 : H) := ⟨R, R + 1, hR, by linarith⟩
  let g : H → H := fun x ↦ b x • f x
  have hg : ContDiff ℝ ∞ g := b.contDiff.smul hf
  have hgc : HasCompactSupport g := b.hasCompactSupport.smul_right
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by simp)
  refine ⟨g, hg, hgc, L, hL, ?_⟩
  intro x hx
  change b x • f x = f x
  rw [b.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)]
  exact one_smul ℝ (f x)

omit [FiniteDimensional ℝ H] in
theorem IsRDESolution.of_reaction_eq {u : ℝ → ℝ^2 → H}
    (h : IsRDESolution g D u) (heq : ∀ t > 0, ∀ x, g (u t x) = f (u t x)) :
    IsRDESolution f D u := by
  refine ⟨h.cont, h.bounded, h.smooth, fun t ht x ↦ ?_⟩
  rw [← heq t ht x]
  exact h.pde t ht x
end

/-! Global evolution for a smooth globally Lipschitz reaction. -/

variable {f : H → H} {D : H →ₗ[ℝ] H} {L : ℝ≥0}

namespace IsSmoothParabolic
variable (h : IsSmoothParabolic f D) (hf : LipschitzWith L f)

def nonlinearEvolution (t : ℝ) (u : BUC (ℝ^2) H) : BUC (ℝ^2) H :=
  h.diffusionSemigroup.globalPath (BUC.compLipschitz f hf) (BUC.lipschitz_compLipschitz f hf) u t

theorem nonlinearEvolution_mild (u : BUC (ℝ^2) H) :
    h.diffusionSemigroup.IsGlobalMild (BUC.compLipschitz f hf) u
      (fun t ↦ h.nonlinearEvolution hf t u) :=
  h.diffusionSemigroup.globalPath_mild _ (BUC.lipschitz_compLipschitz f hf) u

@[simp] theorem nonlinearEvolution_zero (u : BUC (ℝ^2) H) : h.nonlinearEvolution hf 0 u = u :=
  (h.nonlinearEvolution_mild hf u).2.1 0 le_rfl

theorem nonlinearEvolution_add (u : BUC (ℝ^2) H) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    h.nonlinearEvolution hf (s + t) u =
      h.nonlinearEvolution hf t (h.nonlinearEvolution hf s u) :=
  h.diffusionSemigroup.globalPath_add _ (BUC.lipschitz_compLipschitz f hf) u hs ht

/-- All spatial derivatives are BUC and continuous in positive time. -/
theorem nonlinearEvolution_regularity (u : BUC (ℝ^2) H) (k : ℕ) :
    SpatialRegularity .buc k (Ioi 0) (fun t x ↦ h.nonlinearEvolution hf t u x) := by
  have hu := h.nonlinearEvolution_mild hf u
  induction k with
  | zero => exact SpatialRegularity.zero_of_continuousOn hu.1.continuousOn
  | succ k ih =>
      exact h.spatial_step ((BUC.lipschitz_compLipschitz f hf).continuous.comp hu.1)
        hu.2.2 (ih.comp f h.smooth)

theorem nonlinearEvolution_isRDESolution (u : BUC (ℝ^2) H) :
    IsRDESolution f D (fun t x ↦ h.nonlinearEvolution hf t u x) := by
  have hu := h.nonlinearEvolution_mild hf u
  have hreg := h.nonlinearEvolution_regularity hf u
  have hd {t : ℝ} (ht : 0 < t) := h.classical_derivative hu.1
    ((BUC.lipschitz_compLipschitz f hf).continuous.comp hu.1) hu.2.2 (hreg 2) ht
  exact {
    cont := fun _ _ ↦ BUC.uniformContinuousOn_slab hu.1.continuousOn
    bounded := fun _ _ ↦ BUC.isBounded_slab hu.1.continuousOn
    smooth := spaceTime_smooth_of_evolution (D := D) (J := fun t x ↦ f (h.nonlinearEvolution hf t u x))
      hreg (fun _ ht ↦ hd ht) (fun _ _ hreg ↦ hreg.comp f h.smooth)
    pde := fun _ ht x ↦ (hd ht x).deriv }

end IsSmoothParabolic

/-- Uniqueness for the globally Lipschitz reaction used in the evolution. -/
theorem IsRDESolution.eq_of_lipschitz {u v : ℝ → ℝ^2 → H}
    (hu : IsRDESolution f D u) (hv : IsRDESolution f D v)
    (h : IsSmoothParabolic f D) (hf : LipschitzWith L f) (hi : u 0 = v 0)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ^2) : u t x = v t x := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [hi]
  obtain ⟨M, _, hb⟩ := hu.sub_bound hv ht
  apply sub_eq_zero.mp
  exact h.eq_zero_of_linear_growth_forcing L.coe_nonneg
    ((hu.continuousOn_slab ht).sub (hv.continuousOn_slab ht))
    ((hu.smooth.sub hv.smooth).of_le (by simp))
    (fun _ hs ↦ ((hu.spatial_contDiff hs.1).sub (hv.spatial_contDiff hs.1)).of_le (by simp))
    (fun _ hs y ↦ hu.hasDerivAt_difference hv hs.1 y)
    (fun y ↦ by rw [hi, sub_self]) hb
    (fun _ _ _ ↦ lipschitzWith_iff_norm_sub_le.mp hf _ _) t ⟨ht.le, le_rfl⟩ x

theorem IsSmoothParabolic.nonlinearEvolution_eq (h : IsSmoothParabolic f D)
    (hf : LipschitzWith L f) {u : ℝ → BUC (ℝ^2) H}
    (hu : IsRDESolution f D (fun t x ↦ u t x)) {u₀ : BUC (ℝ^2) H} (hi : u 0 = u₀)
    {t : ℝ} (ht : 0 ≤ t) : h.nonlinearEvolution hf t u₀ = u t := by
  apply BUC.ext
  exact (h.nonlinearEvolution_isRDESolution hf u₀).eq_of_lipschitz hu h hf
    (by rw [h.nonlinearEvolution_zero, hi]) ht

/-- Cut off outside the range of a bounded solution to apply positive-time smoothing. -/
theorem IsRDESolution.bounded_spatial_regularity {u : ℝ → BUC (ℝ^2) H}
    (hu : IsRDESolution f D (fun t x ↦ u t x)) (h : IsSmoothParabolic f D)
    {B : ℝ} (hb : ∀ t > 0, ∀ x, ‖u t x‖ ≤ B) (k : ℕ) :
    SpatialRegularity .buc k (Ioi 0) (fun t x ↦ u t x) := by
  obtain ⟨g, hg, _, L, hgL, heq⟩ := exists_reaction_cutoff h.smooth
    (by positivity : 0 < |B| + 1)
  have p : IsSmoothParabolic g D := ⟨hg, h.elliptic, h.finite_dim⟩
  have hv : IsRDESolution g D (fun t x ↦ u t x) := hu.of_reaction_eq fun t ht x ↦
    (heq _ ((hb t ht x).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)))).symm
  apply (p.nonlinearEvolution_regularity hgL (u 0) k).congr
  intro t ht x
  rw [p.nonlinearEvolution_eq hgL hv rfl ht.le]

end SpiralWave
