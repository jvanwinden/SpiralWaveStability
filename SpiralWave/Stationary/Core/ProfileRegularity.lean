/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Stationary.FarField.Asymptotics
public import SpiralWave.General.PDE.ClassicalBUCRegularity
public import SpiralWave.General.FunctionSpaces.ComplexWeightedSpace

@[expose] public noncomputable section

namespace SpiralWave
open Function InnerProductSpace Set
open scoped ContDiff Laplacian NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

namespace IsSmoothSpiral
variable (h : IsSmoothSpiral f D ω₀ m U K w) (hw : ContDiff ℝ ∞ w)

include h hw in
/-- The same planar approximation controls small translations and rotations
of both the profile and its angular derivative, even at zero angular velocity. -/
theorem uniform_motion :
    ∀ ε > 0, ∃ δ > 0, ∀ α : ℝ, |α| < δ → ∀ x y, dist x y < δ →
      dist (U x) (U (rotate α y)) < ε ∧
      dist (aderiv U x) (aderiv U (rotate α y)) < ε := by
  let V (x : ℝ^2) := (U x, aderiv U x)
  let W (t : ℝ) := (w t, m • deriv w t)
  have hc : ContDiff ℝ ∞ V := h.smooth.prodMk (contDiff_aderiv h.smooth)
  obtain ⟨B, hB, hLip, Φ, hfit⟩ := h.uniform_local_planar_approximation hw
  intro ε hε
  obtain ⟨R, hR, hlocal⟩ := hfit 1 zero_le_one (ε / 3) (by positivity)
  have hr : Continuous (fun p : ℝ × ℝ^2 ↦ V (rotate p.1 p.2)) := by
    simpa using (contDiff_rotating_profile hc (-1)).continuous
  obtain ⟨δ, hδ, hcore⟩ := uniform_at_compact (isCompact_closedBall (0 : ℝ × ℝ^2) R) hr hε
  let C := |(m : ℝ)| + |K|
  have hC : 0 ≤ C := by unfold C; positivity
  let d := min (min δ 1) (ε / 3 / (B * C + 1))
  have hd' : 0 < d := by unfold d; positivity
  refine ⟨d, hd', fun α hα x y hxy ↦ ?_⟩
  change dist (V x).1 (V (rotate α y)).1 < ε ∧ dist (V x).2 (V (rotate α y)).2 < ε
  rw [← max_lt_iff, ← Prod.dist_eq]
  have h1 : d ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hy : ‖y - x‖ < d := by rwa [← dist_eq_norm, dist_comm]
  by_cases hx : ‖x‖ < R
  · have hh : dist ((0, x) : ℝ × ℝ^2) (α, y) < δ := by
      rw [Prod.dist_eq, dist_zero_left, Real.norm_eq_abs]
      exact (max_lt hα hxy).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    rw [dist_comm] at hh
    rw [dist_comm]
    simpa using hcore (α, y) (0, x) (by simp [Prod.norm_def, hx.le]) hh
  obtain ⟨r, hr, θ, rfl⟩ := exists_polarPoint x
  rw [norm_polarPoint, abs_of_nonneg hr, not_lt] at hx
  let z := y - polarPoint r θ
  have hv := hlocal r hx θ α z (hy.le.trans h1)
  have hu := hlocal r hx θ 0 0 (by simp)
  simp only [z, add_sub_cancel, add_zero, rotate_zero, inner_zero_right, mul_zero] at hu hv
  rw [dist_eq_norm]
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
  refine lt_of_le_of_lt (add_le_add hu.le ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hLip _ _) (le_trans (norm_sub_rev _ _).le hv.le)))) ?_
  have hz : |⟪polarPoint 1 θ, z⟫_ℝ| ≤ d :=
    (abs_real_inner_le_norm _ _).trans (by simpa [norm_polarPoint] using hy.le)
  rw [show Φ r + (m : ℝ) * θ - (Φ r + m * (θ + α) + K * ⟪polarPoint 1 θ, z⟫_ℝ) =
    -(m * α + K * ⟪polarPoint 1 θ, z⟫_ℝ) by ring, abs_neg]
  have hb : |(m : ℝ) * α + K * ⟪polarPoint 1 θ, z⟫_ℝ| ≤ C * d := by
    apply (abs_add_le _ _).trans
    unfold C
    rw [abs_mul, abs_mul, add_mul]
    gcongr
  have hs := (le_div_iff₀ (by positivity : 0 < B * C + 1)).mp
    (show d ≤ ε / 3 / (B * C + 1) from min_le_right _ _)
  linarith [mul_le_mul_of_nonneg_left hb hB]

include h hw in
theorem uniformContinuous :
    UniformContinuous U ∧ UniformContinuous (aderiv U) := by
  have hm (ε : ℝ) (he : 0 < ε) := h.uniform_motion hw ε he
  constructor <;> apply Metric.uniformContinuous_iff.mpr <;> intro ε he <;>
    obtain ⟨δ, hδ, hd⟩ := hm ε he <;> refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
  · simpa using (hd 0 (by simpa) x y hxy).1
  · simpa using (hd 0 (by simpa) x y hxy).2

def profileBUC : BUC (ℝ^2) H :=
  BUC.ofBounded U (h.uniformContinuous hw).1 (h.bounded_profile_and_aderiv hw).1

def angularBUC : BUC (ℝ^2) H :=
  BUC.ofBounded (aderiv U) (h.uniformContinuous hw).2 (h.bounded_profile_and_aderiv hw).2

def referenceBUC (t : ℝ) : BUC (ℝ^2) H := BUC.rotationPullback (-ω₀ * t) (h.profileBUC hw)

@[simp] theorem profileBUC_apply (x : ℝ^2) : h.profileBUC hw x = U x := rfl

theorem referenceBUC_zero_eq_profileBUC : h.referenceBUC hw 0 = h.profileBUC hw := by
  simp [referenceBUC]

@[simp] theorem angularBUC_apply (x : ℝ^2) : h.angularBUC hw x = aderiv U x := rfl

@[simp] theorem referenceBUC_apply (t : ℝ) (x : ℝ^2) :
    h.referenceBUC hw t x = U (rotate (-ω₀ * t) x) := rfl

theorem continuous_rotation :
    Continuous (fun θ ↦ BUC.rotationPullback θ (h.profileBUC hw)) ∧
    Continuous (fun θ ↦ BUC.rotationPullback θ (h.angularBUC hw)) := by
  constructor <;> apply UniformContinuous.continuous <;>
    apply BUC.uniformContinuous_rotationPullback <;> intro ε he <;>
    obtain ⟨δ, hδ, hd⟩ := h.uniform_motion hw ε he <;>
    refine ⟨δ, hδ, fun α ha x ↦ ?_⟩
  · simpa only [profileBUC_apply, norm_sub_rev, ← dist_eq_norm] using
      (hd α ha x x (by simpa)).1
  · simpa only [angularBUC_apply, norm_sub_rev, ← dist_eq_norm] using
      (hd α ha x x (by simpa)).2

theorem continuous_referenceBUC : Continuous (h.referenceBUC hw) :=
  (h.continuous_rotation hw).1.comp (continuous_const.mul continuous_id)

theorem referenceBUC_periodic : Function.Periodic (h.referenceBUC hw) (rotationPeriod ω₀) := by
  intro t
  apply BUC.ext
  intro x
  simp only [referenceBUC_apply, rotate_time_periodic ω₀ x t]

theorem referenceBUC_nat_mul (j : ℕ) :
    h.referenceBUC hw (j * rotationPeriod ω₀) = h.profileBUC hw := by
  simpa only [nsmul_eq_mul, zero_add, h.referenceBUC_zero_eq_profileBUC hw] using
    (h.referenceBUC_periodic hw).nsmul j 0

theorem referenceBUC_period : h.referenceBUC hw (rotationPeriod ω₀) = h.profileBUC hw := by
  simpa only [Nat.cast_one, one_mul] using h.referenceBUC_nat_mul hw 1

end IsSmoothSpiral

/-! Rotation identities and the differential equation for the reference orbit. -/
theorem IsSmoothSpiral.reference_pde
    (h : IsSmoothSpiral f D ω₀ m U K w) (t : ℝ) (x : ℝ^2) :
    deriv (fun s ↦ U (rotate (-ω₀ * s) x)) t =
      D (Δ (fun y ↦ U (rotate (-ω₀ * t) y)) x) + f (U (rotate (-ω₀ * t) x)) := by
  rw [(hasDerivAt_rotating_profile (h.smooth.differentiable (by simp)) ω₀ t x).deriv,
    laplacian_comp_rotate (h.smooth.of_le (by simp)), neg_smul]
  linear_combination (norm := module) -h.pde (rotate (-ω₀ * t) x)

/-- The unperturbed rotating profile satisfies all the challenge's solution
requirements, including the uniform continuity on every closed finite slab. -/
theorem IsSmoothSpiral.reference_solution
    (h : IsSmoothSpiral f D ω₀ m U K w) (hw : ContDiff ℝ ∞ w) :
    IsRDESolution f D (fun t x ↦ h.referenceBUC hw t x) where
  cont := fun _ _ ↦ BUC.uniformContinuousOn_slab (h.continuous_referenceBUC hw).continuousOn
  bounded := fun _ _ ↦ BUC.isBounded_slab (h.continuous_referenceBUC hw).continuousOn
  smooth := (contDiff_rotating_profile h.smooth ω₀).contDiffOn
  pde := fun t _ x ↦ h.reference_pde t x

variable [FiniteDimensional ℝ H]

/-! Smooth rotation and translation modes of a stationary profile. -/

section
def coreRotationMode
    (U : ℝ^2 → H) (x : ℝ^2) : ComplexState H := realToComplex (aderiv U x)

def coreTranslationMode (U : ℝ^2 → H) (v x : ℝ^2) : ComplexState H :=
  realToComplex (fderiv ℝ U x v)

def coreSymmetryCombination (U : ℝ^2 → H) (a b c : ℂ) : ℝ^2 → ComplexState H :=
  a • coreRotationMode U + b • coreTranslationMode U !₂[1, 0] + c • coreTranslationMode U !₂[0, 1]

theorem mem_coreSymmetrySubspace_iff {v : ℝ^2 → ComplexState H} :
    v ∈ coreSymmetrySubspace U ↔ ∃ a b c : ℂ, coreSymmetryCombination U a b c = v :=
  Submodule.mem_span_triple
end

/-! Bounded spatial derivatives of the reference profile from parabolic smoothing. -/
theorem IsSmoothSpiral.reference_hasBUCRegularity (hs : IsSmoothSpiral f D ω₀ m U K w)
    (h : IsSmoothParabolic f D) (hw : ContDiff ℝ ∞ w) (k : ℕ) :
    SpatialRegularity .buc k (Ioi 0) (fun t x ↦ hs.referenceBUC hw t x) :=
  (hs.reference_solution hw).bounded_spatial_regularity h (B := ‖hs.profileBUC hw‖)
    (fun t _ x ↦ (hs.profileBUC hw).norm_apply_le (rotate (-ω₀ * t) x)) k

/-! The gradient and tangent space of the Euclidean symmetry orbit. -/

namespace IsSmoothSpiral
section
variable (h : IsSmoothSpiral f D ω₀ m U K w) (hw : ContDiff ℝ ∞ w)

/-- Evaluate the regularized gradient at a positive time when the profile has returned. -/
def gradientBUC (hp : IsSmoothParabolic f D) : BUC (ℝ^2) (ℝ^2 →L[ℝ] H) :=
  (h.reference_hasBUCRegularity hp hw 1).derivative.zero.choose (rotationPeriod ω₀)

@[simp] theorem gradientBUC_apply (hp : IsSmoothParabolic f D) (x : ℝ^2) :
    h.gradientBUC hw hp x = fderiv ℝ U x := by
  have he := (h.reference_hasBUCRegularity hp hw 1).derivative.zero.choose_spec.2
    (rotationPeriod ω₀) (rotationPeriod_pos ω₀) x
  dsimp only at he
  rw [h.referenceBUC_period hw] at he
  exact he

theorem norm_fderiv_le (hp : IsSmoothParabolic f D) (x : ℝ^2) :
    ‖fderiv ℝ U x‖ ≤ ‖h.gradientBUC hw hp‖ := by
  rw [← h.gradientBUC_apply hw hp]
  exact BUC.norm_apply_le _ _
end

section
variable (h : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D) (hw : ContDiff ℝ ∞ w)

/-! The C¹ Euclidean symmetry orbit and its exact tangent span in BUC. -/
def symmetryOrbit (p : ℝ × ℝ^2) : BUC (ℝ^2) H := BUC.symmetryOrbit (h.profileBUC hw) p

omit [FiniteDimensional ℝ H] in
@[simp] theorem symmetryOrbit_apply (p : ℝ × ℝ^2) (x : ℝ^2) :
    h.symmetryOrbit hw p x = U (rotate p.1 (x - p.2)) := BUC.symmetryOrbit_apply _ _ _

omit [FiniteDimensional ℝ H] in
@[simp] theorem symmetryOrbit_zero : h.symmetryOrbit hw 0 = h.profileBUC hw :=
  BUC.symmetryOrbit_zero _

def symmetryTangent : (ℝ × ℝ^2) →L[ℝ] BUC (ℝ^2) H :=
  BUC.symmetryDerivative (h.angularBUC hw) (h.gradientBUC hw hp) 0

@[simp] theorem symmetryTangent_apply (v : ℝ × ℝ^2) (x : ℝ^2) :
    h.symmetryTangent hp hw v x = v.1 • aderiv U x - fderiv ℝ U x v.2 := by
  simp only [symmetryTangent, BUC.symmetryDerivative_apply, Prod.fst_zero, Prod.snd_zero,
    sub_zero, rotate_zero, angularBUC_apply, gradientBUC_apply]

theorem symmetryOrbit_derivative :
    ContDiff ℝ 1 (h.symmetryOrbit hw) ∧ HasFDerivAt (h.symmetryOrbit hw) (h.symmetryTangent hp hw) 0 := by
  obtain ⟨hc, hd⟩ := BUC.symmetryOrbit_derivative (h.profileBUC hw) (h.angularBUC hw)
    (h.gradientBUC hw hp) (fun x ↦ by
      rw [h.gradientBUC_apply]
      exact (h.smooth.differentiable (by simp) x).hasFDerivAt)
    (fun _ ↦ rfl) (h.continuous_rotation hw)
  exact ⟨hc, hd 0⟩

/-- Taking real parts of the three complex generators gives a tangent parameter. -/
theorem mem_range_symmetryTangent (u : BUC (ℝ^2) H)
    (hu : (fun x ↦ realToComplex (u x)) ∈ coreSymmetrySubspace U) :
    u ∈ LinearMap.range (h.symmetryTangent hp hw).toLinearMap := by
  obtain ⟨a, b, c, he⟩ := mem_coreSymmetrySubspace_iff.mp hu
  refine ⟨(a.re, -(b.re • !₂[1, 0] + c.re • !₂[0, 1])), ?_⟩
  apply BUC.ext
  intro x
  change h.symmetryTangent hp hw _ x = _
  rw [symmetryTangent_apply, map_neg, sub_neg_eq_add, map_add, map_smul, map_smul]
  simpa [coreSymmetryCombination, coreRotationMode, coreTranslationMode,
    add_assoc] using congrArg vectorRe (congrFun he x)

/-! Uniform control of the Euclidean symmetry orbit of the time-dependent reference. -/
omit [FiniteDimensional ℝ H] in
theorem referenceBUC_symmetryOrbit_rotation (t : ℝ) (p : ℝ × ℝ^2) :
    BUC.symmetryOrbit (h.referenceBUC hw t) p =
      BUC.rotationPullback (-ω₀ * t) (h.symmetryOrbit hw (p.1, rotate (-ω₀ * t) p.2)) := by
  apply BUC.ext
  intro x
  rw [BUC.symmetryOrbit_apply, referenceBUC_apply, BUC.rotationPullback_apply, symmetryOrbit_apply]
  dsimp only
  rw [← map_sub, ← rotate_add, ← rotate_add, add_comm]

include hp in
theorem exists_referenceBUC_symmetryOrbit_bound :
    ∃ B ≥ 0, ∀ t : ℝ, ∀ p : ℝ × ℝ^2, ‖p‖ ≤ 1 →
      ‖BUC.symmetryOrbit (h.referenceBUC hw t) p - h.referenceBUC hw t‖ ≤ B * ‖p‖ := by
  have hs := (h.symmetryOrbit_derivative hp hw).1
  obtain ⟨B, hb⟩ := (isCompact_closedBall (0 : ℝ × ℝ^2) 1).exists_bound_of_continuousOn
    (hs.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t p hsmall ↦ ?_⟩
  let q := (p.1, rotate (-ω₀ * t) p.2)
  have he : ‖q‖ = ‖p‖ := by simp only [q, Prod.norm_def, norm_rotate]
  have hq : q ∈ Metric.closedBall (0 : ℝ × ℝ^2) 1 := by
    rwa [Metric.mem_closedBall, dist_zero_right, he]
  have hh := (convex_closedBall (0 : ℝ × ℝ^2) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hs.differentiable one_ne_zero z) hb (Metric.mem_closedBall_self zero_le_one) hq
  rw [sub_zero, he, symmetryOrbit_zero] at hh
  have href : h.referenceBUC hw t = BUC.rotationPullback (-ω₀ * t) (h.profileBUC hw) := rfl
  rw [h.referenceBUC_symmetryOrbit_rotation hw t p, href, ← map_sub, BUC.norm_rotationPullback]
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
end

end IsSmoothSpiral
end SpiralWave
