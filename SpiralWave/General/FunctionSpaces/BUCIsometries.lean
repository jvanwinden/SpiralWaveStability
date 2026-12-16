/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Geometry.PolarGeometry

@[expose] public noncomputable section

namespace SpiralWave
open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Topology

namespace BUC
section
variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! Pullback by a fixed linear spatial isometry on BUC. -/
def precompIsometry (e : V ≃ₗᵢ[ℝ] V) : BUC V E →L[ℝ] BUC V E :=
  precomp e e.isometry.uniformContinuous

@[simp] theorem precompIsometry_apply (e : V ≃ₗᵢ[ℝ] V) (u : BUC V E) (x : V) :
    precompIsometry e u x = u (e x) := rfl

@[simp] theorem norm_precompIsometry (e : V ≃ₗᵢ[ℝ] V) (u : BUC V E) :
    ‖precompIsometry e u‖ = ‖u‖ := by
  apply le_antisymm (norm_precomp_le _ _ _)
  apply (norm_le (norm_nonneg _)).mpr
  intro x
  change ‖u x‖ ≤ ‖precompIsometry e u‖
  simpa only [precompIsometry_apply, e.apply_symm_apply] using
    (precompIsometry e u).norm_apply_le (e.symm x)

theorem precompIsometry_postcomp (e : V ≃ₗᵢ[ℝ] V) (L : E →L[ℝ] F) (u : BUC V E) :
    precompIsometry e (postcomp L u) = postcomp L (precompIsometry e u) := by
  ext x
  rfl

/-! Affine spatial isometries and their inverse pullbacks on BUC. -/
def affinePullback (e : V ≃ₗᵢ[ℝ] V) (b : V) : BUC V E →L[ℝ] BUC V E :=
  (precompIsometry e).comp (translate b)

def affinePullbackInv (e : V ≃ₗᵢ[ℝ] V) (b : V) : BUC V E →L[ℝ] BUC V E :=
  (translate (-b)).comp (precompIsometry e.symm)

@[simp] theorem affinePullback_apply (e : V ≃ₗᵢ[ℝ] V) (b : V) (u : BUC V E) (x : V) :
    affinePullback e b u x = u (e x + b) := rfl

@[simp] theorem affinePullbackInv_apply (e : V ≃ₗᵢ[ℝ] V) (b : V) (u : BUC V E) (x : V) :
    affinePullbackInv e b u x = u (e.symm (x - b)) := by
  simp only [affinePullbackInv, ContinuousLinearMap.comp_apply, translate_apply,
    precompIsometry_apply, sub_eq_add_neg]

@[simp] theorem affinePullback_inverse (e : V ≃ₗᵢ[ℝ] V) (b : V) (u : BUC V E) :
    affinePullback e b (affinePullbackInv e b u) = u := by
  ext x
  simp

@[simp] theorem norm_affinePullback (e : V ≃ₗᵢ[ℝ] V) (b : V) (u : BUC V E) :
    ‖affinePullback e b u‖ = ‖u‖ := by
  simp only [affinePullback, ContinuousLinearMap.comp_apply, norm_precompIsometry, norm_translate]

@[simp] theorem norm_affinePullbackInv (e : V ≃ₗᵢ[ℝ] V) (b : V) (u : BUC V E) :
    ‖affinePullbackInv e b u‖ = ‖u‖ := by
  simp only [affinePullbackInv, ContinuousLinearMap.comp_apply, norm_translate, norm_precompIsometry]
end

/-! The radial weighted norm under affine changes of coordinates. -/
theorem norm_weighted_affinePullback_le
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : ℝ} (hη : 0 ≤ η) (e : V ≃ₗᵢ[ℝ] V) (b : V) (u : BUC V E) : ‖scalarAction
    (radialWeight hη 0) (affinePullback e b u)‖ ≤ Real.exp (η * ‖b‖) * ‖scalarAction (radialWeight hη 0) u‖ := by
  apply (norm_le (by positivity)).mpr
  intro x
  rw [scalarAction_apply, affinePullback_apply, norm_smul, radialWeight_apply, dist_zero_right,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left (norm_apply_le_weighted hη 0 u (e x + b))
    (Real.exp_pos _).le).trans
  rw [← mul_assoc, ← Real.exp_add, dist_zero_right]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hh := norm_add_le (e x) b
  rw [e.norm_map] at hh
  linarith [mul_le_mul_of_nonneg_left hh hη]

/-! Rotation pullbacks on BUC. -/
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rotationPullback (θ : ℝ) : BUC (ℝ^2) E →L[ℝ] BUC (ℝ^2) E := precompIsometry (rotationIsometry θ)

@[simp] theorem rotationPullback_apply (θ : ℝ) (u : BUC (ℝ^2) E) (x : ℝ^2) :
    rotationPullback θ u x = u (rotate θ x) := rfl

@[simp] theorem rotationPullback_zero (u : BUC (ℝ^2) E) : rotationPullback 0 u = u := by
  ext x
  simp

@[simp] theorem norm_rotationPullback (θ : ℝ) (u : BUC (ℝ^2) E) :
    ‖rotationPullback θ u‖ = ‖u‖ := norm_precompIsometry _ _

theorem uniformContinuous_rotationPullback (u : BUC (ℝ^2) E)
    (hr : ∀ ε > 0, ∃ δ > 0, ∀ α : ℝ, |α| < δ → ∀ x : ℝ^2,
      ‖u (rotate α x) - u x‖ < ε) : UniformContinuous (fun θ ↦ rotationPullback θ u) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := hr (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun {a b} hab ↦ ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (norm_le (by positivity : 0 ≤ ε / 2)).mpr
  intro x
  have hx := hh (a - b) (by simpa only [Real.dist_eq] using hab) (rotate b x)
  rw [← rotate_add, sub_add_cancel] at hx
  exact hx.le
end

/-! BUC fields as parameter derivatives and a pointwise criterion for C¹ maps. -/

section
variable {X P E : Type*} [UniformSpace X] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluate a BUC field of linear maps on a single parameter vector. -/
def parameterFieldL : BUC X (P →L[ℝ] E) →L[ℝ] P →L[ℝ] BUC X E :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun v ↦ postcomp (ContinuousLinearMap.apply ℝ E v) A
          map_add' := fun v w ↦ by ext x; exact (A x).map_add v w
          map_smul' := fun c v ↦ by ext x; exact (A x).map_smul c v }
      map_add' := fun A B ↦ by ext v x; rfl
      map_smul' := fun c A ↦ by ext v x; rfl } 1 (fun A v ↦ by
    rw [one_mul]
    apply (norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mpr
    intro x
    exact ((A x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (A.norm_apply_le x) (norm_nonneg v)))

@[simp] theorem parameterFieldL_apply (A : BUC X (P →L[ℝ] E)) (v : P) (x : X) :
    parameterFieldL A v x = A x v := rfl

end

/-! Translation differentiability and rotation continuity of BUC spatial derivatives. -/

section
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
variable [NormedSpace ℝ E]

theorem hasFDerivAt_translate (u : BUC V E) (A : BUC V (V →L[ℝ] E))
    (hu : ∀ x, HasFDerivAt u (A x) x) (b : V) :
    HasFDerivAt (fun a ↦ translate a u) (parameterFieldL (translate b A)) b := by
  apply hasFDerivAt_of_eval (parameterFieldL.continuous.comp (continuous_translate A))
  intro a x
  simpa only [ContinuousLinearMap.comp_id] using!
    (hu (x + a)).comp a ((hasFDerivAt_id a).const_add x)
end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Difference quotients converge uniformly in the angle since rotations are isometries. -/
theorem continuous_rotation_directional (u : BUC (ℝ^2) E) (A : BUC (ℝ^2) (ℝ^2 →L[ℝ] E))
    (hu : ∀ x, HasFDerivAt u (A x) x)
    (hr : Continuous (fun θ ↦ rotationPullback θ u)) (v : ℝ^2) :
    Continuous (fun θ ↦ rotationPullback θ (parameterFieldL A v)) := by
  let g (s : ℝ) := translate (s • v) u
  have hd : HasDerivAt g (parameterFieldL A v) 0 := by
    simpa only [zero_smul, one_smul, translate_zero, Function.comp_def, g] using!
      (hasFDerivAt_translate u A hu ((0 : ℝ) • v)).comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hc (s : ℝ) : Continuous (fun θ ↦ rotationPullback θ (g s)) := by
    have he (θ : ℝ) : rotationPullback θ (g s) =
        translate (rotate (-θ) (s • v)) (rotationPullback θ u) := by
      ext x
      simp only [g, rotationPullback_apply, translate_apply, map_add, rotate_rotate_neg]
    simp_rw [he]
    exact continuous_translate_comp ((continuous_iff_continuousAt.mpr fun θ ↦
      (hasDerivAt_rotate θ (s • v)).continuousAt).comp continuous_neg) hr
  have ht : TendstoUniformly (fun s θ ↦ rotationPullback θ (slope g 0 s))
      (fun θ ↦ rotationPullback θ (parameterFieldL A v)) (𝓝[≠] (0 : ℝ)) := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hd.tendsto_slope ε hε] with s hs θ
    rw [dist_comm]
    simpa only [dist_eq_norm, ← map_sub, norm_rotationPullback] using hs
  apply ht.continuous
  apply Eventually.frequently
  exact Eventually.of_forall fun s ↦ by
    simp only [slope_def_module, map_smul, map_sub]
    exact ((hc s).sub (hc 0)).const_smul ((s - 0)⁻¹)

theorem continuous_rotation_derivativeField (u : BUC (ℝ^2) E) (A : BUC (ℝ^2) (ℝ^2 →L[ℝ] E))
    (hu : ∀ x, HasFDerivAt u (A x) x)
    (hr : Continuous (fun θ ↦ rotationPullback θ u)) :
    Continuous (fun θ ↦ rotationPullback θ A) := by
  let b := stdOrthonormalBasis ℝ (ℝ^2)
  have he : (fun θ ↦ rotationPullback θ A) = fun θ ↦
      ofBasisApply b (fun i ↦ rotationPullback θ (parameterFieldL A (b i))) := by
    funext θ
    exact BUC.ext fun x ↦ (ofBasisApply_eq b _ (fun y ↦ A (rotate θ y)) (fun _ _ ↦ rfl) x).symm
  rw [he]
  exact continuous_finsetSum _ fun i _ ↦ (postcomp _).continuous.comp
    (continuous_rotation_directional u A hu hr (b i))

/-! Joint C¹ rotation and translation orbits in BUC, with their exact derivatives. -/
def symmetryOrbit (u : BUC (ℝ^2) E) (p : ℝ × ℝ^2) : BUC (ℝ^2) E :=
  translate (-p.2) (rotationPullback p.1 u)

@[simp] theorem symmetryOrbit_apply (u : BUC (ℝ^2) E) (p : ℝ × ℝ^2) (x : ℝ^2) :
    symmetryOrbit u p x = u (rotate p.1 (x - p.2)) := by
  simp only [symmetryOrbit, translate_apply, rotationPullback_apply, sub_eq_add_neg]

theorem symmetryOrbit_eq_affinePullback (u : BUC (ℝ^2) E) (p : ℝ × ℝ^2) :
    symmetryOrbit u p = affinePullback (rotationIsometry p.1) (-rotate p.1 p.2) u := by
  ext x
  simp only [symmetryOrbit_apply, affinePullback_apply, rotationIsometry_apply, map_add, map_neg,
    sub_eq_add_neg]

@[simp] theorem affinePullback_symmetryOrbit (u : BUC (ℝ^2) E) (p : ℝ × ℝ^2) :
    affinePullback (rotationIsometry (-p.1)) p.2 (symmetryOrbit u p) = u := by
  ext x
  simp

@[simp] theorem symmetryOrbit_zero (u : BUC (ℝ^2) E) : symmetryOrbit u 0 = u := by
  simp only [symmetryOrbit, Prod.fst_zero, Prod.snd_zero, neg_zero,
    rotationPullback_zero, translate_zero]

theorem continuous_symmetryOrbit (u : BUC (ℝ^2) E)
    (hr : Continuous (fun θ ↦ rotationPullback θ u)) : Continuous (symmetryOrbit u) :=
  continuous_translate_comp continuous_snd.neg (hr.comp continuous_fst)

def symmetryDerivative (a : BUC (ℝ^2) E) (A : BUC (ℝ^2) (ℝ^2 →L[ℝ] E))
    (p : ℝ × ℝ^2) : (ℝ × ℝ^2) →L[ℝ] BUC (ℝ^2) E :=
  ((StrongDual.smulRightL ℝ ℝ (BUC (ℝ^2) E) (ContinuousLinearMap.id ℝ ℝ))
    (symmetryOrbit a p)).coprod (-((parameterFieldL (symmetryOrbit A p)).comp (rotationCLM p.1)))

@[simp] theorem symmetryDerivative_apply (a : BUC (ℝ^2) E) (A : BUC (ℝ^2) (ℝ^2 →L[ℝ] E))
    (p v : ℝ × ℝ^2) (x : ℝ^2) :
    symmetryDerivative a A p v x = v.1 • a (rotate p.1 (x - p.2)) -
      A (rotate p.1 (x - p.2)) (rotate p.1 v.2) := by
  change v.1 • symmetryOrbit a p x + -symmetryOrbit A p x (rotate p.1 v.2) = _
  simp only [symmetryOrbit_apply, sub_eq_add_neg]

/-- The angular and spatial derivatives give the two partial derivatives of
the orbit, continuously in the joint parameter. -/
theorem symmetryOrbit_derivative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u a : BUC (ℝ^2) E) (A : BUC (ℝ^2) (ℝ^2 →L[ℝ] E))
    (hu : ∀ x, HasFDerivAt u (A x) x)
    (ha : ∀ x, aderiv (u : ℝ^2 → E) x = a x)
    (hr : Continuous (fun θ ↦ rotationPullback θ u) ∧ Continuous (fun θ ↦ rotationPullback θ a)) :
    ContDiff ℝ 1 (symmetryOrbit u) ∧
      ∀ p, HasFDerivAt (symmetryOrbit u) (symmetryDerivative a A p) p := by
  let T := StrongDual.smulRightL ℝ ℝ (BUC (ℝ^2) E) (ContinuousLinearMap.id ℝ ℝ)
  let B (p : ℝ × ℝ^2) := -((parameterFieldL (symmetryOrbit A p)).comp (rotationCLM p.1))
  have ht := T.continuous.comp (continuous_symmetryOrbit a hr.2)
  have hA := continuous_rotation_derivativeField u A hu hr.1
  have hb : Continuous B := ((parameterFieldL.continuous.comp (continuous_symmetryOrbit A hA)).clm_comp
    (continuous_rotationCLM.comp continuous_fst)).neg
  have hc : Continuous (symmetryDerivative a A) :=
    (ht.clm_comp (continuous_const (y := ContinuousLinearMap.fst ℝ ℝ (ℝ^2)))).add
      (hb.clm_comp (continuous_const (y := ContinuousLinearMap.snd ℝ ℝ (ℝ^2))))
  suffices hd : ∀ p, HasFDerivAt (symmetryOrbit u) (symmetryDerivative a A p) p from
    ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_, hc, hd⟩, hd⟩
  apply hasFDerivAt_of_eval hc
  intro p x
  apply HasStrictFDerivAt.hasFDerivAt
  apply hasStrictFDerivAt_uncurry_coprod
    (f := fun θ b ↦ symmetryOrbit u (θ, b) x)
    (f₁ := fun θ b ↦ (evaluation x).comp (T (symmetryOrbit a (θ, b))))
    (f₂ := fun θ b ↦ (evaluation x).comp (B (θ, b)))
    (Eventually.of_forall fun q ↦ ?_) (Eventually.of_forall fun q ↦ ?_)
    (continuous_const.clm_comp ht).continuousAt (continuous_const.clm_comp hb).continuousAt
  · have hd := hasDerivAt_comp_rotate (fun y ↦ (hu y).differentiableAt) q.1 (x - q.2)
    rw [ha] at hd
    simpa only [symmetryOrbit_apply] using! hd.hasFDerivAt
  · have hd := (hu (rotate q.1 (x - q.2))).comp q.2
      ((rotationCLM q.1).hasFDerivAt.comp q.2 ((hasFDerivAt_id q.2).const_sub x))
    simp only [symmetryOrbit_apply]
    apply hd.congr_fderiv
    ext v
    change A _ (rotationCLM q.1 (-v)) = -symmetryOrbit A q x (rotationCLM q.1 v)
    rw [map_neg, map_neg, symmetryOrbit_apply]
end BUC
end SpiralWave
