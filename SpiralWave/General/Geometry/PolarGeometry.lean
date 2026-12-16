/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Calculus.DirectionalLaplacian
public import SpiralWave.General.Calculus.Interpolation
public import SpiralWave.General.FunctionSpaces.WeightedEstimates

@[expose] public noncomputable section

namespace SpiralWave
open Complex Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff Laplacian Topology

section
/-! Rotation identities, derivatives, and invariance of the Laplacian. -/
@[simp] theorem rotate_apply_zero (θ : ℝ) (x : ℝ^2) :
    rotate θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by
  simp [rotate, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

@[simp] theorem rotate_apply_one (θ : ℝ) (x : ℝ^2) :
    rotate θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by
  simp [rotate, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

@[simp] theorem rotate_zero (x : ℝ^2) : rotate 0 x = x := by
  ext i
  fin_cases i <;> simp

theorem rotate_add (α β : ℝ) (x : ℝ^2) : rotate (α + β) x = rotate α (rotate β x) := by
  ext i
  fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

@[simp] theorem rotate_neg_rotate (θ : ℝ) (x : ℝ^2) : rotate (-θ) (rotate θ x) = x := by
  rw [← rotate_add, neg_add_cancel, rotate_zero]

@[simp] theorem rotate_rotate_neg (θ : ℝ) (x : ℝ^2) : rotate θ (rotate (-θ) x) = x := by
  rw [← rotate_add, add_neg_cancel, rotate_zero]

@[simp] theorem norm_rotate (θ : ℝ) (x : ℝ^2) : ‖rotate θ x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, rotate_apply_zero, rotate_apply_one]
  calc
    (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
        (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
    _ = x 0 ^ 2 + x 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]

/-- The rotation from the challenge, equipped with its inverse and isometry. -/
def rotationIsometry (θ : ℝ) : ℝ^2 ≃ₗᵢ[ℝ] ℝ^2 where
  toLinearEquiv :=
    { toLinearMap := rotate θ
      invFun := rotate (-θ)
      left_inv := rotate_neg_rotate θ
      right_inv := rotate_rotate_neg θ }
  norm_map' := norm_rotate θ

@[simp] theorem rotationIsometry_apply (θ : ℝ) (x : ℝ^2) : rotationIsometry θ x = rotate θ x := rfl

theorem hasDerivAt_rotate (θ : ℝ) (x : ℝ^2) :
    HasDerivAt (fun α ↦ rotate α x) (!₂[-(rotate θ x) 1, (rotate θ x) 0]) θ := by
  have heq : (fun α ↦ rotate α x) =
      (fun α ↦ Real.cos α • x + Real.sin α • (!₂[-x 1, x 0] : ℝ^2)) := by
    funext α
    ext i
    fin_cases i <;> simp <;> ring
  rw [heq]
  convert ((Real.hasDerivAt_cos θ).smul_const x).add
    ((Real.hasDerivAt_sin θ).smul_const (!₂[-x 1, x 0] : ℝ^2)) using 1
  ext i
  fin_cases i <;> simp <;> ring

/-- Differentiation along a rotation is the challenge's angular derivative. -/
theorem hasDerivAt_comp_rotate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : ℝ^2 → E} (hU : Differentiable ℝ U) (θ : ℝ) (x : ℝ^2) :
    HasDerivAt (fun α ↦ U (rotate α x)) (aderiv U (rotate θ x)) θ :=
  (hU (rotate θ x)).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_rotate θ x)

theorem hasDerivAt_rotating_profile
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {U : ℝ^2 → H}
    (hU : Differentiable ℝ U) (ω₀ t : ℝ) (x : ℝ^2) :
    HasDerivAt (fun s ↦ U (rotate (-ω₀ * s) x))
      (-ω₀ • aderiv U (rotate (-ω₀ * t) x)) t := by
  simpa only [mul_one] using!
    (hasDerivAt_comp_rotate hU (-ω₀ * t) x).scomp t ((hasDerivAt_id t).const_mul (-ω₀))

theorem contDiff_rotating_profile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : ℝ^2 → E}
    (hU : ContDiff ℝ ∞ U) (ω₀ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ^2 ↦ U (rotate (-ω₀ * p.1) p.2)) := by
  apply hU.comp
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;>
    simp [rotate, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] <;> fun_prop

/-- The Laplacian is invariant under the challenge's rotations. -/
theorem laplacian_comp_rotate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : ℝ^2 → E}
    (hU : ContDiff ℝ 2 U) (θ : ℝ) (x : ℝ^2) : Δ (fun y ↦ U (rotate θ y)) x = Δ U (rotate θ x) := by
  let e := rotationIsometry θ
  let b := stdOrthonormalBasis ℝ (ℝ^2)
  change Δ (U ∘ e.toContinuousLinearEquiv.toContinuousLinearMap) x = Δ U (e x)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis U (b.map e)]
  dsimp only
  rw [e.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right hU x le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, OrthonormalBasis.map_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (iteratedFDeriv ℝ 2 U (e x))
  funext j
  fin_cases j <;> rfl

/-! Rotations as a norm-continuous family of continuous linear maps. -/
def rotationCLM (θ : ℝ) : ℝ^2 →L[ℝ] ℝ^2 :=
  (rotationIsometry θ).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem rotationCLM_apply (θ : ℝ) (x : ℝ^2) : rotationCLM θ x = rotate θ x := rfl

@[simp] theorem rotationCLM_zero : rotationCLM 0 = ContinuousLinearMap.id ℝ (ℝ^2) := by
  ext x i
  simp

theorem rotationCLM_cos_sin (θ : ℝ) :
    rotationCLM θ = Real.cos θ • rotationCLM 0 + Real.sin θ • rotationCLM (Real.pi / 2) := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  fin_cases i <;> simp [rotationCLM_apply, rotate_apply_zero, rotate_apply_one] <;> ring

theorem continuous_rotationCLM : Continuous rotationCLM := by
  have he : rotationCLM = fun θ ↦ Real.cos θ • rotationCLM 0 +
      Real.sin θ • rotationCLM (Real.pi / 2) := funext rotationCLM_cos_sin
  rw [he]
  exact (Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)

/-! A positive period for a rotating function, including zero angular velocity. -/
def rotationPeriod (ω₀ : ℝ) : ℝ := if ω₀ = 0 then 1 else 2 * Real.pi / |ω₀|

theorem rotationPeriod_pos (ω₀ : ℝ) : 0 < rotationPeriod ω₀ := by
  by_cases hω : ω₀ = 0
  · simp [rotationPeriod, hω]
  · simp only [rotationPeriod, ite_eq_right hω]
    exact div_pos (by positivity) (abs_pos.mpr hω)

theorem periodic_rotationPeriod {F : Type*} {v : ℝ → F}
    (hv : Function.Periodic v (2 * Real.pi)) (ω₀ : ℝ) :
    Function.Periodic v (ω₀ * rotationPeriod ω₀) := by
  rcases lt_trichotomy ω₀ 0 with hneg | hz | hpos
  · rw [rotationPeriod, ite_eq_right hneg.ne, abs_of_neg hneg, div_neg, mul_neg,
      mul_div_cancel₀ _ hneg.ne]
    exact hv.neg
  · simp [hz, Function.Periodic]
  · rw [rotationPeriod, ite_eq_right hpos.ne', abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne']
    exact hv

theorem rotate_time_periodic (ω₀ : ℝ) (x : ℝ^2) :
    Function.Periodic (fun t ↦ rotate (-ω₀ * t) x) (rotationPeriod ω₀) := by
  have hp : Function.Periodic (fun θ ↦ rotate θ x) (2 * Real.pi) := by
    intro θ
    ext i
    fin_cases i <;> simp
  intro t
  dsimp only
  rw [mul_add, neg_mul, neg_mul]
  exact (periodic_rotationPeriod hp ω₀).neg _

@[simp] theorem rotationPeriod_neg (ω₀ : ℝ) : rotationPeriod (-ω₀) = rotationPeriod ω₀ := by
  simp [rotationPeriod]

theorem rotate_positive_time_periodic (ω₀ : ℝ) (x : ℝ^2) :
    Function.Periodic (fun t ↦ rotate (ω₀ * t) x) (rotationPeriod ω₀) := by
  simpa only [neg_neg, rotationPeriod_neg] using rotate_time_periodic (-ω₀) x

/-! The angular derivative as a spatial derivative along the rotation field. -/
def angularDirection : ℝ^2 →L[ℝ] ℝ^2 :=
  (rotationIsometry (Real.pi / 2)).toContinuousLinearEquiv.toContinuousLinearMap

theorem angularDirection_apply (x : ℝ^2) : angularDirection x = !₂[-x 1, x 0] := by
  ext i
  fin_cases i <;> simp [angularDirection, rotationIsometry, rotate_apply_zero, rotate_apply_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem aderiv_eq_angularDirection (f : ℝ^2 → E) (x : ℝ^2) :
    aderiv f x = fderiv ℝ f x (angularDirection x) := by rw [angularDirection_apply]; rfl

theorem contDiff_aderiv
    {f : ℝ^2 → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (aderiv f) := by
  rw [funext (aderiv_eq_angularDirection f)]
  exact (hf.fderiv_right (by simp)).clm_apply angularDirection.contDiff

/-! Polar coordinates and boundedness from an exterior polar bound. -/

/-- Polar coordinates, including the origin and signed radii. -/
def polarPoint (r θ : ℝ) : ℝ^2 := !₂[r * Real.cos θ, r * Real.sin θ]

theorem norm_polarPoint (r θ : ℝ) : ‖polarPoint r θ‖ = |r| := by
  rw [EuclideanSpace.norm_eq]
  simp only [polarPoint, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have heq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq θ]
  rw [heq, Real.sqrt_sq_eq_abs]

theorem exists_polarPoint (x : ℝ^2) : ∃ r ≥ 0, ∃ θ, x = polarPoint r θ := by
  let z : ℂ := ⟨x 0, x 1⟩
  refine ⟨‖z‖, norm_nonneg _, z.arg, ?_⟩
  ext i
  fin_cases i
  · exact (Complex.norm_mul_cos_arg z).symm
  · exact (Complex.norm_mul_sin_arg z).symm

/-- A continuous function bounded outside a polar disk is bounded everywhere. -/
theorem bounded_of_polar_bound {E : Type*} [NormedAddCommGroup E]
    {v : ℝ^2 → E} (hv : Continuous v) {R B : ℝ}
    (hb : ∀ r ≥ R, ∀ θ, ‖v (polarPoint r θ)‖ ≤ B) : ∃ C : ℝ, ∀ x, ‖v x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ^2) (max R 0)).image hv).isBounded.exists_norm_le
  refine ⟨max C B, fun x ↦ ?_⟩
  obtain ⟨r, hr, θ, rfl⟩ := exists_polarPoint x
  by_cases hR : R ≤ r
  · exact (hb r hR θ).trans (le_max_right _ _)
  · apply (hC _ ?_).trans (le_max_left _ _)
    apply mem_image_of_mem
    simpa [Metric.mem_closedBall, dist_zero_right, norm_polarPoint, abs_of_nonneg hr]
      using (le_of_not_ge hR).trans (le_max_left R 0)

/-! Controlling transverse variation in a translated polar frame using the
angular derivative at the original origin. -/
theorem polarPoint_add_radius (r s θ : ℝ) :
    polarPoint (r + s) θ = polarPoint r θ + polarPoint s θ := by
  ext i
  fin_cases i <;> simp [polarPoint, add_mul]

theorem rotate_axis_eq_polarPoint (θ r : ℝ) : rotate θ !₂[r, 0] = polarPoint r θ := by
  ext i
  fin_cases i <;> simp [polarPoint, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : ℝ^2 → E} {A G : ℝ}

theorem norm_scaled_transverse_derivative {r b : ℝ} {a z v : ℝ^2}
    (hv : r • v = b • angularDirection a)
    (ha : ‖aderiv U (a + z)‖ ≤ A) (hg : ‖fderiv ℝ U (a + z)‖ ≤ G) :
    ‖r • fderiv ℝ U (a + z) v‖ ≤ |b| * (A + G * ‖z‖) := by
  rw [← map_smul, hv, map_smul, norm_smul, Real.norm_eq_abs]
  have hid : angularDirection a = angularDirection (a + z) - angularDirection z := by
    rw [map_add, add_sub_cancel_right]
  rw [hid, map_sub, ← aderiv_eq_angularDirection]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_sub_le _ _).trans
  apply add_le_add ha
  apply ((fderiv ℝ U (a + z)).le_opNorm _).trans
  have hn : ‖angularDirection z‖ = ‖z‖ := norm_rotate _ _
  rw [hn]
  exact mul_le_mul_of_nonneg_right hg (norm_nonneg _)

theorem polar_transverse_variation (hU : Differentiable ℝ U) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (ha : ∀ x, ‖aderiv U x‖ ≤ A) (hg : ∀ x, ‖fderiv ℝ U x‖ ≤ G)
    (r θ : ℝ) (x : ℝ^2) :
    |r| * ‖U (rotate θ x + polarPoint r θ) - U (polarPoint (r + x 0) θ)‖ ≤
      ‖x‖ * (A + G * ‖x‖) := by
  let a := polarPoint r θ
  let q := polarPoint (x 0) θ
  let v := rotate θ x - q
  have hv : r • v = x 1 • angularDirection a := by
    ext i
    fin_cases i <;> simp [v, q, angularDirection_apply, a, polarPoint] <;> ring
  let z := AffineMap.lineMap (k := ℝ) q (rotate θ x)
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖z t‖ ≤ ‖x‖ := by
    have hq : ‖q‖ ≤ ‖x‖ := by
      rw [norm_polarPoint]
      exact PiLp.norm_apply_le x 0
    rw [← dist_zero_right (z t), ← Metric.mem_closedBall]
    exact (convex_closedBall (0 : ℝ^2) ‖x‖).lineMap_mem
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact hq) (by simp) ht
  let g := fun t ↦ r • U (a + z t)
  have hd (t : ℝ) : HasDerivAt g (r • fderiv ℝ U (a + z t) v) t := by
    have hd : HasDerivAt z v t := AffineMap.hasDerivAt_lineMap
    exact ((hU _).hasFDerivAt.comp_hasDerivAt t (hd.const_add a)).const_smul r
  have hb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖r • fderiv ℝ U (a + z t) v‖ ≤ ‖x‖ * (A + G * ‖x‖) := by
    have := hz t ⟨ht.1, ht.2.le⟩
    apply (norm_scaled_transverse_derivative hv (ha _) (hg _)).trans
    gcongr
    exact PiLp.norm_apply_le x 1
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ ↦ (hd t).hasDerivWithinAt) hb
  simp only [g, z, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero, ← smul_sub, norm_smul,
    Real.norm_eq_abs] at hh
  rw [add_comm (rotate θ x), polarPoint_add_radius]
  exact hh

/-! Uniform control of angular displacement outside the unit disk. -/

/-- Cartesian coordinates as a complex number, preserving the Euclidean norm. -/
def planeComplex : ℝ^2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

@[simp] theorem planeComplex_apply (x : ℝ^2) : planeComplex x = x 0 + x 1 * I := rfl

theorem planeComplex_polar (r θ : ℝ) :
    planeComplex (polarPoint r θ) = (r : ℂ) * Complex.exp (θ * I) := by
  simp [planeComplex_apply, polarPoint, Complex.exp_mul_I, mul_add, mul_assoc]

theorem planeComplex_rotate (θ : ℝ) (x : ℝ^2) :
    planeComplex (rotate θ x) = Complex.exp (θ * I) * planeComplex x := by
  simp only [planeComplex_apply, rotate_apply_zero, rotate_apply_one,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.exp_mul_I]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem smul_polarPoint (a r θ : ℝ) : a • polarPoint r θ = polarPoint (a * r) θ := by
  ext i
  fin_cases i <;> simp [polarPoint, mul_assoc]

/-! Affine coordinates aligning a planar phase with a polar direction. -/
def planePhaseShift (K φ : ℝ) : ℝ^2 := (φ / K) • EuclideanSpace.basisFun (Fin 2) ℝ 0

@[simp] theorem planePhaseShift_zero (K φ : ℝ) : planePhaseShift K φ 0 = φ / K := by
  simp [planePhaseShift, EuclideanSpace.basisFun_apply]

theorem rotate_neg_first_coordinate (θ : ℝ) (x : ℝ^2) :
    rotate (-θ) x 0 = ⟪polarPoint 1 θ, x⟫_ℝ := by
  simp [rotate_apply_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, polarPoint]
  ring

theorem oriented_plane_phase {K : ℝ} (hK : K ≠ 0) (φ θ Ω t : ℝ) (x : ℝ^2) :
    K * (rotationIsometry (-θ) x + planePhaseShift K φ) 0 - Ω * t =
      φ + K * ⟪polarPoint 1 θ, x⟫_ℝ - Ω * t := by
  simp only [PiLp.add_apply, rotationIsometry_apply, rotate_neg_first_coordinate, planePhaseShift_zero]
  field_simp
  ring

/-! Displacements of the unit direction and of profiles with a bounded
angular derivative, measured using Euclidean distance. -/
theorem norm_direction_sub_le {r ρ : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) (θ α : ℝ) :
    ‖polarPoint 1 θ - polarPoint 1 α‖ ≤ 2 * ‖polarPoint r θ - polarPoint ρ α‖ / r := by
  have he := abs_norm_sub_norm_le (polarPoint r θ) (polarPoint ρ α)
  rw [norm_polarPoint, norm_polarPoint, abs_of_pos hr, abs_of_nonneg hρ, abs_sub_comm] at he
  rw [le_div_iff₀ hr, mul_comm, show r * ‖polarPoint 1 θ - polarPoint 1 α‖ =
      ‖r • (polarPoint 1 θ - polarPoint 1 α)‖ by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr],
    smul_sub, smul_polarPoint, smul_polarPoint, mul_one]
  have ha : ‖polarPoint ρ α - polarPoint r α‖ = |ρ - r| := by
    have hh : (ρ - r) • polarPoint 1 α = polarPoint ρ α - polarPoint r α := by
      rw [sub_smul, smul_polarPoint, smul_polarPoint, mul_one, mul_one]
    rw [← hh, norm_smul, norm_polarPoint, abs_one, mul_one, Real.norm_eq_abs]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (polarPoint ρ α) _).trans
    (by rw [ha, two_mul]; exact add_le_add le_rfl he)

theorem norm_rotate_sub_eq (θ α : ℝ) (x : ℝ^2) :
    ‖rotate θ x - rotate α x‖ = ‖polarPoint 1 θ - polarPoint 1 α‖ * ‖x‖ := by
  rw [← planeComplex.norm_map (rotate θ x - _), map_sub, planeComplex_rotate,
    planeComplex_rotate, ← sub_mul, norm_mul, planeComplex.norm_map,
    ← planeComplex.norm_map (polarPoint 1 θ - _), map_sub, planeComplex_polar, planeComplex_polar]
  simp

theorem norm_rotate_sub_self (b : ℝ) (x : ℝ^2) :
    ‖rotate b x - x‖ = ‖2 * Real.sin (b / 2)‖ * ‖x‖ := by
  rw [← planeComplex.norm_map (rotate b x - x), map_sub, planeComplex_rotate,
    ← sub_one_mul, norm_mul, planeComplex.norm_map, mul_comm (b : ℂ),
    Complex.norm_exp_I_mul_ofReal_sub_one]

theorem exists_rotation_of_unit {x y : ℝ^2} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ b : ℝ, rotate b x = y ∧ |b| ≤ Real.pi / 2 * ‖y - x‖ := by
  let b := Complex.arg (planeComplex y / planeComplex x)
  have he : rotate b x = y := by
    apply planeComplex.injective
    have hx₀ : planeComplex x ≠ 0 := norm_ne_zero_iff.mp (by rw [planeComplex.norm_map, hx]; norm_num)
    have hn : ‖planeComplex y / planeComplex x‖ = 1 := by
      rw [norm_div, planeComplex.norm_map, planeComplex.norm_map, hx, hy, div_one]
    have h := Complex.norm_mul_exp_arg_mul_I (planeComplex y / planeComplex x)
    rw [hn, Complex.ofReal_one, one_mul] at h
    unfold b
    rw [planeComplex_rotate, h, div_mul_cancel₀ _ hx₀]
  refine ⟨b, he, ?_⟩
  have hb : |b| ≤ Real.pi := Complex.abs_arg_le_pi _
  have hh := Real.mul_abs_le_abs_sin (x := b / 2)
    (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  rw [← he, norm_rotate_sub_self, hx, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  field_simp at hh
  linarith

/-- The angular distance between two rays is controlled by the chord at the first radius. -/
theorem exists_short_rotation {r ρ : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) (θ α : ℝ) :
    ∃ b : ℝ, rotate b (polarPoint 1 θ) = polarPoint 1 α ∧
      |b| ≤ Real.pi * ‖polarPoint r θ - polarPoint ρ α‖ / r := by
  obtain ⟨b, hb, hc⟩ := exists_rotation_of_unit
    (show ‖polarPoint 1 θ‖ = 1 by rw [norm_polarPoint, abs_one])
    (show ‖polarPoint 1 α‖ = 1 by rw [norm_polarPoint, abs_one])
  rw [norm_sub_rev] at hc
  exact ⟨b, hb, hc.trans ((mul_le_mul_of_nonneg_left (norm_direction_sub_le hr hρ θ α)
    (by positivity : 0 ≤ Real.pi / 2)).trans_eq (by ring))⟩

theorem norm_angular_displacement_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {U : ℝ^2 → H}
    (hU : Differentiable ℝ U) {A : ℝ} (hA : ∀ x, ‖aderiv U x‖ ≤ A)
    (r θ α : ℝ) :
    ‖U (polarPoint r θ) - U (polarPoint r α)‖ ≤
      A * (Real.pi / 2) * ‖polarPoint 1 θ - polarPoint 1 α‖ := by
  obtain ⟨b, hb, hc⟩ := exists_rotation_of_unit
    (show ‖polarPoint 1 α‖ = 1 by rw [norm_polarPoint, abs_one])
    (show ‖polarPoint 1 θ‖ = 1 by rw [norm_polarPoint, abs_one])
  have he : rotate b (polarPoint r α) = polarPoint r θ := by
    have := congrArg (r • ·) hb
    rwa [← map_smul, smul_polarPoint, smul_polarPoint, mul_one] at this
  have hh := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_comp_rotate hU t (polarPoint r α)).hasDerivWithinAt)
    (fun _ _ ↦ hA _) (mem_univ 0) (mem_univ b)
  rw [he, rotate_zero, sub_zero, Real.norm_eq_abs] at hh
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left hc ((norm_nonneg _).trans (hA 0)))

/-- Rotate the translation vector along a short arc. Its velocity is transverse
to the moving ray, so the angular derivative supplies a second inverse radius. -/
theorem radial_translation_displacement
    (hU : Differentiable ℝ U)
    (hA : ∀ x, ‖aderiv U x‖ ≤ A) (hG : ∀ x, ‖fderiv ℝ U x‖ ≤ G)
    {r ρ θ α S v : ℝ} (hS : 1 ≤ S) (hr : 0 < r) (hρ : 0 ≤ ρ)
    (hd : ‖polarPoint r θ - polarPoint ρ α‖ ≤ S) {w : ℝ^2} (hw : ‖w‖ + ‖v‖ ≤ S) :
    let p := polarPoint ρ α + w
    ‖U (p + v • polarPoint 1 α) - U (p + v • polarPoint 1 θ)‖ ≤
      Real.pi * (A + G * (2 + Real.pi)) * (‖v‖ * S ^ 2 / r ^ 2) := by
  obtain ⟨b, hb, hc⟩ := exists_short_rotation hr hρ θ α
  have hb' : |b| ≤ Real.pi * S / r := hc.trans (by gcongr)
  let a := polarPoint 1 θ
  let p := polarPoint ρ α + w
  let x (t : ℝ) := p + v • rotate t a
  let f (t : ℝ) := r • U (x t)
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hG₀ : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have hd' (t : ℝ) : HasDerivAt f (r • fderiv ℝ U (x t) (v • angularDirection (rotate t a))) t := by
    have hh := hasDerivAt_rotate t a
    rw [← angularDirection_apply] at hh
    exact ((hU _).hasFDerivAt.comp_hasDerivAt t ((hh.const_smul v).const_add p)).const_smul r
  have hdist (t : ℝ) (ht : |t| ≤ |b|) : ‖x t - r • rotate t a‖ ≤ (2 + Real.pi) * S := by
    have ht' : ‖rotate t a - a‖ ≤ |t| := by
      rw [norm_rotate_sub_self, norm_polarPoint, abs_one, mul_one, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hs : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
      linarith
    have he : x t - r • rotate t a = w + v • rotate t a -
        (polarPoint r θ - polarPoint ρ α) - r • (rotate t a - a) := by
      rw [smul_sub, show r • a = polarPoint r θ by unfold a; rw [smul_polarPoint, mul_one]]
      unfold x p
      abel
    rw [he]
    apply (norm_sub_le _ _).trans
    apply (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) hd)) le_rfl).trans
    rw [norm_smul, norm_rotate, norm_polarPoint, abs_one, mul_one, norm_smul, Real.norm_eq_abs r,
      abs_of_pos hr]
    linarith [(le_div_iff₀ hr).mp (ht'.trans (ht.trans hb'))]
  have hder (t : ℝ) (ht : t ∈ Icc (-|b|) |b|) :
      ‖deriv f t‖ ≤ ‖v‖ * ((A + G * (2 + Real.pi)) * S) := by
    let c := r • rotate t a
    have hv : r • (v • angularDirection (rotate t a)) = v • angularDirection c := by
      unfold c
      rw [map_smul, smul_comm]
    have hh := norm_scaled_transverse_derivative (z := x t - c) hv (hA _) (hG _)
    rw [add_sub_cancel, ← Real.norm_eq_abs] at hh
    rw [(hd' t).deriv]
    apply hh.trans
    rw [add_mul A, mul_assoc G]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right hA₀ hS)
      (mul_le_mul_of_nonneg_left (hdist t (abs_le.mpr ht)) hG₀)) (norm_nonneg _)
  have hm := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hd' t).differentiableAt) hder (abs_le.mp (by simp : |(0 : ℝ)| ≤ |b|))
    (abs_le.mp le_rfl)
  simp only [f, x, a, hb, rotate_zero, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, sub_zero] at hm
  apply le_of_mul_le_mul_left _ hr
  rw [Real.norm_eq_abs v]
  exact hm.trans ((mul_le_mul_of_nonneg_left hb' (by positivity)).trans_eq (by field_simp))

/-! Covariance of angular derivatives and differentiation of rotating fields. -/
theorem rotate_angularDirection (θ : ℝ) (x : ℝ^2) :
    rotate θ (angularDirection x) = angularDirection (rotate θ x) := by
  change rotate θ (rotate (Real.pi / 2) x) = rotate (Real.pi / 2) (rotate θ x)
  rw [← rotate_add, ← rotate_add, add_comm]

theorem aderiv_comp_rotate {u : ℝ^2 → E} (hu : Differentiable ℝ u) (θ : ℝ) (x : ℝ^2) :
    aderiv (fun y ↦ u (rotate θ y)) x = aderiv u (rotate θ x) := by
  let R := (rotationIsometry θ).toContinuousLinearEquiv.toContinuousLinearMap
  have hd := (hu (rotate θ x)).hasFDerivAt.comp x R.hasFDerivAt
  have he : fderiv ℝ (fun y ↦ u (rotate θ y)) x = (fderiv ℝ u (rotate θ x)).comp R := hd.fderiv
  simp only [aderiv_eq_angularDirection]
  rw [he, ContinuousLinearMap.comp_apply]
  change fderiv ℝ u (rotate θ x) (rotate θ (angularDirection x)) = _
  rw [rotate_angularDirection]

theorem hasDerivAt_rotating_field {u : ℝ → ℝ^2 → E} {ω₀ t : ℝ} {v : E} (x : ℝ^2)
    (hu : DifferentiableAt ℝ (fun p : ℝ × ℝ^2 ↦ u p.1 p.2) (t, rotate (ω₀ * t) x))
    (ht : HasDerivAt (fun s ↦ u s (rotate (ω₀ * t) x)) v t) :
    HasDerivAt (fun s ↦ u s (rotate (ω₀ * s) x))
      (v + ω₀ • aderiv (u t) (rotate (ω₀ * t) x)) t := by
  have hγ : HasDerivAt (fun s ↦ rotate (ω₀ * s) x)
      (ω₀ • angularDirection (rotate (ω₀ * t) x)) t := by
    simpa only [mul_one, angularDirection_apply] using!
      (hasDerivAt_rotate (ω₀ * t) x).scomp t ((hasDerivAt_id t).const_mul ω₀)
  simpa only [map_smul, aderiv_eq_angularDirection] using!
    hasDerivAt_moving_evaluation hu ht hγ
end

/-! Growth from a fundamental strip with a bounded increment per period. -/

section
variable {E : Type*} [NormedAddCommGroup E] {L R M : ℝ}

/-- After at most n steps toward the strip, the accumulated error is at most nδ.
The radius budget ensures all intermediate points remain in the observation ball. -/
theorem norm_le_of_bounded_increments {V : Type*} [NormedAddCommGroup V]
    {g : V → E} {π : V → ℝ} {e : V} {δ S : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ)
    (he : ∀ x, π (x + e) = π x + L)
    (hb : ∀ x, ‖x‖ ≤ S → |π x| ≤ L → ‖g x‖ ≤ M)
    (hd : ∀ x, ‖x‖ ≤ S → |π x| ≤ R → ‖g (x + e) - g x‖ ≤ δ)
    (n : ℕ) (x : V) (hr : |π x| ≤ R) (hx : ‖x‖ + n * ‖e‖ ≤ S)
    (hn : |π x| ≤ (n + 1) * L) : ‖g x‖ ≤ M + n * δ := by
  induction n generalizing x with
  | zero => simpa using hb x (by simpa using hx) (by simpa using hn)
  | succ n ih =>
    push_cast at hx hn ⊢
    have hs : ‖x‖ ≤ S := (le_add_of_nonneg_right (by positivity)).trans hx
    by_cases h : |π x| ≤ L
    · exact (hb x hs h).trans (le_add_of_nonneg_right (by positivity))
    have step (y : V) (hy : ‖y‖ ≤ ‖x‖ + ‖e‖) (hπ : |π y| = |π x| - L)
        (hg : ‖g x - g y‖ ≤ δ) : ‖g x‖ ≤ M + (n + 1) * δ := by
      have hh := ih y (by linarith) (by linarith) (by linarith)
      exact (norm_le_norm_sub_add _ _).trans ((add_le_add hg hh).trans_eq (by ring))
    rcases le_or_gt 0 (π x) with hp | hn
    · rw [abs_of_nonneg hp] at h
      have hy := he (x - e)
      rw [sub_add_cancel] at hy
      apply step _ (norm_sub_le x e)
      · rw [abs_of_nonneg hp, abs_of_nonneg (by linarith : 0 ≤ π (x - e))]
        linarith
      · simpa only [sub_add_cancel] using hd (x - e)
          (by linarith [norm_sub_le x e, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (norm_nonneg e)])
          (by rw [abs_le]; constructor <;> linarith [(abs_le.mp hr).2])
    · rw [abs_of_neg hn] at h
      apply step _ (norm_add_le x e)
      · rw [he, abs_of_neg hn, abs_of_neg (by linarith : π x + L < 0)]
        ring
      · rw [norm_sub_rev]
        exact hd x hs hr

theorem quadratic_growth_le_exp {r : ℝ} (hr : 0 ≤ r) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a + b * r + c * r ^ 2 ≤ Real.exp r * (a + b + 2 * c) := by
  have h1 := Real.add_one_le_exp r
  have h2 := Real.pow_div_factorial_le_exp r hr 2
  norm_num [Nat.factorial] at h2
  linarith [mul_le_mul_of_nonneg_left (show 1 ≤ Real.exp r by linarith) ha,
    mul_le_mul_of_nonneg_left (show r ≤ Real.exp r by linarith) hb,
    mul_le_mul_of_nonneg_left h2 hc]
end

/-! Local bounds and exponential control in the plane from data along one axis. -/

section
open Topology

variable {E : Type*} [NormedAddCommGroup E] {A G L B M : ℝ}

theorem planar_growth_of_axis_bounds {u : ℝ^2 → E} {g : ℝ → E} {R : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hA : 0 ≤ A) (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hbound : ∀ s, ‖g s‖ ≤ B * R)
    (hb : ∀ s, |s| ≤ L → ‖g s‖ ≤ M)
    (hd : ∀ s, |s| ≤ R → ‖g (s + L) - g s‖ ≤ M)
    (hv : ∀ x : ℝ^2, ‖u x - g (x 0)‖ ≤ ‖x‖ * (A + G * ‖x‖)) (x : ℝ^2) :
    ‖u x‖ ≤ Real.exp ‖x‖ * (M + (M / L + B + A) + 2 * G) := by
  have hx : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
  have hg : ‖g (x 0)‖ ≤ M + (M / L + B) * ‖x‖ := by
    rcases le_or_gt |x 0| R with h | h
    · let n := ⌊|x 0| / L⌋₊
      have hn := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one (|x 0| / L))
      apply (norm_le_of_bounded_increments (π := id) (e := L) hL hM (fun _ ↦ rfl)
        (fun s _ ↦ hb s) (fun s _ ↦ hd s) n _ h le_rfl hn.le).trans
      have he := Nat.floor_le (div_nonneg (abs_nonneg (x 0)) hL.le)
      refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right he hM).trans ?_)
      rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
      exact mul_le_mul (le_add_of_nonneg_right hB) hx (abs_nonneg _) (by positivity)
    · apply (hbound _).trans
      apply le_add_of_nonneg_of_le hM
      exact (mul_le_mul_of_nonneg_left (h.le.trans hx) hB).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _))
  apply (norm_le_norm_sub_add _ (g (x 0))).trans
  apply (add_le_add (hv x) hg).trans
  apply le_trans _ (quadratic_growth_le_exp (norm_nonneg x) hM (by positivity) (by positivity))
  exact le_of_eq (by ring)

variable [NormedSpace ℝ E] {ι : Type*} {l : Filter ι} {u : ι → BUC (ℝ^2) E} {g : ι → ℝ → E}
variable {R a : ι → ℝ}

theorem planar_bounds_of_axis_bounds (hL : 0 < L) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hR : Tendsto R l atTop) (ha : Tendsto a l (𝓝 0))
    (hbound : ∀ᶠ i in l, ∀ s, ‖g i s‖ ≤ B * R i)
    (hb : ∀ᶠ i in l, ∀ s, |s| ≤ L → ‖g i s‖ ≤ M)
    (hd : ∀ᶠ i in l, ∀ s, |s| ≤ R i → ‖g i (s + L) - g i s‖ ≤ M)
    (hv : ∀ᶠ i in l, ∀ x : ℝ^2, ‖u i x - g i (x 0)‖ ≤
      a i * (‖x‖ * (A + G * ‖x‖))) :
    BUC.HasExponentialBound l u ∧
    (∀ S : ℝ, ∀ᶠ i in l, ∀ x : ℝ^2, ‖x‖ ≤ S → |x 0| ≤ L → ‖u i x‖ ≤ M + 2) ∧
    BUC.LocallyBoundedBy l (fun i ↦ BUC.translate !₂[L, 0] (u i) - u i) (M + 2) := by
  have he (S : ℝ) : ∀ᶠ i in l, ∀ x : ℝ^2, ‖x‖ ≤ S → ‖u i x - g i (x 0)‖ ≤ 1 := by
    have ht := ha.mul_const (|S| * (A + G * |S|))
    rw [zero_mul] at ht
    filter_upwards [hv, ht.eventually (gt_mem_nhds zero_lt_one)] with i hi hi'
    intro x hx
    apply (hi x).trans
    rcases le_or_gt (a i) 0 with hn | hp
    · exact (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)).trans zero_le_one
    · have hxs := hx.trans (le_abs_self S)
      apply le_trans _ hi'.le
      gcongr
  refine ⟨?_, ?_, ?_⟩
  · apply BUC.hasExponentialBound_of_pointwise
      (show 0 ≤ M + (M / L + B + A) + 2 * G by positivity)
    filter_upwards [hbound, hb, hd, hv, ha.eventually (gt_mem_nhds zero_lt_one)] with i hi hi' hj hk ham
    exact planar_growth_of_axis_bounds hL hM hA hG hB hi hi' hj
      (fun x ↦ (hk x).trans (mul_le_of_le_one_left (by positivity) ham.le))
  · intro S
    filter_upwards [hb, he S] with i hi hj
    intro x hx hxl
    exact (norm_le_norm_sub_add _ (g i (x 0))).trans
      ((add_le_add (hj x hx) (hi _ hxl)).trans (by linarith))
  · intro S
    let e := !₂[L, (0 : ℝ)]
    filter_upwards [hd, he S, he (S + ‖e‖), hR.eventually (eventually_ge_atTop S)]
      with i hi hj hk hs
    intro x hx
    have h1 := hj x hx
    have h2 := hk (x + e) ((norm_add_le _ _).trans (add_le_add hx le_rfl))
    have h3 := hi (x 0) ((show |x 0| ≤ ‖x‖ from PiLp.norm_apply_le x 0).trans (hx.trans hs))
    rw [norm_sub_rev] at h1
    change ‖u i (x + e) - u i x‖ ≤ M + 2
    apply (norm_sub_le_norm_sub_add_norm_sub _ (g i (x 0 + L)) _).trans
    apply (add_le_add h2 ((norm_sub_le_norm_sub_add_norm_sub _ (g i (x 0)) _).trans
      (add_le_add h3 h1))).trans
    linarith
end

/-- The squared radial increment is the part of the displacement energy
left after subtracting twice the radius times the linearization error. -/
theorem norm_smul_unit_add_expansion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) (y : E) :
    |‖R • e + y‖ - R - ⟪e, y⟫_ℝ| ≤ ‖y‖ ^ 2 / (2 * R) := by
  have hRe : ‖R • e‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, he, mul_one]
  have hr : |‖R • e + y‖ - R| ≤ ‖y‖ := by
    simpa only [hRe, add_sub_cancel_left] using abs_norm_sub_norm_le (R • e + y) (R • e)
  have heq : (‖R • e + y‖ - R - ⟪e, y⟫_ℝ) * (2 * R) =
      ‖y‖ ^ 2 - (‖R • e + y‖ - R) ^ 2 := by
    have hs := norm_add_sq_real (R • e) y
    rw [hRe, real_inner_smul_left] at hs
    linear_combination hs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hsq
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : 0 < 2 * R), ← abs_mul, heq,
    abs_of_nonneg (sub_nonneg.mpr hsq)]
  exact sub_le_self _ (sq_nonneg _)

/-! Local comparison of a radial exponential weight with an inward displacement. -/

namespace BUC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At sufficiently large radius, a bounded displacement with inward component
at least d reduces the radius by at least d/2. -/
theorem exists_radialWeight_ballCutoff_inward_bound {d : ℝ} (hd : 0 < d) (S : ℝ) :
    ∃ R₀ > 0, ∀ R ≥ R₀, ∀ θ : ℝ, ∀ u : BUC (ℝ^2) E, ∀ {η : ℝ} (hη : 0 ≤ η),
      ∀ y : ℝ^2, ⟪polarPoint 1 θ, y⟫_ℝ ≤ -d →
        ‖radialWeight hη (0 : ℝ^2) (polarPoint R θ) •
          ballCutoff (polarPoint R θ) S u (y + polarPoint R θ)‖ ≤
            Real.exp (-(η * (d / 2))) * ‖scalarAction (radialWeight hη (0 : ℝ^2)) u‖ := by
  let R₀ := max 1 ((S + 1) ^ 2 / d)
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R₀, hR₀, fun R hR θ u η hη y hy ↦ ?_⟩
  let x := polarPoint R θ
  have hR0 := hR₀.trans_le hR
  have hx : ‖x‖ = R := (norm_polarPoint R θ).trans (abs_of_pos hR0)
  rcases le_total (S + 1) ‖y‖ with hyS | hyS
  · have hz : S + 1 ≤ dist (y + x) x := by rw [dist_eq_norm, add_sub_cancel_right]; exact hyS
    rw [ballCutoff_eq_zero x S u hz, smul_zero, norm_zero]
    positivity
  have hS := (le_max_right _ _).trans hR
  have he : ‖polarPoint 1 θ‖ = 1 := by rw [norm_polarPoint, abs_one]
  have hrad := (abs_le.mp (norm_smul_unit_add_expansion he hR0 y)).2
  rw [smul_polarPoint, mul_one, add_comm (polarPoint R θ)] at hrad
  have hsmall : ‖y‖ ^ 2 / (2 * R) ≤ d / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact (pow_le_pow_left₀ (norm_nonneg y) hyS 2).trans
      (((div_le_iff₀ hd).mp hS).trans_eq (by ring))
  have hdist : ‖y + x‖ - ‖x‖ ≤ -(d / 2) := by
    rw [hx]
    unfold x
    linarith
  apply (norm_radialWeight_ballCutoff_apply_le x S u hη (y + x)).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← mul_neg]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hη)
end BUC

/-! Uniform polar coordinates on bounded windows centered far from the origin. -/
theorem rotate_polarPoint (α r θ : ℝ) : rotate α (polarPoint r θ) = polarPoint r (θ + α) := by
  ext i
  fin_cases i <;> simp [polarPoint, Real.cos_add, Real.sin_add] <;> ring

/-! Relating coordinate second derivatives on a product plane to the Euclidean Laplacian. -/
def euclideanPlaneCoordinates : ℝ^2 →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

@[simp] theorem euclideanPlaneCoordinates_apply (x : ℝ^2) :
    euclideanPlaneCoordinates x = (x 0, x 1) := rfl

def euclideanPlaneEquiv : ℝ^2 ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv

@[simp] theorem euclideanPlaneCoordinates_basis_zero :
    euclideanPlaneCoordinates (EuclideanSpace.basisFun (Fin 2) ℝ 0) = (1, 0) := by
  simp [EuclideanSpace.basisFun_apply]

@[simp] theorem euclideanPlaneCoordinates_basis_one :
    euclideanPlaneCoordinates (EuclideanSpace.basisFun (Fin 2) ℝ 1) = (0, 1) := by
  simp [EuclideanSpace.basisFun_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second derivative along an affine line is the Hessian on its direction. -/
theorem iteratedDeriv_two_affine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : V → E} (hu : ContDiff ℝ 2 u) (L : ℝ →L[ℝ] V) (x : V) (t : ℝ) :
    iteratedDeriv 2 (fun a ↦ u (L a + x)) t =
      iteratedFDeriv ℝ 2 u (L t + x) (fun _ ↦ L 1) := by
  have ht : ContDiff ℝ 2 (fun z ↦ u (z + x)) := hu.comp (contDiff_id.add contDiff_const)
  have he := L.iteratedFDeriv_comp_right ht t (i := 2) (by rfl)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  exact (congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ) E ↦
    A (fun _ ↦ 1)) he).trans (by rw [iteratedFDeriv_comp_add_right]; rfl)

theorem laplacian_euclideanPlaneCoordinates {u : (ℝ × ℝ) → E} (hu : ContDiff ℝ 2 u) (x : ℝ^2) :
    Δ (fun y ↦ u (euclideanPlaneCoordinates y)) x =
      iteratedDeriv 2 (fun a ↦ u (a, x 1)) (x 0) +
        iteratedDeriv 2 (fun a ↦ u (x 0, a)) (x 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  change (∑ i : Fin 2, iteratedFDeriv ℝ 2 (u ∘ euclideanPlaneCoordinates) x
    ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i]) = _
  rw [euclideanPlaneCoordinates.iteratedFDeriv_comp_right hu x (by rfl)]
  have hx := iteratedDeriv_two_affine hu (ContinuousLinearMap.inl ℝ ℝ ℝ) (0, x 1) (x 0)
  have hy := iteratedDeriv_two_affine hu (ContinuousLinearMap.inr ℝ ℝ ℝ) (x 0, 0) (x 1)
  simp only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
    add_zero, zero_add] at hx hy
  rw [Fin.sum_univ_two, hx, hy]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> simp

/-! Time derivative and coordinate derivatives of a traveling profile. -/

def travelingProfile (v : ℝ → E) (K Ω β t : ℝ) (x : ℝ^2) : E := v (K * x 0 - Ω * t + β)

namespace travelingProfile
variable {v : ℝ → E} (hv : ContDiff ℝ ∞ v) (K Ω β t : ℝ) (x : ℝ^2)
include hv

theorem contDiff : ContDiff ℝ ∞ (fun z : ℝ × ℝ^2 ↦ travelingProfile v K Ω β z.1 z.2) := by
  apply hv.comp (f := fun z : ℝ × ℝ^2 ↦ K * z.2 0 - Ω * z.1 + β)
  fun_prop

theorem smooth : ContDiff ℝ 2 (travelingProfile v K Ω β t) :=
  ((contDiff hv K Ω β).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)

theorem time : HasDerivAt (fun s ↦ travelingProfile v K Ω β s x)
    (-Ω • deriv v (K * x 0 - Ω * t + β)) t := by
  have hd := (hv.differentiable (by simp) (K * x 0 - Ω * t + β)).hasDerivAt
  simpa only [travelingProfile, Function.comp_def, mul_one] using!
    hd.scomp t ((((hasDerivAt_id' t).const_mul Ω).const_sub (K * x 0)).add_const β)

theorem space (u : ℝ^2) :
    fderiv ℝ (travelingProfile v K Ω β t) x u = (K * u 0) • deriv v (K * x 0 - Ω * t + β) := by
  let L : ℝ^2 →L[ℝ] ℝ := K • EuclideanSpace.proj 0
  have he := (L.hasFDerivAt.sub_const (Ω * t) (x := x)).add_const β
  have hd := (hv.differentiable (by simp) (K * x 0 - Ω * t + β)).hasDerivAt.hasFDerivAt
  have h := hd.comp x he
  exact congrArg (fun A : ℝ^2 →L[ℝ] E ↦ A u) h.fderiv

theorem laplacian :
    Δ (travelingProfile v K Ω β t) x = K ^ 2 • deriv (deriv v) (K * x 0 - Ω * t + β) := by
  let u := fun y : ℝ × ℝ ↦ v (K * y.1 - Ω * t + β)
  have hu : ContDiff ℝ 2 u := (hv.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp
    (((contDiff_const.mul contDiff_fst).sub contDiff_const).add contDiff_const)
  change Δ (fun y ↦ u (euclideanPlaneCoordinates y)) x = _
  rw [laplacian_euclideanPlaneCoordinates hu]
  dsimp only [u]
  have hg : ContDiff ℝ 2 (fun z ↦ v (z - Ω * t + β)) :=
    (hv.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp
      ((contDiff_id.sub contDiff_const).add contDiff_const)
  rw [iteratedDeriv_comp_const_smul hg K, iteratedDeriv_comp_sub_const (f := fun z ↦ v (z + β)),
    iteratedDeriv_comp_add_const]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, deriv_const', add_zero]
end travelingProfile

/-! Local coordinates at two different polar centers. -/
structure PolarDisplacement (r θ ρ α : ℝ) (y : ℝ^2) : Prop where
  nonneg : 0 ≤ ρ
  point : rotate θ y + polarPoint r θ = polarPoint ρ α

theorem exists_polarDisplacement (r θ : ℝ) (y : ℝ^2) : ∃ ρ α, PolarDisplacement r θ ρ α y := by
  obtain ⟨ρ, hρ, α, he⟩ := exists_polarPoint (rotate θ y + polarPoint r θ)
  exact ⟨ρ, α, hρ, he⟩

theorem norm_plane_coordinates_le (x : ℝ^2) : ‖euclideanPlaneCoordinates x‖ ≤ ‖x‖ := by
  rw [Prod.norm_def]
  exact max_le (PiLp.norm_apply_le x 0) (PiLp.norm_apply_le x 1)

namespace PolarDisplacement
variable {r θ ρ α : ℝ} {y : ℝ^2} (h : PolarDisplacement r θ ρ α y)
include h

theorem norm_sub : ‖polarPoint r θ - polarPoint ρ α‖ = ‖y‖ := by
  rw [← h.point, norm_sub_rev, add_sub_cancel_right, norm_rotate]

theorem radius (hr : 0 ≤ r) : |r - ρ| ≤ ‖y‖ := by
  have hh := abs_norm_sub_norm_le (polarPoint r θ) (polarPoint ρ α)
  rwa [norm_polarPoint, norm_polarPoint, abs_of_nonneg hr, abs_of_nonneg h.nonneg, h.norm_sub] at hh

theorem radius_lower (hy : 2 * ‖y‖ ≤ r) : r / 2 ≤ ρ := by
  have hr : 0 ≤ r := by linarith [norm_nonneg y]
  linarith [(abs_le.mp (h.radius hr)).2]

theorem radius_expansion (hr : 0 < r) : |ρ - r - y 0| ≤ ‖y‖ ^ 2 / r := by
  have hh := norm_smul_unit_add_expansion
    (show ‖polarPoint 1 θ‖ = 1 by rw [norm_polarPoint, abs_one]) hr (rotate θ y)
  rw [smul_polarPoint, mul_one, add_comm, h.point, norm_polarPoint, abs_of_nonneg h.nonneg,
    ← rotate_neg_first_coordinate, rotate_neg_rotate, norm_rotate] at hh
  exact hh.trans (by gcongr; linarith)

theorem frame (x : ℝ^2) :
    rotate θ (y + rotate (-θ) (rotate α x)) + polarPoint r θ = rotate α x + polarPoint ρ α := by
  rw [map_add, rotate_rotate_neg, add_comm (rotate θ y), add_assoc, h.point]

theorem axis_difference (hr : 0 < r) (x : ℝ^2) :
    ‖rotate (-θ) (rotate α x) - x‖ ≤ 2 * ‖y‖ / r * ‖x‖ := by
  rw [← norm_rotate θ (_ - _), map_sub, rotate_rotate_neg, norm_sub_rev, norm_rotate_sub_eq]
  have hh := norm_direction_sub_le hr h.nonneg θ α
  rw [h.norm_sub] at hh
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

theorem local_difference (hr : 0 < r) (x : ℝ^2) :
    ‖euclideanPlaneCoordinates (y + rotate (-θ) (rotate α x)) -
      (euclideanPlaneCoordinates y + euclideanPlaneCoordinates x)‖ ≤ 2 * ‖y‖ / r * ‖x‖ := by
  rw [map_add, add_sub_add_left_eq_sub, ← map_sub]
  exact (norm_plane_coordinates_le _).trans (h.axis_difference hr x)
end PolarDisplacement

/-- Choose the representative of the new angle closest to the original ray. -/
theorem exists_short_polarDisplacement {R : ℝ} (hR : 0 < R) (θ : ℝ) (y : ℝ^2) :
    ∃ r α, PolarDisplacement R θ r (θ + α) y ∧ |α| ≤ Real.pi * ‖y‖ / R := by
  obtain ⟨r, φ, h⟩ := exists_polarDisplacement R θ y
  obtain ⟨α, ha, hα⟩ := exists_short_rotation hR h.nonneg θ φ
  rw [h.norm_sub] at hα
  refine ⟨r, α, ⟨h.nonneg, ?_⟩, hα⟩
  rw [rotate_polarPoint] at ha
  simpa only [smul_polarPoint, mul_one, h.point] using (congrArg (r • ·) ha).symm

/-! Uniform approximation of a polar far field by its planar profiles on fixed windows. -/
theorem polar_asymptotic_planar_approximation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℝ^2 → E} {w : ℝ → E} {Φ : ℝ → ℝ} {K m B : ℝ}
    (hΦ : Differentiable ℝ Φ) (hΦlim : Tendsto (deriv Φ) atTop (𝓝 K))
    (hU : TendstoUniformly (fun r θ ↦ U (polarPoint r θ) - w (Φ r + m * θ)) 0 atTop)
    (hB : 0 ≤ B) (hw : ∀ a b : ℝ, ‖w a - w b‖ ≤ B * |a - b|)
    {S ε : ℝ} (hS : 0 ≤ S) (hε : 0 < ε) :
    ∃ R₀ > 0, ∀ R ≥ R₀, ∀ θ β : ℝ, ∀ y : ℝ^2, ‖y‖ ≤ S →
      ‖U (rotate β (polarPoint R θ + y)) -
        w (Φ R + m * (θ + β) + K * ⟪polarPoint 1 θ, y⟫_ℝ)‖ < ε := by
  obtain ⟨η, hη, he⟩ := exists_pos_mul_lt (half_pos hε) (B * (S + |K| + |m|))
  obtain ⟨RΦ, hRΦ⟩ := affine_increment_bound_of_tendsto_deriv hΦ hΦlim hη
  obtain ⟨RU, hRU⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.mp hU (ε / 2) (half_pos hε))
  simp only [Pi.zero_apply, dist_zero_left] at hRU
  refine ⟨max 1 (max (RΦ + S) (max (RU + S) (max (S ^ 2 / η) (Real.pi * S / η)))),
    zero_lt_one.trans_le (le_max_left _ _), fun R hR θ β y hy ↦ ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨hR1, hRΦS, hRUS, hRη, hRα⟩ := hR
  have hR0 := zero_lt_one.trans_le hR1
  obtain ⟨r, α, hd, hα⟩ := exists_short_polarDisplacement hR0 θ (rotate (-θ) y)
  rw [norm_rotate] at hα
  have hr := hd.radius hR0.le
  rw [norm_rotate, abs_sub_comm] at hr
  have hrΦ : RΦ ≤ r := by linarith [(abs_le.mp hr).1]
  have hrU : RU ≤ r := by linarith [(abs_le.mp hr).1]
  have hrad : |Φ r - Φ R - K * (r - R)| ≤ η * S :=
    (hRΦ r hrΦ R (by linarith)).trans (mul_le_mul_of_nonneg_left (hr.trans hy) hη.le)
  have herr := hd.radius_expansion hR0
  rw [norm_rotate, rotate_neg_first_coordinate] at herr
  have hsmall : |α| ≤ η := hα.trans ((div_le_iff₀' hR0).mpr
    ((mul_le_mul_of_nonneg_left hy Real.pi_pos.le).trans ((div_le_iff₀ hη).mp hRα)))
  have hexp : |r - R - ⟪polarPoint 1 θ, y⟫_ℝ| ≤ η := herr.trans ((div_le_iff₀' hR0).mpr
    ((pow_le_pow_left₀ (norm_nonneg y) hy 2).trans ((div_le_iff₀ hη).mp hRη)))
  have hphase : |(Φ r + m * (θ + α + β)) -
      (Φ R + m * (θ + β) + K * ⟪polarPoint 1 θ, y⟫_ℝ)| ≤ (S + |K| + |m|) * η := by
    have he : (Φ r + m * (θ + α + β)) - (Φ R + m * (θ + β) + K * ⟪polarPoint 1 θ, y⟫_ℝ) =
        (Φ r - Φ R - K * (r - R)) + K * (r - R - ⟪polarPoint 1 θ, y⟫_ℝ) + m * α := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul, abs_mul]
    rw [add_mul, add_mul, mul_comm S]
    exact add_le_add (add_le_add hrad (mul_le_mul_of_nonneg_left hexp (abs_nonneg _)))
      (mul_le_mul_of_nonneg_left hsmall (abs_nonneg _))
  have hpoint := hd.point
  rw [rotate_rotate_neg, add_comm] at hpoint
  rw [hpoint, rotate_polarPoint]
  rw [mul_assoc] at he
  apply (norm_sub_le_norm_sub_add_norm_sub _ (w (Φ r + m * (θ + α + β))) _).trans_lt
  exact (add_lt_add (hRU r hrU _) ((hw _ _).trans_lt
    ((mul_le_mul_of_nonneg_left hphase hB).trans_lt he))).trans_eq (add_halves ε)

/-! Polar representatives of points on a translated Cartesian grid.
The origin retains its given angular representative. -/
def planeVector := euclideanPlaneEquiv.symm.toContinuousLinearMap

def planeFactor : ℝ := 1 + ‖planeVector‖

theorem planeFactor_ge : 1 ≤ planeFactor := le_add_of_nonneg_right (norm_nonneg _)

theorem planeFactor_pos : 0 < planeFactor := zero_lt_one.trans_le planeFactor_ge

theorem norm_planeVector_le (z : ℝ × ℝ) : ‖planeVector z‖ ≤ planeFactor * ‖z‖ :=
  (planeVector.le_opNorm z).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

theorem planeVector_coordinates (x : ℝ^2) : planeVector (euclideanPlaneCoordinates x) = x :=
  euclideanPlaneEquiv.symm_apply_apply _

theorem coordinates_planeVector (z : ℝ × ℝ) : euclideanPlaneCoordinates (planeVector z) = z :=
  euclideanPlaneEquiv.apply_symm_apply _

structure PolarGrid where
  r : ℝ
  θ : ℝ

namespace PolarGrid
variable (G : PolarGrid)

theorem exists_site (y : ℝ × ℝ) :
    ∃ p : ℝ × ℝ, PolarDisplacement G.r G.θ p.1 p.2 (planeVector y) ∧
      (0 ≤ G.r → y = 0 → p = (G.r, G.θ)) := by
  by_cases h : 0 ≤ G.r ∧ y = 0
  · exact ⟨(G.r, G.θ), ⟨h.1, by simp [h.2]⟩, fun _ _ ↦ rfl⟩
  obtain ⟨ρ, α, hd⟩ := exists_polarDisplacement G.r G.θ (planeVector y)
  exact ⟨(ρ, α), hd, fun hr hy ↦ (h ⟨hr, hy⟩).elim⟩

def radius (y : ℝ × ℝ) := (G.exists_site y).choose.1

def angle (y : ℝ × ℝ) := (G.exists_site y).choose.2

theorem site (y : ℝ × ℝ) : PolarDisplacement G.r G.θ (G.radius y) (G.angle y) (planeVector y) :=
  (G.exists_site y).choose_spec.1

theorem radius_zero (hr : 0 ≤ G.r) : G.radius 0 = G.r :=
  congrArg Prod.fst ((G.exists_site 0).choose_spec.2 hr rfl)

theorem angle_zero (hr : 0 ≤ G.r) : G.angle 0 = G.θ :=
  congrArg Prod.snd ((G.exists_site 0).choose_spec.2 hr rfl)

def offset (y w : ℝ × ℝ) := rotate (-G.angle y) (rotate G.θ (planeVector w))

theorem norm_offset (y w : ℝ × ℝ) : ‖G.offset y w‖ ≤ planeFactor * ‖w‖ := by
  rw [offset, norm_rotate, norm_rotate]
  exact norm_planeVector_le _

theorem step (y w : ℝ × ℝ) :
    PolarDisplacement (G.radius y) (G.angle y) (G.radius (y + w))
      (G.angle (y + w)) (G.offset y w) := by
  refine ⟨(G.site _).nonneg, ?_⟩
  rw [offset, rotate_rotate_neg, ← (G.site y).point, ← (G.site (y + w)).point, map_add, map_add]
  abel

def transition (y : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  euclideanPlaneCoordinates.toLinearMap.comp
    ((rotate (-G.angle y)).comp ((rotate G.θ).comp planeVector.toLinearMap))

theorem transition_apply (y w : ℝ × ℝ) :
    G.transition y w = euclideanPlaneCoordinates (G.offset y w) := rfl

theorem transition_zero (hr : 0 ≤ G.r) (w : ℝ × ℝ) : G.transition 0 w = w := by
  rw [transition_apply, offset, G.angle_zero hr, rotate_neg_rotate, coordinates_planeVector]

theorem transition_le (y w : ℝ × ℝ) : ‖G.transition y w‖ ≤ planeFactor * ‖w‖ :=
  (norm_plane_coordinates_le _).trans (G.norm_offset y w)

theorem transition_error (hr : 0 < G.r) (y w : ℝ × ℝ) :
    ‖G.transition y w - w‖ ≤ 2 * ‖planeVector y‖ / G.r * ‖planeVector w‖ := by
  rw [transition_apply, show euclideanPlaneCoordinates (G.offset y w) - w =
      euclideanPlaneCoordinates (G.offset y w - planeVector w) by rw [map_sub, coordinates_planeVector]]
  apply (norm_plane_coordinates_le _).trans
  rw [offset, ← norm_rotate (G.angle y) (_ - _), map_sub, rotate_rotate_neg, norm_rotate_sub_eq]
  have hh := norm_direction_sub_le hr (G.site y).nonneg G.θ (G.angle y)
  rw [(G.site y).norm_sub] at hh
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

def advance (b : ℝ) : PolarGrid := ⟨G.r + b, G.θ⟩

theorem advance_displacement {b : ℝ} (hb : 0 ≤ b) (hr : 0 < G.r) (y : ℝ × ℝ) :
    ∃ x : ℝ^2, PolarDisplacement (G.radius y + b) (G.angle y)
      ((G.advance b).radius y) ((G.advance b).angle y) x ∧
      ‖x‖ ≤ 2 * b ∧ ‖x‖ ≤ b * (2 * ‖planeVector y‖ / G.r) := by
  let d := polarPoint 1 G.θ - polarPoint 1 (G.angle y)
  refine ⟨rotate (-G.angle y) (b • d), ⟨((G.advance b).site y).nonneg, ?_⟩, ?_⟩
  · rw [rotate_rotate_neg, ← ((G.advance b).site y).point, polarPoint_add_radius,
      ← (G.site y).point]
    dsimp only [advance, d]
    rw [polarPoint_add_radius, smul_sub, smul_polarPoint, smul_polarPoint, mul_one]
    abel
  · rw [norm_rotate, norm_smul, Real.norm_of_nonneg hb]
    have hd : ‖d‖ ≤ 2 := (norm_sub_le _ _).trans (by norm_num [norm_polarPoint])
    have he := norm_direction_sub_le hr (G.site y).nonneg G.θ (G.angle y)
    rw [(G.site y).norm_sub] at he
    exact ⟨(mul_le_mul_of_nonneg_left hd hb).trans_eq (mul_comm _ _),
      mul_le_mul_of_nonneg_left he hb⟩
end PolarGrid
end SpiralWave
