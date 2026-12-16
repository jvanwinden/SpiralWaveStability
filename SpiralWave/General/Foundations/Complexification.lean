/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Foundations.Basic

@[expose] public noncomputable section

namespace SpiralWave
open Complex Filter Function Set TensorProduct
open scoped ComplexConjugate ContDiff RealInnerProductSpace TensorProduct Topology

section
scoped notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

/-- The complexified state space appearing in the spectral hypotheses. -/
abbrev ComplexState (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  ℂ ⊗[ℝ] H

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem inner_complex_smul (c : ℂ) (u v : ComplexState H) :
    ⟪c • u, c • v⟫ = ‖c‖ ^ 2 * ⟪u, v⟫ := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, inner_add_left, hx, hy, inner_add_left, mul_add]
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | add z w hz hw => rw [smul_add c z, inner_add_right, hz, hw, inner_add_right, mul_add]
    | tmul b y =>
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.inner_tmul,
        TensorProduct.inner_tmul, ← mul_assoc]
      congr 1
      simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
        ← smul_add, norm_smul]
      ring

instance complexStateNormedSpace : NormedSpace ℂ (ComplexState H) where
  norm_smul_le c u := by
    have hh := inner_complex_smul c u u
    rw [real_inner_self_eq_norm_sq (c • u), real_inner_self_eq_norm_sq u, ← mul_pow] at hh
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hh.le

end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

def realToComplex : H →L[ℝ] ComplexState H :=
  (TensorProduct.mk ℝ ℂ H 1).toContinuousLinearMap

def vectorRe : ComplexState H →L[ℝ] H :=
  ((TensorProduct.lid ℝ H).toLinearMap.comp
    (TensorProduct.map reCLM.toLinearMap LinearMap.id)).toContinuousLinearMap

def vectorIm : ComplexState H →L[ℝ] H :=
  ((TensorProduct.lid ℝ H).toLinearMap.comp
    (TensorProduct.map imCLM.toLinearMap LinearMap.id)).toContinuousLinearMap

def vectorConj : ComplexState H →L[ℝ] ComplexState H :=
  (TensorProduct.map conjCLE.toLinearEquiv.toLinearMap LinearMap.id).toContinuousLinearMap

theorem realToComplex_eq (x : H) : realToComplex x = 1 ⊗ₜ[ℝ] x := rfl

@[simp] theorem vectorRe_tmul (c : ℂ) (x : H) : vectorRe (c ⊗ₜ[ℝ] x) = c.re • x := rfl

@[simp] theorem vectorIm_tmul (c : ℂ) (x : H) : vectorIm (c ⊗ₜ[ℝ] x) = c.im • x := rfl

@[simp] theorem vectorConj_tmul (c : ℂ) (x : H) :
    vectorConj (c ⊗ₜ[ℝ] x) = conj c ⊗ₜ[ℝ] x := rfl

@[simp] theorem norm_realToComplex (x : H) : ‖realToComplex x‖ = ‖x‖ := by
  rw [realToComplex_eq, TensorProduct.norm_tmul, norm_one, one_mul]

@[simp] theorem vectorRe_realToComplex (x : H) : vectorRe (realToComplex x) = x := by
  simp [realToComplex_eq]

@[simp] theorem vectorIm_realToComplex (x : H) : vectorIm (realToComplex x) = 0 := by
  simp [realToComplex_eq]

theorem realToComplex_injective : Injective (realToComplex (H := H)) :=
  LeftInverse.injective vectorRe_realToComplex

theorem smul_realToComplex (a : ℂ) (x : H) : a • realToComplex x = a ⊗ₜ[ℝ] x := by
  rw [realToComplex_eq, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

@[simp] theorem vectorRe_smul_realToComplex (a : ℂ) (x : H) :
    vectorRe (a • realToComplex x) = a.re • x := by rw [smul_realToComplex, vectorRe_tmul]

@[simp] theorem vectorIm_smul_realToComplex (a : ℂ) (x : H) :
    vectorIm (a • realToComplex x) = a.im • x := by rw [smul_realToComplex, vectorIm_tmul]

theorem complex_vector_decompose (z : ComplexState H) :
    realToComplex (vectorRe z) + I • realToComplex (vectorIm z) = z := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
    rw [map_add, map_add, map_add, map_add, smul_add, add_add_add_comm, hz, hw]
  | tmul c x =>
    rw [vectorRe_tmul, vectorIm_tmul, smul_realToComplex, realToComplex_eq,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    simp [Complex.real_smul]

theorem complex_norm_sq_decompose (z : ComplexState H) :
    ‖z‖ ^ 2 = ‖vectorRe z‖ ^ 2 + ‖vectorIm z‖ ^ 2 := by
  conv_lhs => rw [← complex_vector_decompose z, smul_realToComplex, realToComplex_eq]
  rw [norm_add_sq_real, TensorProduct.inner_tmul, TensorProduct.norm_tmul,
    TensorProduct.norm_tmul, norm_one, norm_I]
  simp

theorem vectorConj_smul (c : ℂ) (z : ComplexState H) :
    vectorConj (c • z) = conj c • vectorConj z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul a x => simp [TensorProduct.smul_tmul']

@[simp] theorem vectorConj_realToComplex
    (x : H) : vectorConj (realToComplex x) = realToComplex x := by
  simp [realToComplex_eq]

theorem realToComplex_vectorRe_of_conjugate {v : ComplexState H} (hv : vectorConj v = v) :
    realToComplex (vectorRe v) = v := by
  have he := complex_vector_decompose v
  have hc := congrArg vectorConj he
  rw [map_add, vectorConj_smul, conj_I, neg_smul, vectorConj_realToComplex,
    vectorConj_realToComplex, hv] at hc
  have hh := he.trans hc.symm
  have hz : (2 : ℝ) • (I • realToComplex (vectorIm v)) = 0 := by
    rw [two_smul, ← sub_neg_eq_add, sub_eq_zero]
    exact add_left_cancel hh
  rw [(smul_eq_zero.mp hz).resolve_left (by norm_num), add_zero] at he
  exact he

theorem vectorRe_smul_of_conjugate {v : ComplexState H} (a : ℂ) (hv : vectorConj v = v) :
    vectorRe (a • v) = a.re • vectorRe v := by
  conv_lhs => rw [← realToComplex_vectorRe_of_conjugate hv]
  rw [vectorRe_smul_realToComplex]

theorem eq_zero_of_vector_parts_eq_zero {z : ComplexState H}
    (hre : vectorRe z = 0) (him : vectorIm z = 0) : z = 0 := by
  rw [← complex_vector_decompose z, hre, him, map_zero, smul_zero, add_zero]

theorem complex_clm_ext {A B : ComplexState H →L[ℂ] ComplexState H}
    (h : ∀ x : H, A (realToComplex x) = B (realToComplex x)) : A = B := by
  apply ContinuousLinearMap.ext
  intro z
  rw [← complex_vector_decompose z]
  simp only [map_add, map_smul, h]

/-- Scalar extension acts continuously on operators. -/
def complexify : (H →L[ℝ] H) →L[ℝ] (ComplexState H →L[ℂ] ComplexState H) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A ↦ (A.toLinearMap.baseChange ℂ).toContinuousLinearMap
    map_add' := fun A B ↦ by
      apply complex_clm_ext
      intro x
      exact realToComplex.map_add (A x) (B x)
    map_smul' := fun c A ↦ by
      apply complex_clm_ext
      intro x
      exact realToComplex.map_smul c (A x) }

@[simp] theorem complexify_realToComplex (A : H →L[ℝ] H) (x : H) :
    complexify A (realToComplex x) = realToComplex (A x) := rfl

theorem complexify_decompose (A : H →L[ℝ] H) (z : ComplexState H) :
    complexify A z = realToComplex (A (vectorRe z)) + I • realToComplex (A (vectorIm z)) := by
  conv_lhs => rw [← complex_vector_decompose z]
  rw [map_add, map_smul, complexify_realToComplex, complexify_realToComplex]

@[simp] theorem vectorRe_complexify (A : H →L[ℝ] H) (z : ComplexState H) :
    vectorRe (complexify A z) = A (vectorRe z) := by
  rw [complexify_decompose]
  simp

@[simp] theorem vectorIm_complexify (A : H →L[ℝ] H) (z : ComplexState H) :
    vectorIm (complexify A z) = A (vectorIm z) := by
  rw [complexify_decompose]
  simp

@[simp] theorem vectorConj_complexify (A : H →L[ℝ] H) (z : ComplexState H) :
    vectorConj (complexify A z) = complexify A (vectorConj z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a x =>
    rw [← smul_realToComplex]
    simp [vectorConj_smul]

omit [FiniteDimensional ℝ H] in
theorem IsSmoothParabolic.complex_diffusion_injective {f : H → H} {D : H →ₗ[ℝ] H}
    (h : IsSmoothParabolic f D) : Injective (D.baseChange ℂ) := by
  have hz : (0 : ℂ) ∉ spectrum ℂ (D.baseChange ℂ) :=
    fun hzero ↦ lt_irrefl _ (h.elliptic 0 hzero)
  exact ((Module.End.isUnit_iff _).mp ((spectrum.zero_notMem_iff ℂ).mp hz)).1

def IsSmoothParabolic.complexDiffusionEquiv {f : H → H} {D : H →ₗ[ℝ] H}
    (h : IsSmoothParabolic f D) : ComplexState H ≃L[ℂ] ComplexState H :=
  (LinearEquiv.ofInjectiveEndo (D.baseChange ℂ) h.complex_diffusion_injective).toContinuousLinearEquiv

@[simp] theorem IsSmoothParabolic.complexDiffusionEquiv_apply {f : H → H} {D : H →ₗ[ℝ] H}
    (h : IsSmoothParabolic f D) (z : ComplexState H) :
    h.complexDiffusionEquiv z = complexify D.toContinuousLinearMap z := rfl

theorem deriv_realToComplex {w : ℝ → H} {θ : ℝ} (hw : DifferentiableAt ℝ w θ) :
    deriv (fun s ↦ realToComplex (w s)) θ = realToComplex (deriv w θ) :=
  (realToComplex.hasFDerivAt.comp_hasDerivAt θ hw.hasDerivAt).deriv

theorem iteratedDeriv_realToComplex {w : ℝ → H} (hw : ContDiff ℝ ∞ w) (k : ℕ) (θ : ℝ) :
    iteratedDeriv k (fun s ↦ realToComplex (w s)) θ = realToComplex (iteratedDeriv k w θ) := by
  induction k generalizing θ with
  | zero => rfl
  | succ k ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
      exact deriv_realToComplex
        (hw.differentiable_iteratedDeriv k (by exact_mod_cast ENat.natCast_lt_top k) θ)

theorem deriv_vectorConj {v : ℝ → ComplexState H} {t : ℝ} (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ vectorConj (v s)) t = vectorConj (deriv v t) :=
  (vectorConj.hasFDerivAt.comp_hasDerivAt t hv.hasDerivAt).deriv

theorem iteratedDeriv_two_vectorConj {v : ℝ → ComplexState H} (hv : ContDiff ℝ 2 v) (t : ℝ) :
    iteratedDeriv 2 (fun s ↦ vectorConj (v s)) t = vectorConj (iteratedDeriv 2 v t) := by
  have he : deriv (fun s ↦ vectorConj (v s)) = fun s ↦ vectorConj (deriv v s) :=
    funext fun s ↦ deriv_vectorConj (hv.differentiable (by norm_num) s)
  rw [iteratedDeriv_succ, iteratedDeriv_one, he, deriv_vectorConj (hv.differentiable_deriv_two t),
    iteratedDeriv_succ, iteratedDeriv_one]

end SpiralWave
