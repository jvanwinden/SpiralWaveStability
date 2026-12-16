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
open Filter MeasureTheory Set
open scoped ContDiff Laplacian

/-! Real and imaginary parts extend bounded real BUC operators to complex-valued data. -/

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

def imaginaryToComplexCLM : H →L[ℝ] ComplexState H := Complex.I • realToComplex

@[simp] theorem imaginaryToComplexCLM_apply (v : H) :
    imaginaryToComplexCLM v = Complex.I • realToComplex v := rfl

theorem norm_vectorRe_le (z : ComplexState H) : ‖vectorRe z‖ ≤ ‖z‖ := by
  nlinarith [complex_norm_sq_decompose z, sq_nonneg ‖vectorIm z‖, norm_nonneg z,
    norm_nonneg (vectorRe z)]

theorem norm_vectorIm_le (z : ComplexState H) : ‖vectorIm z‖ ≤ ‖z‖ := by
  nlinarith [complex_norm_sq_decompose z, sq_nonneg ‖vectorRe z‖, norm_nonneg z,
    norm_nonneg (vectorIm z)]

namespace BUC
variable {X : Type*} [UniformSpace X]

def complexOfParts (u v : BUC X H) : BUC X (ComplexState H) :=
  postcomp realToComplex u + postcomp imaginaryToComplexCLM v

@[simp] theorem complexOfParts_apply (u v : BUC X H) (x : X) :
    complexOfParts u v x = realToComplex (u x) + Complex.I • realToComplex (v x) := rfl

theorem continuous_complexOfParts :
    Continuous (fun p : BUC X H × BUC X H ↦ complexOfParts p.1 p.2) :=
  ((postcomp realToComplex).continuous.comp continuous_fst).add
    ((postcomp imaginaryToComplexCLM).continuous.comp continuous_snd)

@[simp] theorem complexOfParts_parts (u : BUC X (ComplexState H)) :
    complexOfParts (postcomp vectorRe u) (postcomp vectorIm u) = u :=
  BUC.ext fun x ↦ complex_vector_decompose (u x)

@[simp] theorem vectorRe_complexOfParts (u v : BUC X H) :
    postcomp vectorRe (complexOfParts u v) = u := by
  apply BUC.ext
  intro x
  simp

@[simp] theorem vectorIm_complexOfParts (u v : BUC X H) :
    postcomp vectorIm (complexOfParts u v) = v := by
  apply BUC.ext
  intro x
  simp

theorem norm_complexOfParts_le (u v : BUC X H) : ‖complexOfParts u v‖ ≤ ‖u‖ + ‖v‖ := by
  apply (norm_le (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro x
  calc
    ‖complexOfParts u v x‖ ≤ ‖realToComplex (u x)‖ + ‖Complex.I • realToComplex (v x)‖ :=
      norm_add_le _ _
    _ = ‖u x‖ + ‖v x‖ := by simp only [norm_realToComplex, norm_smul, Complex.norm_I, one_mul]
    _ ≤ ‖u‖ + ‖v‖ := add_le_add (u.norm_apply_le x) (v.norm_apply_le x)

theorem norm_postcomp_vectorRe_le (u : BUC X (ComplexState H)) : ‖postcomp vectorRe u‖ ≤ ‖u‖ := by
  apply (norm_le (norm_nonneg _)).mpr
  intro x
  exact (norm_vectorRe_le (u x)).trans (u.norm_apply_le x)

theorem norm_postcomp_vectorIm_le (u : BUC X (ComplexState H)) : ‖postcomp vectorIm u‖ ≤ ‖u‖ := by
  apply (norm_le (norm_nonneg _)).mpr
  intro x
  exact (norm_vectorIm_le (u x)).trans (u.norm_apply_le x)

theorem contDiff_complexOfParts {u v : BUC (ℝ^2) H} {k : WithTop ℕ∞}
    (hu : ContDiff ℝ k u) (hv : ContDiff ℝ k v) : ContDiff ℝ k (complexOfParts u v) :=
  (realToComplex.contDiff.comp hu).add (imaginaryToComplexCLM.contDiff.comp hv)

theorem laplacian_complexOfParts {u v : BUC (ℝ^2) H}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : ℝ^2) :
    Δ (complexOfParts u v : ℝ^2 → ComplexState H) x =
      realToComplex (Δ (u : ℝ^2 → H) x) + Complex.I • realToComplex (Δ (v : ℝ^2 → H) x) := by
  exact ((realToComplex.contDiff.comp hu).contDiffAt.laplacian_add
    (imaginaryToComplexCLM.contDiff.comp hv).contDiffAt).trans
      (congrArg₂ (· + ·) (hu.contDiffAt.laplacian_CLM_comp_left (l := realToComplex) (x := x))
        (hv.contDiffAt.laplacian_CLM_comp_left (l := imaginaryToComplexCLM) (x := x)))

/-- The real and imaginary parts satisfy the same linear parabolic equation. -/
theorem hasDerivAt_complexOfParts {u v : ℝ → BUC (ℝ^2) H} {t : ℝ} {x : ℝ^2}
    (D A : H →L[ℝ] H) (hu : ContDiff ℝ 2 (u t)) (hv : ContDiff ℝ 2 (v t))
    (du : HasDerivAt (fun s ↦ u s x) (D (Δ (u t : ℝ^2 → H) x) + A (u t x)) t)
    (dv : HasDerivAt (fun s ↦ v s x) (D (Δ (v t : ℝ^2 → H) x) + A (v t x)) t) :
    HasDerivAt (fun s ↦ complexOfParts (u s) (v s) x)
      (complexify D (Δ (complexOfParts (u t) (v t) : ℝ^2 → ComplexState H) x) +
        complexify A (complexOfParts (u t) (v t) x)) t := by
  convert! (realToComplex.hasFDerivAt.comp_hasDerivAt t du).add
    (imaginaryToComplexCLM.hasFDerivAt.comp_hasDerivAt t dv) using 1
  rw [laplacian_complexOfParts hu hv, complexOfParts_apply]
  simp only [map_add, map_smul, complexify_realToComplex, imaginaryToComplexCLM_apply]
  rw [add_add_add_comm]
end BUC
end

namespace BUC
/-! Complexification preserves the norm and action on real BUC data. -/

variable {X : Type*} [UniformSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

@[simp] theorem complexOfParts_zero (u : BUC X H) :
    complexOfParts u 0 = postcomp realToComplex u := by
  simp only [complexOfParts, map_zero, add_zero]

@[simp] theorem norm_complexOfParts_zero (u : BUC X H) : ‖complexOfParts u 0‖ = ‖u‖ := by
  apply le_antisymm
  · simpa only [norm_zero, add_zero] using norm_complexOfParts_le u 0
  · simpa only [vectorRe_complexOfParts] using norm_postcomp_vectorRe_le (complexOfParts u 0)

/-! The complex Banach-space structure on complex-valued BUC fields. -/

section
variable {X E : Type*} [UniformSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

instance instComplexSMul : SMul ℂ (BUC X E) :=
  ⟨fun c u ↦ ⟨c • u.val, u.uniformContinuous.const_smul c⟩⟩

@[simp] theorem complex_smul_apply (c : ℂ) (u : BUC X E) (x : X) : (c • u) x = c • u x := rfl

instance instComplexModule : Module ℂ (BUC X E) where
  one_smul u := by ext x; exact one_smul ℂ (u x)
  mul_smul a b u := by ext x; exact mul_smul a b (u x)
  smul_zero a := by ext x; exact smul_zero a
  smul_add a u v := by ext x; exact smul_add a (u x) (v x)
  add_smul a b u := by ext x; exact add_smul a b (u x)
  zero_smul u := by ext x; exact zero_smul ℂ (u x)

instance instComplexNormedSpace : NormedSpace ℂ (BUC X E) where
  norm_smul_le c u := by
    apply (norm_le (mul_nonneg (norm_nonneg c) (norm_nonneg u))).mpr
    intro x
    change ‖c • u x‖ ≤ ‖c‖ * ‖u‖
    exact (norm_smul_le c (u x)).trans (mul_le_mul_of_nonneg_left (u.norm_apply_le x) (norm_nonneg c))

instance instComplexScalarTower [IsScalarTower ℝ ℂ E] : IsScalarTower ℝ ℂ (BUC X E) where
  smul_assoc a b u := by ext x; exact smul_assoc a b (u x)
end

/-! Complex-linear extension of real BUC operators, including preservation of compactness. -/
theorem I_smul_complexOfParts (u v : BUC X H) :
    Complex.I • complexOfParts u v = complexOfParts (-v) u := by
  apply BUC.ext
  intro x
  change Complex.I • (realToComplex (u x) + Complex.I • realToComplex (v x)) =
    realToComplex (-v x) + Complex.I • realToComplex (u x)
  rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, add_comm]

/-- Extend a real operator by acting separately on the two components. -/
def complexifyOperatorC (A : BUC X H →L[ℝ] BUC X H) :
    BUC X (ComplexState H) →L[ℂ] BUC X (ComplexState H) :=
  let T := (postcomp realToComplex).comp (A.comp (postcomp vectorRe)) +
    (postcomp imaginaryToComplexCLM).comp (A.comp (postcomp vectorIm))
  { toFun := T
    map_add' := T.map_add
    map_smul' := by
      intro c u
      have hI : T (Complex.I • u) = Complex.I • T u := by
        conv_lhs => rw [← complexOfParts_parts u, I_smul_complexOfParts]
        have he (v : BUC X (ComplexState H)) :
            T v = complexOfParts (A (postcomp vectorRe v)) (A (postcomp vectorIm v)) := rfl
        rw [he, he, vectorRe_complexOfParts, vectorIm_complexOfParts, map_neg, I_smul_complexOfParts]
      change T (c • u) = c • T u
      rw [← Complex.re_add_im c]
      simp only [add_smul, mul_smul, Complex.coe_smul, map_add]
      rw [map_smul, map_smul, hI]
      rfl
    cont := T.continuous }

theorem complexifyOperatorC_apply (A : BUC X H →L[ℝ] BUC X H) (u : BUC X (ComplexState H)) :
    complexifyOperatorC A u = complexOfParts (A (postcomp vectorRe u))
      (A (postcomp vectorIm u)) := rfl

theorem complexifyOperator_real_data (A : BUC X H →L[ℝ] BUC X H) (u : BUC X H) :
    complexifyOperatorC A (complexOfParts u 0) = complexOfParts (A u) 0 := by
  rw [complexifyOperatorC_apply, vectorRe_complexOfParts, vectorIm_complexOfParts, map_zero]

theorem complexifyOperatorC_comp (A B : BUC X H →L[ℝ] BUC X H) :
    complexifyOperatorC (A.comp B) = (complexifyOperatorC A).comp (complexifyOperatorC B) := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [ContinuousLinearMap.comp_apply, complexifyOperatorC_apply,
    vectorRe_complexOfParts, vectorIm_complexOfParts]

theorem complexifyOperatorC_pow (A : BUC X H →L[ℝ] BUC X H) (j : ℕ) :
    complexifyOperatorC (A ^ j) = complexifyOperatorC A ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.ext complexOfParts_parts
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact (complexifyOperatorC_comp (A ^ j) A).trans (by rw [ih]; rfl)

theorem complexifyOperatorC_sub (A B : BUC X H →L[ℝ] BUC X H) :
    complexifyOperatorC (A - B) = complexifyOperatorC A - complexifyOperatorC B := by
  ext u x
  simp only [complexifyOperatorC_apply, complexOfParts_apply,
    _root_.sub_apply, sub_apply, map_sub, smul_sub]
  abel_nf

theorem isCompactOperator_complexifyOperatorC
    {A : BUC X H →L[ℝ] BUC X H} (hA : IsCompactOperator A) :
    IsCompactOperator (complexifyOperatorC A) := by
  have hr := (hA.comp_clm (postcomp vectorRe)).clm_comp (postcomp realToComplex)
  have hi := (hA.comp_clm (postcomp vectorIm)).clm_comp (postcomp imaginaryToComplexCLM)
  exact hr.add hi

/-! Passing a complex neutral projection and its decay estimate to real BUC fields. -/
def realPartOperator
    (P : BUC X (ComplexState H) →L[ℂ] BUC X (ComplexState H)) : BUC X H →L[ℝ] BUC X H :=
  (postcomp vectorRe).comp ((P.restrictScalars ℝ).comp (postcomp realToComplex))

@[simp] theorem realPartOperator_apply
    (P : BUC X (ComplexState H) →L[ℂ] BUC X (ComplexState H)) (u : BUC X H) :
    realPartOperator P u = postcomp vectorRe (P (complexOfParts u 0)) := by
  rw [complexOfParts_zero]
  rfl

theorem realPart_complexifyOperatorC (A : BUC X H →L[ℝ] BUC X H) (u : BUC X (ComplexState H)) :
    postcomp vectorRe (complexifyOperatorC A u) = A (postcomp vectorRe u) := by
  rw [complexifyOperatorC_apply, vectorRe_complexOfParts]

theorem realPartOperator_neutral (A : BUC X H →L[ℝ] BUC X H)
    (P : BUC X (ComplexState H) →L[ℂ] BUC X (ComplexState H))
    (hAP : complexifyOperatorC A * P = P) (hPA : P * complexifyOperatorC A = P)
    (hfix : ∀ u, complexifyOperatorC A u = u → P u = u) :
    realPartOperator P * realPartOperator P = realPartOperator P ∧
      realPartOperator P * A = realPartOperator P ∧ ∀ u, realPartOperator P u = u → A u = u := by
  let R := realPartOperator P
  have hAR (u : BUC X H) : A (R u) = R u := by
    unfold R
    rw [realPartOperator_apply, ← realPart_complexifyOperatorC]
    exact congrArg (postcomp vectorRe) (DFunLike.congr_fun hAP (complexOfParts u 0))
  refine ⟨ContinuousLinearMap.ext fun u ↦ ?_, ContinuousLinearMap.ext fun u ↦ ?_, fun u hu ↦ ?_⟩
  · have he : complexifyOperatorC A (complexOfParts (R u) 0) = complexOfParts (R u) 0 := by
      rw [complexifyOperator_real_data, hAR]
    change realPartOperator P (R u) = R u
    rw [realPartOperator_apply, hfix _ he, vectorRe_complexOfParts]
  · change realPartOperator P (A u) = realPartOperator P u
    rw [realPartOperator_apply, realPartOperator_apply, ← complexifyOperator_real_data]
    exact congrArg (postcomp vectorRe) (DFunLike.congr_fun hPA (complexOfParts u 0))
  · exact (congrArg A hu.symm).trans ((hAR u).trans hu)

theorem realPartOperator_complement_pow (A : BUC X H →L[ℝ] BUC X H)
    (P : BUC X (ComplexState H) →L[ℂ] BUC X (ComplexState H)) (j : ℕ) (u : BUC X H) :
    (A ^ j * (1 - realPartOperator P)) u =
      postcomp vectorRe ((complexifyOperatorC A ^ j * (1 - P)) (complexOfParts u 0)) := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← complexifyOperatorC_pow,
    realPart_complexifyOperatorC]
  congr 1
  change u - realPartOperator P u = postcomp vectorRe
    (complexOfParts u 0 - P (complexOfParts u 0))
  rw [map_sub, vectorRe_complexOfParts, realPartOperator_apply]
end BUC

/-! Extending an operator to the completion in the norm induced by a linear map. -/

section
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable (W : E →L[𝕜] E)

abbrev operatorRangeClosure : Submodule 𝕜 E := (LinearMap.range W.toLinearMap).topologicalClosure

def mapToRangeClosure : E →L[𝕜] operatorRangeClosure W :=
  W.codRestrict _ (fun x ↦ (LinearMap.range W.toLinearMap).le_topologicalClosure
    (LinearMap.mem_range_self W.toLinearMap x))

@[simp] theorem mapToRangeClosure_val (x : E) : (mapToRangeClosure W x).val = W x := rfl

theorem denseRange_mapToRangeClosure : DenseRange (mapToRangeClosure W) := by
  change DenseRange (inclusion (subset_closure (s := range W)) ∘ rangeFactorization W)
  exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
    rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

variable [CompleteSpace E] (A : E →L[𝕜] E)

/-- On the dense range this operator sends W x to W (A x), provided A
satisfies a bound for the seminorm induced by W. -/
def operatorOnRangeClosure : operatorRangeClosure W →L[𝕜] operatorRangeClosure W :=
  ((mapToRangeClosure W).comp A).toLinearMap.extendOfNorm (mapToRangeClosure W).toLinearMap

theorem operatorOnRangeClosure_apply (hA : ∃ C : ℝ, ∀ x, ‖W (A x)‖ ≤ C * ‖W x‖) (x : E) :
    operatorOnRangeClosure W A (mapToRangeClosure W x) = mapToRangeClosure W (A x) :=
  LinearMap.extendOfNorm_eq (e := (mapToRangeClosure W).toLinearMap)
    (f := ((mapToRangeClosure W).comp A).toLinearMap) (denseRange_mapToRangeClosure W) hA x

theorem operatorOnRangeClosure_pow_apply (hA : ∃ C : ℝ, ∀ x, ‖W (A x)‖ ≤ C * ‖W x‖)
    (j : ℕ) (x : E) :
    (operatorOnRangeClosure W A ^ j) (mapToRangeClosure W x) = mapToRangeClosure W ((A ^ j) x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_succ' A, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      operatorOnRangeClosure_apply W A hA]

theorem norm_operatorOnRangeClosure_le {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ x, ‖W (A x)‖ ≤ C * ‖W x‖) : ‖operatorOnRangeClosure W A‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le (e := (mapToRangeClosure W).toLinearMap)
    (f := ((mapToRangeClosure W).comp A).toLinearMap) (denseRange_mapToRangeClosure W) hC hA

theorem exists_operatorOnRangeClosure_compact_approximation
    (hA : ∃ C : ℝ, ∀ x, ‖W (A x)‖ ≤ C * ‖W x‖)
    {j : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {Q : E →L[𝕜] E} (hc : IsCompactOperator Q)
    (hb : ∀ x, ‖W ((A ^ j) x) - W (Q (W x))‖ ≤ ε * ‖W x‖) :
    ∃ K : operatorRangeClosure W →L[𝕜] operatorRangeClosure W, IsCompactOperator K ∧
      ‖operatorOnRangeClosure W A ^ j - K‖ ≤ ε := by
  let K := (mapToRangeClosure W).comp (Q.comp (operatorRangeClosure W).subtypeL)
  refine ⟨K, (hc.comp_clm (operatorRangeClosure W).subtypeL).clm_comp (mapToRangeClosure W), ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro u
  refine (denseRange_mapToRangeClosure W).induction ?_ (isClosed_le (by fun_prop) (by fun_prop)) u
  rintro _ ⟨x, rfl⟩
  rw [_root_.sub_apply, operatorOnRangeClosure_pow_apply W A hA]
  exact hb x
end

/-! Complexification of estimates measured by a real scalar weight. -/

namespace BUC
variable {X : Type*} [UniformSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

def complexScalarAction (a : BUC X ℝ) : BUC X (ComplexState H) →L[ℂ] BUC X (ComplexState H) :=
  complexifyOperatorC (scalarAction a)

theorem complexScalarAction_eq (a : BUC X ℝ) (u : BUC X (ComplexState H)) :
    complexScalarAction a u = scalarAction a u := by
  rw [complexScalarAction, complexifyOperatorC_apply,
    scalarAction_postcomp, scalarAction_postcomp, complexOfParts_parts]

@[simp] theorem complexScalarAction_apply (a : BUC X ℝ) (u : BUC X (ComplexState H)) (x : X) :
    complexScalarAction a u x = a x • u x := by rw [complexScalarAction_eq, scalarAction_apply]

theorem norm_complexifyOperatorC_le_of_comparison
    (A B : BUC X H →L[ℝ] BUC X H) {C : ℝ} (hC : 0 ≤ C)
    (hAB : ∀ u, ‖A u‖ ≤ C * ‖B u‖) (u : BUC X (ComplexState H)) :
    ‖complexifyOperatorC A u‖ ≤ 2 * C * ‖complexifyOperatorC B u‖ := by
  have hre : ‖B (postcomp vectorRe u)‖ ≤ ‖complexifyOperatorC B u‖ := by
    simpa only [complexifyOperatorC_apply, vectorRe_complexOfParts] using
      norm_postcomp_vectorRe_le (complexifyOperatorC B u)
  have him : ‖B (postcomp vectorIm u)‖ ≤ ‖complexifyOperatorC B u‖ := by
    simpa only [complexifyOperatorC_apply, vectorIm_complexOfParts] using
      norm_postcomp_vectorIm_le (complexifyOperatorC B u)
  rw [complexifyOperatorC_apply]
  apply (norm_complexOfParts_le _ _).trans
  apply (add_le_add ((hAB _).trans (mul_le_mul_of_nonneg_left hre hC))
    ((hAB _).trans (mul_le_mul_of_nonneg_left him hC))).trans_eq
  rw [two_mul, add_mul]

theorem norm_weighted_complexifyOperatorC_le
    (a : BUC X ℝ) (A : BUC X H →L[ℝ] BUC X H) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u, ‖scalarAction a (A u)‖ ≤ C * ‖scalarAction a u‖) (u : BUC X (ComplexState H)) :
    ‖complexScalarAction a (complexifyOperatorC A u)‖ ≤ 2 * C * ‖complexScalarAction a u‖ := by
  have hh := norm_complexifyOperatorC_le_of_comparison ((scalarAction a).comp A)
    (scalarAction a) hC hb u
  rw [complexifyOperatorC_comp] at hh
  exact hh

theorem norm_weighted_complexifyOperatorC_error_le
    (a : BUC X ℝ) (A Q : BUC X H →L[ℝ] BUC X H) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u, ‖scalarAction a (A u) - scalarAction a (Q (scalarAction a u))‖ ≤
      C * ‖scalarAction a u‖) (u : BUC X (ComplexState H)) :
    ‖complexScalarAction a (complexifyOperatorC A u) -
      complexScalarAction a (complexifyOperatorC Q (complexScalarAction a u))‖ ≤
        2 * C * ‖complexScalarAction a u‖ := by
  let W : BUC X H →L[ℝ] BUC X H := scalarAction a
  have hh := norm_complexifyOperatorC_le_of_comparison (W.comp A - W.comp (Q.comp W)) W hC hb u
  simp only [complexifyOperatorC_sub, complexifyOperatorC_comp, _root_.sub_apply,
    ContinuousLinearMap.comp_apply] at hh
  exact hh
end BUC

/-! The complex Banach space obtained by completing BUC in the radial exponential weight. -/
variable {V : Type*} [NormedAddCommGroup V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {η : ℝ}
variable (hη : 0 ≤ η)

abbrev BUC.complexWeight
    (V : Type*) [NormedAddCommGroup V] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (hη : 0 ≤ η) :
    BUC V (ComplexState H) →L[ℂ] BUC V (ComplexState H) := BUC.complexScalarAction (BUC.radialWeight hη 0)

abbrev WeightedSpace
    (V : Type*) [NormedAddCommGroup V] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (hη : 0 ≤ η) :=
  ↥(operatorRangeClosure (BUC.complexWeight V H hη))

namespace WeightedSpace
def inclusion
    : BUC V (ComplexState H) →L[ℂ] WeightedSpace V H hη := mapToRangeClosure (BUC.complexWeight V H hη)

theorem denseRange_inclusion : DenseRange (inclusion (V := V) (H := H) hη) :=
  denseRange_mapToRangeClosure _

/-- Recover the unweighted value at a point. -/
def evaluation (x : V) : WeightedSpace V H hη →L[ℂ] ComplexState H :=
  ({ toFun := fun u ↦ Real.exp (η * ‖x‖) • u.val x
     map_add' := fun u v ↦ smul_add _ (u.val x) (v.val x)
     map_smul' := fun c u ↦ smul_comm _ c (u.val x) } :
    WeightedSpace V H hη →ₗ[ℂ] ComplexState H).mkContinuous (Real.exp (η * ‖x‖)) fun u ↦ by
      change ‖Real.exp (η * ‖x‖) • u.val x‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (u.val.norm_apply_le x) (Real.exp_pos _).le

theorem evaluation_apply (x : V) (u : WeightedSpace V H hη) :
    evaluation hη x u = Real.exp (η * ‖x‖) • u.val x := rfl

@[simp] theorem evaluation_inclusion (x : V) (u : BUC V (ComplexState H)) :
    evaluation hη x (inclusion hη u) = u x := by
  rw [evaluation_apply, inclusion, mapToRangeClosure_val, BUC.complexWeight,
    BUC.complexScalarAction_apply, BUC.radialWeight_apply, dist_zero_right, smul_smul,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem norm_evaluation_le (x : V) (u : WeightedSpace V H hη) :
    ‖evaluation hη x u‖ ≤ ‖u‖ * Real.exp (η * ‖x‖) := by
  rw [evaluation_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm ‖u‖]
  exact mul_le_mul_of_nonneg_left (u.val.norm_apply_le x) (Real.exp_pos _).le

theorem inclusion_injective : Function.Injective (inclusion (V := V) (H := H) hη) := by
  intro u v he
  apply BUC.ext
  intro x
  simpa only [evaluation_inclusion] using congrArg (evaluation hη x) he

theorem ext {u v : WeightedSpace V H hη} (he : ∀ x : V, evaluation hη x u = evaluation hη x v) :
    u = v := by
  apply Subtype.ext
  apply BUC.ext
  intro x
  exact smul_right_injective _ (Real.exp_pos (η * ‖x‖)).ne' (he x)
end WeightedSpace

namespace BUC
open Topology

/-- Exponential decay on data vanishing on a ball gives a weighted bound.
The contributions of consecutive unit shells form a geometric series. -/
theorem weighted_bound_of_vanish {X E F : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {η C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C) (T : BUC X E →L[ℝ] F)
    (hT : ∀ n : ℕ, ∀ v, (∀ x, dist x 0 < (n : ℝ) → v x = 0) →
      ‖T v‖ ≤ C * Real.exp (-((η + 1) * n)) * ‖v‖) (u : BUC X E) :
    ‖T u‖ ≤ (C * Real.exp η + 2 * C * Real.exp (2 * η) / (1 - Real.exp (-1))) *
      ‖scalarAction (radialWeight hη 0) u‖ := by
  let v (n : ℕ) := ballCutoff 0 n u
  let M := ‖scalarAction (radialWeight hη 0) u‖
  have hm : 0 ≤ M := norm_nonneg _
  have hv (n : ℕ) : ‖v n‖ ≤ Real.exp (η * (n + 1)) * M := by
    simpa only [radialWeight_apply, dist_self, mul_zero, neg_zero, Real.exp_zero, one_smul]
      using norm_radialWeight_ballCutoff_le 0 n u hη
  have ht : Tendsto (fun n ↦ T (v n)) atTop (𝓝 (T u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.exp_pos (-(η + 1))).le (Real.exp_lt_one_iff.mpr (by linarith))).const_mul C
    apply squeeze_zero (fun _ ↦ norm_nonneg _) _ (show Tendsto
      (fun n : ℕ ↦ C * Real.exp (-(η + 1)) ^ n * (‖u‖ + ‖u‖)) atTop (𝓝 0) by
        simpa using hl.mul_const (‖u‖ + ‖u‖))
    intro n
    rw [← map_sub, ← Real.exp_natCast_mul, mul_neg, mul_comm (n : ℝ)]
    apply (hT n _ (fun x hx ↦ sub_eq_zero.mpr (ballCutoff_eq_self 0 n u hx.le))).trans
    apply mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add _ le_rfl)) (by positivity)
    exact (norm_le (norm_nonneg _)).mpr fun x ↦ (norm_ballCutoff_apply_le 0 n u x).trans (u.norm_apply_le x)
  have hs (n : ℕ) : dist (T (v n)) (T (v (n + 1))) ≤
      2 * C * Real.exp (2 * η) * M * Real.exp (-1) ^ n := by
    rw [dist_eq_norm, ← map_sub]
    apply (hT n _ (fun x hx ↦ ?_)).trans
    · have hle : ‖v n‖ ≤ Real.exp (η * (↑(n + 1) + 1)) * M := (hv n).trans (by gcongr; omega)
      apply (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hle (hv (n + 1))))
        (by positivity : 0 ≤ C * Real.exp (-((η + 1) * n)))).trans_eq
      rw [← Real.exp_natCast_mul, Nat.cast_succ, ← two_mul]
      simp only [← mul_assoc, mul_right_comm _ (Real.exp _) (2 : ℝ)]
      rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, mul_right_comm _ M,
        mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
      ring_nf
    · rw [sub_apply, show v n x = u x from ballCutoff_eq_self _ _ _ hx.le,
        show v (n + 1) x = u x from ballCutoff_eq_self _ _ _ (by push_cast; linarith), sub_self]
  have hb := dist_le_of_le_geometric_of_tendsto₀ _ _ (Real.exp_lt_one_iff.mpr (by norm_num)) hs ht
  have h0 := hT 0 (v 0) (fun x hx ↦ (not_lt_of_ge (norm_nonneg x) (by simpa using hx)).elim)
  simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h0
  have hstart := h0.trans (mul_le_mul_of_nonneg_left (hv 0) hC)
  rw [dist_eq_norm, norm_sub_rev] at hb
  apply (norm_le_norm_sub_add _ _).trans ((add_le_add hb hstart).trans_eq ?_)
  simp only [Nat.cast_zero, zero_add, mul_one, M]
  ring
end BUC

section
open Topology Metric

/-! Local weighted estimates for spatial derivatives by interpolation outside large balls. -/

section
variable {E V X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local estimates against every radial exponential weight for a smooth linear family. -/
structure SmoothWeightedFamily (f : BUC X E → V → F) : Prop extends SmoothLinearFamily f where
  bound : ∀ {η : ℝ} (hη : 0 ≤ η) (R : ℝ), ∃ C ≥ (0 : ℝ), ∀ u, ∀ x ∈ closedBall (0 : V) R,
    ‖f u x‖ ≤ C * ‖BUC.scalarAction (BUC.radialWeight hη 0) u‖

namespace SmoothWeightedFamily
variable [CompleteSpace E] [ProperSpace V] {f : BUC X E → V → F} (h : SmoothWeightedFamily f)
include h

theorem derivative : SmoothWeightedFamily (fun u ↦ fderiv ℝ (f u)) := by
  have hd := h.toSmoothLinearFamily.derivative
  refine ⟨hd, ?_⟩
  intro η hη R
  have hp : 0 ≤ 2 * (η + 1) := by positivity
  obtain ⟨A, hA, h₀⟩ := h.bound hp (R + 1)
  obtain ⟨B, hB, h₂⟩ := hd.derivative.local_bound 0 (R + 1)
  let C := 2 * A + B
  have hC : 0 ≤ C := by unfold C; positivity
  have hd' := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))
  refine ⟨C * Real.exp η + 2 * C * Real.exp (2 * η) / (1 - Real.exp (-1)),
    by positivity, fun u x hx ↦ ?_⟩
  obtain ⟨T, hT⟩ := hd.linear x
  rw [← hT]
  apply BUC.weighted_bound_of_vanish hη hC T
  intro n v hv
  let δ := Real.exp (-((η + 1) * n))
  have hδ : 0 < δ := Real.exp_pos _
  have hball (y : V) (hy : y ∈ closedBall x 1) : y ∈ closedBall (0 : V) (R + 1) := by
    rw [mem_closedBall, add_comm]
    exact (dist_triangle y x 0).trans (add_le_add (mem_closedBall.mp hy) (mem_closedBall.mp hx))
  have hb := BUC.norm_radialWeight_le_of_vanish hp 0 v hv
  rw [mul_assoc, ← mul_neg, two_mul (-((η + 1) * n)), Real.exp_add] at hb
  rw [hT]
  apply (norm_fderiv_le_of_local_bounds (h.smooth v) hδ
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    (show 0 ≤ A * (δ * δ * ‖v‖) by positivity) (show 0 ≤ B * ‖v‖ by positivity)
    (fun y hy ↦ (h₀ v y (hball y hy)).trans (mul_le_mul_of_nonneg_left hb hA))
    (fun y hy ↦ h₂ v y (hball y hy))).trans_eq
  change _ = (2 * A + B) * δ * ‖v‖
  field_simp
end SmoothWeightedFamily
end

/-! Taking spatial derivatives commutes with extension to a weighted completion. -/

variable {E X : Type*} {V : Type} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (i : BUC X E →L[ℝ] Z)

structure IsWeightedEmbedding : Prop where
  dense : DenseRange i
  norm : ∃ η : ℝ, ∃ hη : 0 ≤ η, ∀ u, ‖i u‖ = ‖BUC.scalarAction (BUC.radialWeight hη 0) u‖

namespace SmoothWeightedFamily
variable [CompleteSpace F] {f : BUC X E → V → F} (h : SmoothWeightedFamily f)

def extension (x : V) : Z →L[ℝ] F := (h.linear x).choose.toLinearMap.extendOfNorm i.toLinearMap

variable {i} (hi : IsWeightedEmbedding i)
include hi

theorem extension_apply (x : V) (u : BUC X E) : h.extension i x (i u) = f u x := by
  obtain ⟨η, hη, hn⟩ := hi.norm
  obtain ⟨C, _, hC⟩ := h.bound hη ‖x‖
  refine (LinearMap.extendOfNorm_eq (e := i.toLinearMap) (f := (h.linear x).choose.toLinearMap)
    hi.dense ⟨C, fun v ↦ ?_⟩ u).trans ((h.linear x).choose_spec u)
  change ‖(h.linear x).choose v‖ ≤ C * ‖i v‖
  rw [(h.linear x).choose_spec, hn]
  exact hC v x (by simp)

theorem extension_local_bound (R : ℝ) : ∃ C : ℝ, ∀ x ∈ ball (0 : V) R, ‖h.extension i x‖ ≤ C := by
  obtain ⟨η, hη, hn⟩ := hi.norm
  obtain ⟨C, hC, hbound⟩ := h.bound hη R
  refine ⟨C, fun x hx ↦ LinearMap.opNorm_extendOfNorm_le (e := i.toLinearMap)
    (f := (h.linear x).choose.toLinearMap) hi.dense hC fun v ↦ ?_⟩
  change ‖(h.linear x).choose v‖ ≤ C * ‖i v‖
  rw [(h.linear x).choose_spec, hn]
  exact hbound v x (ball_subset_closedBall hx)

variable [CompleteSpace E] [ProperSpace V]

theorem extension_hasFDerivAt (v : Z) (x : V) :
    HasFDerivAt (fun y ↦ h.extension i y v) (h.derivative.extension i x v) x := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (hi.dense v)
  obtain ⟨C, hb⟩ := h.derivative.extension_local_bound hi (‖x‖ + 1)
  refine hasFDerivAt_of_tendstoUniformlyOn (f := fun j y ↦ h.extension i y (u j)) isOpen_ball
    (tendstoUniformlyOn_apply_of_opNorm_le hb ht) ?_
    (fun y _ ↦ (h.extension i y).continuous.continuousAt.tendsto.comp ht) (by simp)
  intro j y _
  obtain ⟨w, hw⟩ := hu j
  simp only [← hw, h.extension_apply hi, h.derivative.extension_apply hi]
  exact ((h.smooth w).differentiable (by simp) y).hasFDerivAt

theorem fderiv_extension (v : Z) :
    fderiv ℝ (fun x ↦ h.extension i x v) = fun x ↦ h.derivative.extension i x v :=
  funext fun x ↦ (h.extension_hasFDerivAt hi v x).fderiv

theorem extension_smooth (v : Z) : ContDiff ℝ ∞ (fun x ↦ h.extension i x v) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    exact fun x ↦ (h.extension_hasFDerivAt hi v x).continuousAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv, h.fderiv_extension hi]
    exact ⟨fun x ↦ (h.extension_hasFDerivAt hi v x).differentiableAt, by simp, ih h.derivative⟩
end SmoothWeightedFamily
end

/-! Regularity of smooth families extended to the weighted complex space. -/

namespace WeightedSpace
variable {X : Type*} [NormedAddCommGroup X]

theorem norm_inclusion (u : BUC X (ComplexState H)) :
    ‖inclusion hη u‖ = ‖BUC.scalarAction (BUC.radialWeight hη 0) u‖ := by
  change ‖BUC.complexScalarAction (BUC.radialWeight hη 0) u‖ = _
  rw [BUC.complexScalarAction_eq]

theorem isWeightedEmbedding :
    IsWeightedEmbedding ((inclusion (V := X) (H := H) hη).restrictScalars ℝ) :=
  ⟨denseRange_inclusion hη, η, hη, norm_inclusion hη⟩

variable {V : Type} {F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem smooth_extension {f : BUC X (ComplexState H) → V → F} (hf : SmoothWeightedFamily f)
    {g : WeightedSpace X H hη → V → F} (hg : ∀ x, Continuous (fun v ↦ g v x))
    (he : ∀ u, g (inclusion hη u) = f u) :
    (∀ v, ContDiff ℝ ∞ (g v)) ∧ (∀ x, Continuous (fun v ↦ fderiv ℝ (g v) x)) ∧
      ∀ x, Continuous (fun v ↦ fderiv ℝ (fderiv ℝ (g v)) x) := by
  let i := (inclusion (V := X) (H := H) hη).restrictScalars ℝ
  have hi : IsWeightedEmbedding i := isWeightedEmbedding hη
  have heq : g = fun v x ↦ hf.extension i x v := by
    funext v x
    apply congrFun (hi.dense.equalizer (hg x) (hf.extension i x).continuous ?_) v
    funext u
    exact (congrFun (he u) x).trans (hf.extension_apply hi x u).symm
  rw [heq]
  refine ⟨hf.extension_smooth hi, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [hf.fderiv_extension hi]
    exact (hf.derivative.extension i x).continuous
  · simp only [hf.fderiv_extension hi, hf.derivative.fderiv_extension hi]
    exact (hf.derivative.derivative.extension i x).continuous
end WeightedSpace
end SpiralWave
