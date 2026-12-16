/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Heat.DiffusionGenerator
public import SpiralWave.General.FunctionSpaces.CompactFields
public import SpiralWave.General.Calculus.DirectionalLaplacian

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function InnerProductSpace Set
open scoped ContDiff Laplacian Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H}

namespace IsSmoothParabolic
variable (h : IsSmoothParabolic f D)

/-- The product rule for a strongly continuous heat family acting on a varying datum. -/
private theorem hasDerivAt_heat_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : BoundedSemigroup E) {U : ℝ → E} {V W : E}
    {r : ℝ} (hd : HasDerivAt U V r)
    (hs : HasDerivAt (fun q ↦ S.op (q ^ 2) (U r)) W r) :
    HasDerivAt (fun q ↦ S.op (q ^ 2) (U q)) (W + S.op (r ^ 2) V) r := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hq : Tendsto (fun q : ℝ ↦ q ^ 2) (𝓝[≠] r) (𝓝 (r ^ 2)) :=
    (continuousAt_id.pow 2).continuousWithinAt.tendsto
  have hc : Tendsto (fun q ↦ S.op (q ^ 2) (slope U r q)) (𝓝[≠] r)
      (𝓝 (S.op (r ^ 2) V)) :=
    (S.jointContinuous.tendsto (r ^ 2, V)).comp
      (hq.prodMk_nhds (hasDerivAt_iff_tendsto_slope.mp hd))
  apply ((hasDerivAt_iff_tendsto_slope.mp hs).add hc).congr'
  exact Eventually.of_forall fun q ↦ by
    simp only [slope_def_module, map_smul, map_sub, ← smul_add]
    rw [add_comm, sub_add_sub_cancel]

/-- Differentiate the heat average backwards in time. Using the square root
of elapsed time as parameter removes the singularity in the gradient estimate. -/
theorem reverse_heat_deriv {U : ℝ → BUC (ℝ^2) H} {V : BUC (ℝ^2) H} {t r : ℝ}
    (hr : 0 < r) (hd : HasDerivAt U V (t - r ^ 2))
    (hu : ContDiff ℝ 2 (U (t - r ^ 2))) (hs : HasCompactSupport (U (t - r ^ 2))) :
    ∃ L : BUC (ℝ^2) H, (∀ x, L x = D (Δ (U (t - r ^ 2) : ℝ^2 → H) x)) ∧
      HasDerivAt (fun q ↦ h.diffusionHeat (q ^ 2) (U (t - q ^ 2)))
        ((-2 * r) • h.diffusionHeat (r ^ 2) (V - L)) r := by
  have hv : ContDiff ℝ 1 (fderiv ℝ (U (t - r ^ 2))) := hu.fderiv_right (by norm_num)
  let v := BUC.ofCompact hv.continuous (hs.fderiv ℝ)
  let w := BUC.ofCompact (hv.continuous_fderiv one_ne_zero) ((hs.fderiv ℝ).fderiv ℝ)
  let L := BUC.postcomp (D.toContinuousLinearMap.comp BUC.hessianTrace) w
  refine ⟨L, fun x ↦ ?_, ?_⟩
  · simp [L, w, BUC.hessianTrace_fderiv]
  have he := h.hasDerivAt_diffusionHeat (U (t - r ^ 2)) v w
    (fun x ↦ (hu.differentiable (by norm_num) x).hasFDerivAt)
    (fun x ↦ (hv.differentiable one_ne_zero x).hasFDerivAt) (sq_pos_of_pos hr)
  have hq : HasDerivAt (fun q : ℝ ↦ q ^ 2) (2 * r) r := by
    simpa using! (hasDerivAt_id' r).pow 2
  apply (hasDerivAt_heat_path h.diffusionSemigroup (U := fun q ↦ U (t - q ^ 2))
    (hd.scomp (h := fun q ↦ t - q ^ 2) r (hq.const_sub t)) (he.scomp (h := fun q ↦ q ^ 2) r hq)).congr_deriv
  change (2 * r) • h.diffusionHeat (r ^ 2) L + h.diffusionHeat (r ^ 2) (-(2 * r) • V) = _
  rw [map_smul, map_sub]
  module

/-- Bound a spatial derivative after heat evolution by the size of the
undifferentiated field. -/
theorem heat_derivative_bound {g : ℝ^2 → H} (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖g x‖ ≤ B) {r : ℝ} (hr : 0 < r)
    (e : ℝ^2) (he : ‖e‖ = 1) :
    ∃ W : BUC (ℝ^2) H, (∀ x, W x = fderiv ℝ g x e) ∧
      r * ‖h.diffusionHeat (r ^ 2) W‖ ≤ h.diffusionGradientBound * B := by
  let u := BUC.ofCompact hg.continuous hs
  let v := BUC.ofCompact (hg.continuous_fderiv one_ne_zero) (hs.fderiv ℝ)
  refine ⟨BUC.postcomp (ContinuousLinearMap.apply ℝ H e) v, fun x ↦ rfl, ?_⟩
  rw [← h.diffusionGradient_apply_direction u v
    (fun x ↦ (hg.differentiable one_ne_zero x).hasFDerivAt) (sq_pos_of_pos hr)]
  have hh := h.norm_diffusionGradient_le (sq_pos_of_pos hr) u
  rw [Real.sqrt_sq hr.le] at hh
  have hn : ‖u‖ ≤ B := (BUC.norm_le hB).mpr hb
  have hG := h.diffusionGradientBound_nonneg
  calc
    _ ≤ r * (h.diffusionGradientBound / r * B) := by
      apply mul_le_mul_of_nonneg_left _ hr.le
      apply (BUC.norm_le (by positivity)).mpr
      intro x
      exact ((h.diffusionGradient _ u x).le_opNorm e).trans (by
        rw [he, mul_one]
        exact ((BUC.norm_apply_le _ _).trans hh).trans (by gcongr))
    _ = _ := by field_simp

end IsSmoothParabolic

private theorem cutoff_divergence {χ : ℝ^2 → ℝ} {u : ℝ^2 → H}
    (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (x : ℝ^2) :
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i) • D (u y)) x (b i) =
      (Δ χ x) • D (u x) + ∑ i, fderiv ℝ χ x (b i) • D (fderiv ℝ u x (b i)) := by
  intro b
  have he (e : ℝ^2) : fderiv ℝ (fun y ↦ fderiv ℝ χ y e • D (u y)) x e =
      fderiv ℝ (fderiv ℝ χ) x e e • D (u x) + fderiv ℝ χ x e • D (fderiv ℝ u x e) := by
    have hc := ((hχ.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiff_const (c := e))).differentiable one_ne_zero x
    have hd := D.toContinuousLinearMap.hasFDerivAt.comp x
      (hu.differentiable (by norm_num) x).hasFDerivAt
    have hh := congrArg (fun L : ℝ^2 →L[ℝ] H ↦ L e) (hc.hasFDerivAt.smul hd).fderiv
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      fderiv_direction_apply hχ, ContinuousLinearMap.comp_apply] at hh
    exact hh.trans (add_comm _ _)
  simp_rw [he, Finset.sum_add_distrib, ← Finset.sum_smul, ← BUC.hessianTrace_fderiv χ,
    BUC.hessianTrace_apply]
  rfl

namespace IsSmoothParabolic
variable (h : IsSmoothParabolic f D)

private theorem localized_residual {χ : ℝ^2 → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hs : HasCompactSupport χ) {P : ℝ} (hP : 0 ≤ P)
    (hb : ∀ x, ‖χ x‖ ≤ P ∧ ‖fderiv ℝ χ x‖ ≤ P ∧ ‖Δ χ x‖ ≤ P)
    {u F : ℝ^2 → H} (hu : ContDiff ℝ 2 u) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ x ∈ tsupport χ, ‖u x‖ ≤ M ∧ ‖F x‖ ≤ M)
    {V L : BUC (ℝ^2) H} (hv : ∀ x, V x = χ x • (D (Δ u x) + F x))
    (hl : ∀ x, L x = D (Δ (fun y ↦ χ y • u y) x)) {r : ℝ} (hr : 0 < r) :
    ∃ Z : BUC (ℝ^2) H, ∃ W : Fin 2 → BUC (ℝ^2) H,
      Z = V - L + (2 : ℝ) • ∑ i, W i ∧
      ‖Z‖ ≤ (P + P * ‖D.toContinuousLinearMap‖) * M ∧
      ∀ i, r * ‖h.diffusionHeat (r ^ 2) (W i)‖ ≤
        h.diffusionGradientBound * (P * (‖D.toContinuousLinearMap‖ * M)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let G (i : Fin 2) (x : ℝ^2) := fderiv ℝ χ x (b i) • D (u x)
  let N := ‖D.toContinuousLinearMap‖
  have huD (x : ℝ^2) (hx : x ∈ tsupport χ) : ‖D (u x)‖ ≤ N * M :=
    (D.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hm x hx).1 (norm_nonneg _))
  have hg (i : Fin 2) : ContDiff ℝ 1 (G i) :=
    ((hχ.fderiv_right (by norm_num)).clm_apply contDiff_const).smul
      (D.toContinuousLinearMap.contDiff.comp (hu.of_le (by norm_num)))
  have hgB (i : Fin 2) (x : ℝ^2) : ‖G i x‖ ≤ P * (N * M) := by
    unfold G
    by_cases hx : x ∈ tsupport χ
    · rw [norm_smul]
      exact mul_le_mul (((fderiv ℝ χ x).le_opNorm _).trans (by
        rw [b.norm_eq_one, mul_one]; exact (hb x).2.1)) (huD x hx) (norm_nonneg _) hP
    have hh : fderiv ℝ χ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hx' ↦ hx (tsupport_fderiv_subset ℝ hx'))
    simp only [hh, _root_.zero_apply, zero_smul, norm_zero]
    unfold N
    positivity
  choose W hw hwB using fun i ↦ h.heat_derivative_bound (hg i)
    ((hs.fderiv_apply ℝ (b i)).smul_right) (by unfold N; positivity : 0 ≤ P * (N * M))
    (hgB i) hr _ (b.norm_eq_one i)
  let Z := V - L + (2 : ℝ) • ∑ i, W i
  have he (x : ℝ^2) : Z x = χ x • F x + (Δ χ x) • D (u x) := by
    change (V - L) x + (2 : ℝ) • BUC.evaluation x (∑ i, W i) = _
    rw [map_sum, BUC.sub_apply, hv, hl, laplacian_function_smul hχ hu, cutoffLaplacianError]
    simp only [BUC.evaluation_apply, hw, G, map_add, map_smul, map_sum, smul_add]
    rw [cutoff_divergence hχ hu]
    module
  have hZ : ‖Z‖ ≤ (P + P * N) * M := by
    apply (BUC.norm_le (by unfold N; positivity)).mpr
    intro x
    rw [he]
    by_cases hx : x ∈ tsupport χ
    · apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, add_mul, mul_assoc]
      exact add_le_add (mul_le_mul (hb x).1 (hm x hx).2 (norm_nonneg _) hP)
        (mul_le_mul (hb x).2.2 (huD x hx) (norm_nonneg _) hP)
    have hh : fderiv ℝ (fderiv ℝ χ) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hx' ↦
        hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ hx')))
    rw [image_eq_zero_of_notMem_tsupport hx, ← BUC.hessianTrace_fderiv, hh, map_zero,
      zero_smul, zero_smul, add_zero, norm_zero]
    unfold N
    positivity
  exact ⟨Z, W, rfl, hZ, hwB⟩

/-- The cutoff commutator is a bounded term plus a divergence of bounded
fields. This permits estimates without any bound on the solution gradient. -/
theorem localized_residual_bound {χ : ℝ^2 → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hs : HasCompactSupport χ) {P : ℝ} (hP : 0 ≤ P)
    (hb : ∀ x, ‖χ x‖ ≤ P ∧ ‖fderiv ℝ χ x‖ ≤ P ∧ ‖Δ χ x‖ ≤ P)
    {u F : ℝ^2 → H} (hu : ContDiff ℝ 2 u) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ x ∈ tsupport χ, ‖u x‖ ≤ M ∧ ‖F x‖ ≤ M)
    {V L : BUC (ℝ^2) H} (hv : ∀ x, V x = χ x • (D (Δ u x) + F x))
    (hl : ∀ x, L x = D (Δ (fun y ↦ χ y • u y) x)) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ‖(-2 * r) • h.diffusionHeat (r ^ 2) (V - L)‖ ≤
      (2 * h.diffusionSemigroup.bound * (P + P * ‖D.toContinuousLinearMap‖) +
        8 * h.diffusionGradientBound * P * ‖D.toContinuousLinearMap‖) * M := by
  let N := ‖D.toContinuousLinearMap‖
  obtain ⟨Z, W, hZW, hZ, hwB⟩ := h.localized_residual hχ hs hP hb hu hM hm hv hl hr
  have h₁ : r * ‖h.diffusionHeat (r ^ 2) Z‖ ≤
      h.diffusionSemigroup.bound * ((P + P * N) * M) :=
    (mul_le_of_le_one_left (norm_nonneg _) hr').trans
      ((h.diffusionSemigroup.norm_bound _ Z).trans (mul_le_mul_of_nonneg_left hZ (by positivity)))
  have h₂ : r * ‖h.diffusionHeat (r ^ 2) (∑ i, W i)‖ ≤
      2 * (h.diffusionGradientBound * (P * (N * M))) := by
    rw [map_sum, Fin.sum_univ_two, two_mul]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr.le).trans (by
      rw [mul_add]; exact add_le_add (hwB 0) (hwB 1))
  rw [show V - L = Z - (2 : ℝ) • ∑ i, W i by rw [hZW, add_sub_cancel_right], map_sub, map_smul, norm_smul,
    Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ 2 * r)).trans
  rw [norm_smul, Real.norm_of_nonneg two_pos.le]
  unfold N at *
  linarith only [h₁, h₂]


end IsSmoothParabolic
end SpiralWave
