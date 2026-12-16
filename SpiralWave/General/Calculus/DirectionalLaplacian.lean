/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.FunctionSpaces.BUC

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function InnerProductSpace Set
open scoped ContDiff Laplacian Topology

/-! Multiplication by a smooth cutoff. -/

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
variable [NormedSpace ℝ E]

/-- Smoothness is needed only on the closed support of the scalar cutoff. -/
theorem contDiff_cutoff_smul {χ : X → ℝ} {F : X → E} {k : ℕ∞ω}
    (hχ : ContDiff ℝ k χ) (hF : ∀ z ∈ tsupport χ, ContDiffAt ℝ k F z) :
    ContDiff ℝ k (fun z ↦ χ z • F z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hF z hz)
  · have he : χ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    apply (contDiffAt_const : ContDiffAt ℝ k (fun _ : X ↦ (0 : E)) z).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    simp only [hy, zero_smul, Pi.zero_apply]

omit [NormedSpace ℝ X] in
theorem cutoff_smul_eq_near_zero {χ : X → ℝ} {F : X → E} (hχ : χ =ᶠ[𝓝 0] 1) :
    (fun z ↦ χ z • F z) =ᶠ[𝓝 0] F := by
  filter_upwards [hχ] with z hz
  simp only [hz, Pi.one_apply, one_smul]

section
/-! Linearity of the angular derivative. -/
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem aderiv_const_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (c : 𝕜) {u : ℝ^2 → E} (hu : Differentiable ℝ u) :
    ∀ x, aderiv (c • u) x = c • aderiv u x := by
  intro x
  simp only [aderiv, fderiv_const_smul (hu x), _root_.smul_apply]
end

/-! The Laplacian product formula and its quantitative cutoff error on the plane. -/

theorem fderiv_direction_apply {u : X → E} (hu : ContDiff ℝ 2 u) (e x v : X) :
    fderiv ℝ (fun y ↦ fderiv ℝ u y e) x v = fderiv ℝ (fderiv ℝ u) x v e := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hh := (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp x hd.hasFDerivAt
  exact congrArg (fun L : X →L[ℝ] E ↦ L v) hh.fderiv

theorem second_fderiv_smul_diagonal {χ : X → ℝ} {u : X → E}
    (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (x e : X) :
    fderiv ℝ (fderiv ℝ (fun y ↦ χ y • u y)) x e e =
      χ x • fderiv ℝ (fderiv ℝ u) x e e +
      (fderiv ℝ χ x e) • (fderiv ℝ u x e) +
      (fderiv ℝ χ x e) • (fderiv ℝ u x e) +
      (fderiv ℝ (fderiv ℝ χ) x e e) • u x := by
  have hχd := hχ.differentiable (by norm_num) x
  have hud := hu.differentiable (by norm_num) x
  have hχd' : DifferentiableAt ℝ (fun y ↦ fderiv ℝ χ y e) x :=
    ((hχ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero x
  have hud' : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y e) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero x
  have he : (fun y ↦ fderiv ℝ (fun z ↦ χ z • u z) y e) =
      fun y ↦ χ y • fderiv ℝ u y e + fderiv ℝ χ y e • u y := by
    funext y
    rw [fderiv_fun_smul (hχ.differentiable (by norm_num) y) (hu.differentiable (by norm_num) y)]
    rfl
  rw [← fderiv_direction_apply
    (show ContDiff ℝ 2 (fun y ↦ χ y • u y) from hχ.smul hu) e x e, he]
  have hd := (hχd.hasFDerivAt.smul hud'.hasFDerivAt).add (hχd'.hasFDerivAt.smul hud.hasFDerivAt)
  have hh := congrArg (fun L : X →L[ℝ] E ↦ L e) hd.fderiv
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    fderiv_direction_apply hχ, fderiv_direction_apply hu] at hh
  exact hh.trans (by module)

def cutoffLaplacianError (χ : ℝ^2 → ℝ) (u : ℝ^2 → E) (x : ℝ^2) : E :=
  (Δ χ x) • u x + (2 : ℝ) • ∑ i : Fin 2,
    fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 2) ℝ i) •
      fderiv ℝ u x (EuclideanSpace.basisFun (Fin 2) ℝ i)

theorem laplacian_function_smul {χ : ℝ^2 → ℝ} {u : ℝ^2 → E}
    (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (x : ℝ^2) :
    Δ (fun y ↦ χ y • u y) x = χ x • Δ u x + cutoffLaplacianError χ u x := by
  unfold cutoffLaplacianError
  simp only [← BUC.hessianTrace_fderiv, BUC.hessianTrace_apply, second_fderiv_smul_diagonal hχ hu,
    Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul]
  module

/-! Differentiating a time-dependent field along a differentiable spatial curve. -/
theorem hasDerivAt_moving_evaluation {u : ℝ → X → E} {γ : ℝ → X} {t : ℝ} {v : E} {w : X}
    (hu : DifferentiableAt ℝ (fun p : ℝ × X ↦ u p.1 p.2) (t, γ t))
    (ht : HasDerivAt (fun s ↦ u s (γ t)) v t) (hγ : HasDerivAt γ w t) :
    HasDerivAt (fun s ↦ u s (γ s)) (v + fderiv ℝ (u t) (γ t) w) t := by
  let A := fderiv ℝ (fun p : ℝ × X ↦ u p.1 p.2) (t, γ t)
  have htotal : HasFDerivAt (fun p : ℝ × X ↦ u p.1 p.2) A (t, γ t) := hu.hasFDerivAt
  have htime' := htotal.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (γ t)))
  have htime : A (1, 0) = v := htime'.unique ht
  have hspace : fderiv ℝ (u t) (γ t) = A.comp (ContinuousLinearMap.inr ℝ ℝ X) :=
    (htotal.comp (γ t)
      ((hasFDerivAt_const t (γ t)).prodMk (hasFDerivAt_id (γ t)))).fderiv
  have hsplit : A (1, w) = v + fderiv ℝ (u t) (γ t) w := by
    rw [hspace, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← htime, ← map_add]
    simp
  have hcurve := htotal.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hγ)
  rw [hsplit] at hcurve
  exact hcurve
end SpiralWave
