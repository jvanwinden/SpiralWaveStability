/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Geometry.PolarGeometry

/-! # Laplacian in polar coordinates -/

@[expose] public noncomputable section

namespace SpiralWave
open Function
open scoped ContDiff Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem trace_angular (A : ℝ^2 →L[ℝ] ℝ^2 →L[ℝ] E) (x : ℝ^2) :
    ‖x‖ ^ 2 • BUC.hessianTrace A = A x x + A (angularDirection x) (angularDirection x) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have he (v : ℝ^2) : v = v 0 • e 0 + v 1 • e 1 := by
    simpa [e, Fin.sum_univ_two] using (e.sum_repr v).symm
  rw [BUC.hessianTrace_apply, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  conv_rhs => rw [he (angularDirection x), he x]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, e,
    angularDirection_apply]
  simp
  module

theorem hasDerivAt_polar_angle (r θ : ℝ) :
    HasDerivAt (polarPoint r) (angularDirection (polarPoint r θ)) θ := by
  rw [show polarPoint r = fun t ↦ rotate t !₂[r, 0] from
    funext fun _ ↦ (rotate_axis_eq_polarPoint _ _).symm, angularDirection_apply]
  exact hasDerivAt_rotate θ _

theorem hasDerivAt_polar_radius (r θ : ℝ) :
    HasDerivAt (fun s ↦ polarPoint s θ) (polarPoint 1 θ) r := by
  simpa only [smul_polarPoint, mul_one, one_smul] using
    (hasDerivAt_id' r).smul_const (polarPoint 1 θ)

variable {u : ℝ^2 → E}

theorem polar_angle_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℝ^2 → E} (hu : Differentiable ℝ u) (r θ : ℝ) :
    deriv (fun t ↦ u (polarPoint r t)) θ = aderiv u (polarPoint r θ) := by
  rw [aderiv_eq_angularDirection]
  exact ((hu _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polar_angle r θ)).deriv

private theorem second_along_curve (hu : ContDiff ℝ 2 u)
    {γ v : ℝ → ℝ^2} (hγ : ∀ t, HasDerivAt γ (v t) t)
    {t : ℝ} {a : ℝ^2} (hv : HasDerivAt v a t) :
    deriv (deriv (fun s ↦ u (γ s))) t =
      fderiv ℝ (fderiv ℝ u) (γ t) (v t) (v t) + fderiv ℝ u (γ t) a := by
  have he (s : ℝ) : deriv (fun s ↦ u (γ s)) s = fderiv ℝ u (γ s) (v s) :=
    ((hu.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt s (hγ s)).deriv
  rw [funext he]
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (γ t)
  exact ((hd.hasFDerivAt.comp_hasDerivAt t (hγ t)).clm_apply hv).deriv

/-- Polar Laplacian with the singular coefficients cleared. -/
theorem polar_laplacian (hu : ContDiff ℝ 2 u) (r θ : ℝ) :
    r ^ 2 • Δ u (polarPoint r θ) =
      r ^ 2 • deriv (deriv (fun s ↦ u (polarPoint s θ))) r +
      r • deriv (fun s ↦ u (polarPoint s θ)) r +
      deriv (deriv (fun t ↦ u (polarPoint r t))) θ := by
  have ha : HasDerivAt (fun t ↦ angularDirection (polarPoint r t)) (-polarPoint r θ) θ := by
    have he (x : ℝ^2) : angularDirection (angularDirection x) = -x := by
      ext i
      fin_cases i <;> simp [angularDirection_apply]
    rw [← he]
    exact angularDirection.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polar_angle r θ)
  have ht := trace_angular (fderiv ℝ (fderiv ℝ u) (polarPoint r θ)) (polarPoint r θ)
  rw [norm_polarPoint, sq_abs, BUC.hessianTrace_fderiv] at ht
  rw [ht, second_along_curve hu (fun s ↦ hasDerivAt_polar_radius s θ)
      (hasDerivAt_const r (polarPoint 1 θ)),
    second_along_curve hu (hasDerivAt_polar_angle r) ha]
  have hd : deriv (fun s ↦ u (polarPoint s θ)) r =
      fderiv ℝ u (polarPoint r θ) (polarPoint 1 θ) :=
    ((hu.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_polar_radius r θ)).deriv
  have hs (A : ℝ^2 →L[ℝ] ℝ^2 →L[ℝ] E) :
      r ^ 2 • A (polarPoint 1 θ) (polarPoint 1 θ) = A (polarPoint r θ) (polarPoint r θ) := by
    rw [pow_two, mul_smul, ← map_smul (A _), ← _root_.smul_apply, ← map_smul A,
      smul_polarPoint, mul_one]
  rw [hd, map_zero, add_zero, map_neg, hs, ← map_smul, smul_polarPoint, mul_one]
  abel

/-- In logarithmic radius the radial Laplacian becomes a second derivative. -/
theorem log_polar_laplacian (hu : ContDiff ℝ 2 u) (t θ : ℝ) :
    Real.exp t ^ 2 • Δ u (polarPoint (Real.exp t) θ) =
      deriv (deriv (fun s ↦ u (polarPoint (Real.exp s) θ))) t +
      deriv (deriv (fun α ↦ u (polarPoint (Real.exp t) α))) θ := by
  let f (r : ℝ) := u (polarPoint r θ)
  have hc : ContDiff ℝ 2 f := by
    refine hu.comp (show ContDiff ℝ 2 (fun r ↦ polarPoint r θ) from ?_)
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i <;> simp [polarPoint] <;> fun_prop
  have hd : ContDiff ℝ 1 (deriv f) := hc.deriv'
  have he (s : ℝ) : deriv (fun s ↦ u (polarPoint (Real.exp s) θ)) s =
      Real.exp s • deriv f (Real.exp s) :=
    ((hc.differentiable (by decide) _).hasDerivAt.scomp (h := Real.exp) s
      (Real.hasDerivAt_exp s)).deriv
  have he' := (Real.hasDerivAt_exp t).fun_smul
    ((hd.differentiable one_ne_zero _).hasDerivAt.scomp (h := Real.exp) t (Real.hasDerivAt_exp t))
  simp only [comp_apply] at he'
  rw [polar_laplacian hu, funext he, he'.deriv, sq, mul_smul]

end SpiralWave
