/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.LogRadius
public import SpiralWave.CGL.Core.Profile
public import SpiralWave.CGL.Core.Modes.MovingFrame

/-! # The linearized CGL core equation in the rotating frame

In logarithmic polar coordinates the principal part is the flat Laplacian.
The angular derivative of the frame cancels the undifferentiated rotation
after substitution of the phase equation.
-/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Complex Function LogRadius
open scoped ContDiff Laplacian

namespace Core
variable (Φ : ℝ → ℝ) (v : ℝ^2 → ComplexState (ℝ^2))

def radialComponent (t θ : ℝ) :=
  component (radial (Φ (Real.exp t) + θ)) (v (polarPoint (Real.exp t) θ))

def tangentComponent (t θ : ℝ) :=
  component (tangent (Φ (Real.exp t) + θ)) (v (polarPoint (Real.exp t) θ))

private theorem angular_frame {A : ℝ} {u : ℝ → ComplexState (ℝ^2)}
    (hu : ContDiff ℝ 2 u) (θ : ℝ) :
    let R := component (radial (A + θ))
    let T := component (tangent (A + θ))
    let x := fun s ↦ component (radial (A + s)) (u s)
    let y := fun s ↦ component (tangent (A + s)) (u s)
    R (deriv u θ) = deriv x θ - y θ ∧ T (deriv u θ) = deriv y θ + x θ ∧
    R (deriv (deriv u) θ) = deriv (deriv x) θ - 2 * deriv y θ - x θ ∧
    T (deriv (deriv u) θ) = deriv (deriv y) θ + 2 * deriv x θ - y θ := by
  have hd : deriv (fun s : ℝ ↦ A + s) = fun _ ↦ 1 :=
    funext fun s ↦ ((hasDerivAt_id' s).const_add A).deriv
  simpa only [hd, deriv_const', ofReal_zero, ofReal_one, one_pow, mul_one, one_mul,
    zero_mul, sub_zero, add_zero] using
    frame_derivatives (φ := fun s ↦ A + s) (by fun_prop) hu θ

private theorem radial_frame {β K : ℝ} {F Φ : ℝ → ℝ} {u : ℝ → ComplexState (ℝ^2)}
    (h : IsRadialProfile β K F Φ) (hu : ContDiff ℝ 2 u) (t θ : ℝ) :
    let R := component (radial (Φ (Real.exp t) + θ))
    let T := component (tangent (Φ (Real.exp t) + θ))
    let x := fun s ↦ component (radial (Φ (Real.exp s) + θ)) (u s)
    let y := fun s ↦ component (tangent (Φ (Real.exp s) + θ)) (u s)
    let w : ℂ := ↑(twist Φ t)
    let d : ℂ := ↑(deriv (twist Φ) t)
    R (deriv (deriv u) t) = deriv (deriv x) t + 2 * w * deriv y t + d * y t - w ^ 2 * x t ∧
    T (deriv (deriv u) t) = deriv (deriv y) t - 2 * w * deriv x t - d * x t - w ^ 2 * y t := by
  let φ (s : ℝ) := Φ (Real.exp s) + θ
  have hc : ContDiff ℝ 2 φ := ((h.phase.of_le (by simp)).comp Real.contDiff_exp).add contDiff_const
  have hd : deriv φ = -twist Φ := by
    funext s
    have he := ((h.phase.differentiable (by simp) _).hasDerivAt.comp
      (h := Real.exp) s (Real.hasDerivAt_exp s)).add_const θ
    simpa [φ, twist, mul_comm, comp_def] using he.deriv
  have he := (frame_derivatives hc hu t).2.2
  simp only [hd, deriv.neg, Pi.neg_apply, ofReal_neg, neg_sq, mul_neg, neg_mul,
    sub_neg_eq_add, ← sub_eq_add_neg] at he
  exact he

private theorem polar_smooth : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ polarPoint (Real.exp z.1) z.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> simp [polarPoint] <;> fun_prop

variable {v Φ}

theorem components_smooth (hΦ : ContDiff ℝ ∞ Φ) (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 2 (uncurry (radialComponent Φ v)) ∧
    ContDiff ℝ 2 (uncurry (tangentComponent Φ v)) := by
  have hφ : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ Φ (Real.exp z.1) + z.2) :=
    ((hΦ.of_le (by simp)).comp (Real.contDiff_exp.comp contDiff_fst)).add contDiff_snd
  have hr := (radial_smooth.of_le (by simp)).comp hφ
  have ht := angularDirection.contDiff.comp hr
  have hu := hv.comp polar_smooth
  let L : ℝ^2 →L[ℝ] ComplexState (ℝ^2) →L[ℝ] ℂ :=
    (ContinuousLinearMap.restrictScalarsL ℂ (ComplexState (ℝ^2)) ℂ ℝ ℝ).comp component
  have hL : ContDiff ℝ 2 L := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ^2)
    (F := ComplexState (ℝ^2) →L[ℝ] ℂ) L
  have hx := (hL.comp hr).clm_apply hu
  have hy := (hL.comp ht).clm_apply hu
  exact ⟨hx, hy⟩

theorem components_periodic (Φ : ℝ → ℝ) (v : ℝ^2 → ComplexState (ℝ^2)) (t : ℝ) :
    Periodic (radialComponent Φ v t) (2 * Real.pi) ∧
    Periodic (tangentComponent Φ v t) (2 * Real.pi) := by
  constructor <;> intro θ <;>
    simp [radialComponent, tangentComponent, tangent, polarPoint, ← add_assoc,
      radial_periodic _]

private theorem projected_laplacian {β K : ℝ} {F : ℝ → ℝ} (h : IsRadialProfile β K F Φ)
    (hv : ContDiff ℝ 2 v) (t θ : ℝ) :
    let r := Real.exp t
    let x := radialComponent Φ v
    let y := tangentComponent Φ v
    let w : ℂ := ↑(twist Φ t)
    let d : ℂ := ↑(deriv (twist Φ) t)
    let R := component (radial (Φ r + θ))
    let T := component (tangent (Φ r + θ))
    let z := polarPoint r θ
    R (aderiv v z) = deriv (x t) θ - y t θ ∧
    T (aderiv v z) = deriv (y t) θ + x t θ ∧
    ↑(r ^ 2) * R (Δ v z) =
      (deriv (deriv (fun s ↦ x s θ)) t + 2 * w * deriv (fun s ↦ y s θ) t +
        d * y t θ - w ^ 2 * x t θ) +
      (deriv (deriv (x t)) θ - 2 * deriv (y t) θ - x t θ) ∧
    ↑(r ^ 2) * T (Δ v z) =
      (deriv (deriv (fun s ↦ y s θ)) t - 2 * w * deriv (fun s ↦ x s θ) t -
        d * x t θ - w ^ 2 * y t θ) +
      (deriv (deriv (y t)) θ + 2 * deriv (x t) θ - y t θ) := by
  have hc := hv.comp polar_smooth
  have hr : ContDiff ℝ 2 (fun s ↦ v (polarPoint (Real.exp s) θ)) :=
    hc.comp (contDiff_id.prodMk contDiff_const)
  have ha : ContDiff ℝ 2 (fun α ↦ v (polarPoint (Real.exp t) α)) :=
    hc.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hr₁, hr₂⟩ := radial_frame h hr t θ
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := angular_frame (A := Φ (Real.exp t)) ha θ
  rw [polar_angle_deriv (hv.differentiable (by decide))] at ha₁ ha₂
  refine ⟨ha₁, ha₂, ?_, ?_⟩
  · rw [← component_smul, log_polar_laplacian hv, map_add, hr₁, ha₃]
    rfl
  · rw [← component_smul, log_polar_laplacian hv, map_add, hr₂, ha₄]
    rfl

theorem component_equations {β K : ℝ} {α : ℕ} {μ : ℂ} {F : ℝ → ℝ}
    {b : ℝ^2 → ComplexState (ℝ^2)} (h : IsRadialProfile β K F Φ)
    (hv : IsCoreResolventSolution (cgl_f β) cgl_D (frequency β K) (profile F Φ) α μ v b)
    (t θ : ℝ) :
    let r : ℂ := ↑(Real.exp t)
    let x := radialComponent Φ v
    let y := tangentComponent Φ v
    let w : ℂ := ↑(twist Φ t)
    let p : ℂ := ↑(logSlope F t)
    let B : ℂ := ↑(potential F Φ t)
    let a : ℂ := ↑(amp F t)
    let Ω : ℂ := ↑(frequency β K)
    r ^ 2 * radialComponent Φ b t θ =
      deriv (deriv (fun s ↦ x s θ)) t + deriv (deriv (x t)) θ - B * x t θ -
        2 * r ^ 2 * a ^ 2 * x t θ + 2 * w * (deriv (fun s ↦ y s θ) t - p * y t θ) -
        2 * deriv (y t) θ + r ^ 2 * (Ω * deriv (x t) θ - μ * x t θ) ∧
    r ^ 2 * tangentComponent Φ b t θ =
      deriv (deriv (fun s ↦ y s θ)) t + deriv (deriv (y t)) θ - B * y t θ -
        2 * β * r ^ 2 * a ^ 2 * x t θ - 2 * w * (deriv (fun s ↦ x s θ) t - p * x t θ) +
        2 * deriv (x t) θ + r ^ 2 * (Ω * deriv (y t) θ - μ * y t θ) := by
  let r := Real.exp t
  let z := polarPoint r θ
  let φ := Φ r + θ
  have he : Δ v z + frequency β K • aderiv v z +
      complexify (fderiv ℝ (cgl_f β) (amp F t • radial φ)) (v z) - μ • v z = b z := by
    have he := hv.equation z
    unfold z r at he
    rw [h.polar (Real.exp_pos t).le] at he
    simpa only [cgl_D, LinearMap.baseChange_id, LinearMap.id_apply] using! he
  obtain ⟨hr, ht, hr', ht'⟩ := projected_laplacian h hv.smooth t θ
  have h₁ := congrArg (component (radial φ)) he
  have h₂ := congrArg (component (tangent φ)) he
  have hl := component_linearization β (amp F t) φ (v z)
  simp only [map_sub, map_add, component_smul, map_smul, smul_eq_mul, hl.1, hl.2] at h₁ h₂
  dsimp only [z, φ, r] at h₁ h₂
  rw [hr] at h₁
  rw [ht] at h₂
  simp only [radialComponent, tangentComponent, (h.twist_deriv t).deriv, frequency, potential,
    ofReal_sub, ofReal_add, ofReal_one, ofReal_mul, ofReal_ofNat, ofReal_pow] at h₁ h₂ hr' ht' ⊢
  constructor
  · linear_combination hr' - (Real.exp t : ℂ) ^ 2 * h₁
  · linear_combination ht' - (Real.exp t : ℂ) ^ 2 * h₂

end Core
end SpiralWave.CGL
