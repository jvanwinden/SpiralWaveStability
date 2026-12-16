/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Geometry.PolarGeometry

@[expose] public noncomputable section

namespace SpiralWave
open Complex Function
open scoped ContDiff RealInnerProductSpace TensorProduct

-- In Challenge, Lean reuses the proofs of Nat.AtLeastTwo 2 and NeZero 2 from
-- aderiv. The comparator checks their names, and the proof cache is module-local.
set_option linter.auxLemma false in
attribute [local instance] aderiv._proof_1 aderiv._proof_2 in
/-- The cubic CGL reaction in real coordinates. -/
def cgl_f (β : ℝ) (u : ℝ^2) : ℝ^2 :=
  u - ‖u‖ ^ 2 • u - β • ‖u‖ ^ 2 • !₂[-u 1, u 0]

/-- Unit diffusion in both real components. -/
def cgl_D : ℝ^2 →ₗ[ℝ] ℝ^2 := LinearMap.id

namespace CGL

theorem reaction (β : ℝ) : cgl_f β = fun u ↦
    u - ‖u‖ ^ 2 • u - β • ‖u‖ ^ 2 • angularDirection u := by
  ext1 u
  rw [angularDirection_apply]
  rfl

theorem parabolic (β : ℝ) : IsSmoothParabolic (cgl_f β) cgl_D := by
  refine ⟨?_, ?_, inferInstance⟩
  case refine_2 =>
    rw [cgl_D, LinearMap.baseChange_id, ← Module.End.one_eq_id, spectrum.one_eq]
    simp
  rw [reaction]
  have h : ContDiff ℝ ∞ (fun u : ℝ^2 ↦ ‖u‖ ^ 2) := contDiff_id.norm_sq ℝ
  exact (contDiff_id.sub (h.smul contDiff_id)).sub
    ((h.smul angularDirection.contDiff).const_smul β)

theorem linearization (β : ℝ) (u v : ℝ^2) :
    fderiv ℝ (cgl_f β) u v =
      v - (‖u‖ ^ 2 • v + (2 * ⟪u, v⟫) • u) -
        β • (‖u‖ ^ 2 • angularDirection v + (2 * ⟪u, v⟫) • angularDirection u) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) u
  have h' := (h.sub (h.norm_sq.smul h)).sub
    ((h.norm_sq.smul angularDirection.hasFDerivAt).const_smul β)
  rw [reaction]
  simpa [two_mul] using! DFunLike.congr_fun h'.fderiv v

/-- Unit vectors in the radial and tangential directions in the state plane. -/
def radial (θ : ℝ) : ℝ^2 := !₂[Real.cos θ, Real.sin θ]

def tangent (θ : ℝ) : ℝ^2 := angularDirection (radial θ)

@[simp] theorem turn_tangent (θ : ℝ) : angularDirection (tangent θ) = -radial θ := by
  ext i
  fin_cases i <;> simp [tangent, angularDirection_apply]

@[simp] theorem radial_norm (θ : ℝ) : ‖radial θ‖ = 1 := by
  simpa [polarPoint, radial] using norm_polarPoint 1 θ

@[simp] theorem tangent_norm (θ : ℝ) : ‖tangent θ‖ = 1 := by
  change ‖rotate _ (radial θ)‖ = _
  rw [norm_rotate, radial_norm]

@[simp] theorem radial_tangent (θ : ℝ) : ⟪radial θ, tangent θ⟫ = 0 := by
  simp [tangent, angularDirection_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, mul_comm]

theorem radial_smooth : ContDiff ℝ ∞ radial := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> simp [radial] <;> fun_prop

theorem radial_periodic : Periodic radial (2 * Real.pi) := by
  intro θ
  simp [radial]

theorem radial_deriv (θ : ℝ) : HasDerivAt radial (tangent θ) θ := by
  have he : radial = fun s ↦ rotate s !₂[1, 0] := by
    ext s i
    fin_cases i <;> simp [radial]
  rw [show tangent θ = angularDirection (radial θ) from rfl, he, angularDirection_apply]
  exact hasDerivAt_rotate θ _

theorem tangent_deriv (θ : ℝ) : HasDerivAt tangent (-radial θ) θ := by
  rw [← turn_tangent]
  exact angularDirection.hasFDerivAt.comp_hasDerivAt θ (radial_deriv θ)

/-- The plane wave and its temporal frequency before wavenumber selection. -/
def wave (K θ : ℝ) : ℝ^2 := Real.sqrt (1 - K ^ 2) • radial θ

def frequency (β K : ℝ) : ℝ := β * (1 - K ^ 2)

theorem wave_smooth (K : ℝ) : ContDiff ℝ ∞ (wave K) :=
  radial_smooth.const_smul (Real.sqrt (1 - K ^ 2))

theorem wave_periodic (K : ℝ) : Periodic (wave K) (2 * Real.pi) := by
  intro θ
  simp only [wave, radial_periodic θ]

theorem wave_deriv (K θ : ℝ) :
    deriv (wave K) θ = Real.sqrt (1 - K ^ 2) • tangent θ :=
  ((radial_deriv θ).const_smul (Real.sqrt (1 - K ^ 2))).deriv

theorem wave_second (K θ : ℝ) : iteratedDeriv 2 (wave K) θ = -wave K θ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (wave_deriv K)]
  simpa [wave] using! ((tangent_deriv θ).const_smul (Real.sqrt (1 - K ^ 2))).deriv

theorem wave_norm_sq {K : ℝ} (hK : K ^ 2 ≤ 1) (θ : ℝ) :
    ‖wave K θ‖ ^ 2 = 1 - K ^ 2 := by
  rw [wave, norm_smul, radial_norm, mul_one, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (sub_nonneg.mpr hK)]

theorem wave_ode (β : ℝ) {K : ℝ} (hK : K ^ 2 ≤ 1) (θ : ℝ) :
    K ^ 2 • cgl_D (iteratedDeriv 2 (wave K) θ) + frequency β K • deriv (wave K) θ +
      cgl_f β (wave K θ) = 0 := by
  rw [wave_second, wave_deriv, reaction]
  simp only [wave_norm_sq hK]
  simp only [cgl_D, LinearMap.id_apply, frequency, wave, map_smul, tangent]
  module

end CGL
end SpiralWave
