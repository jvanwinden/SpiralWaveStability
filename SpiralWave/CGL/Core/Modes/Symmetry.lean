/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Modes.Reduction

/-! # Reconstruction of core symmetries from the three lowest modes -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core
open Complex Cylinder Function LogRadius
open scoped ContDiff RealInnerProductSpace TensorProduct

def symmetryX (F : ℝ → ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  if n = 1 ∨ n = -1 then ↑(deriv F (Real.exp t)) else 0

def symmetryY (F Φ : ℝ → ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  if n = 0 then ↑(amp F t)
  else if n = 1 ∨ n = -1 then
    ↑(amp F t) * (↑(deriv Φ (Real.exp t)) + I * n / ↑(Real.exp t))
  else 0

private def field (U : ℝ^2 → ℝ^2) (c : ℤ → ℂ) (x : ℝ^2) :=
  c 0 • realToComplex (aderiv U x) +
  (c 1 + c (-1)) • realToComplex (fderiv ℝ U x !₂[1, 0]) +
  ((c 1 - c (-1)) * I) • realToComplex (fderiv ℝ U x !₂[0, 1])

private theorem field_mem (U : ℝ^2 → ℝ^2) (c : ℤ → ℂ) :
    field U c ∈ coreSymmetrySubspace U := by
  let S := coreSymmetrySubspace U
  have ha : (fun x ↦ realToComplex (aderiv U x)) ∈ S :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hx : (fun x ↦ realToComplex (fderiv ℝ U x !₂[1, 0])) ∈ S :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hy : (fun x ↦ realToComplex (fderiv ℝ U x !₂[0, 1])) ∈ S :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  exact S.add_mem (S.add_mem (S.smul_mem (c 0) ha) (S.smul_mem (c 1 + c (-1)) hx))
    (S.smul_mem ((c 1 - c (-1)) * I) hy)

private theorem field_continuous {U : ℝ^2 → ℝ^2} (hu : ContDiff ℝ ∞ U) (c : ℤ → ℂ) :
    Continuous (field U c) := by
  have hd := hu.continuous_fderiv (by simp)
  have ha : Continuous (aderiv U) := by
    simpa only [angularDirection_apply] using! hd.clm_apply angularDirection.continuous
  unfold field
  fun_prop

variable {β K : ℝ} {F Φ : ℝ → ℝ}

private theorem field_polar (h : IsRadialProfile β K F Φ) (c : ℤ → ℂ)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    let U := profile F Φ
    let x := polarPoint r θ
    let a := Φ r + θ
    let A := F r • tangent a
    let B := F r • deriv Φ r • tangent a + deriv F r • radial a
    field U c x = c 0 • realToComplex A +
      (c 1 + c (-1)) • realToComplex (Real.cos θ • B - (Real.sin θ / r) • A) +
      ((c 1 - c (-1)) * I) • realToComplex (Real.sin θ • B + (Real.cos θ / r) • A) := by
  let x := polarPoint r θ
  have hx : !₂[(1 : ℝ), 0] =
      Real.cos θ • polarPoint 1 θ - (Real.sin θ / r) • angularDirection x := by
    ext i
    fin_cases i <;> simp [x, angularDirection_apply, polarPoint] <;> field_simp
    · nlinarith [Real.cos_sq_add_sin_sq θ]
    · ring
  have hy : !₂[(0 : ℝ), 1] =
      Real.sin θ • polarPoint 1 θ + (Real.cos θ / r) • angularDirection x := by
    ext i
    fin_cases i <;> simp [x, angularDirection_apply, polarPoint] <;> field_simp
    · ring
    · nlinarith [Real.cos_sq_add_sin_sq θ]
  have ha : fderiv ℝ (profile F Φ) x (angularDirection x) = F r • tangent (Φ r + θ) :=
    by rw [angularDirection_apply]; exact h.aderiv_polar hr.le θ
  have hb : fderiv ℝ (profile F Φ) x (polarPoint 1 θ) =
      F r • deriv Φ r • tangent (Φ r + θ) + deriv F r • radial (Φ r + θ) := by
    rw [← h.radius_deriv hr θ]
    exact ((h.smooth.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_polar_radius r θ)).deriv.symm
  dsimp only
  rw [field, h.aderiv_polar hr.le, hx, hy]
  dsimp only [x] at ha hb ⊢
  simp only [map_sub, map_add, map_smul, ha, hb]

private theorem field_components (h : IsRadialProfile β K F Φ) (c : ℤ → ℂ) (t θ : ℝ) :
    let G := field (profile F Φ) c
    radialComponent Φ G t θ =
      c 0 * symmetryX F 0 t + c 1 * symmetryX F 1 t * circleHarmonic 1 θ +
        c (-1) * symmetryX F (-1) t * circleHarmonic (-1) θ ∧
    tangentComponent Φ G t θ =
      c 0 * symmetryY F Φ 0 t + c 1 * symmetryY F Φ 1 t * circleHarmonic 1 θ +
        c (-1) * symmetryY F Φ (-1) t * circleHarmonic (-1) θ := by
  have ht (a : ℝ) : ⟪tangent a, radial a⟫ = 0 :=
    (real_inner_comm _ _).trans (radial_tangent _)
  simp only [radialComponent, tangentComponent, field_polar h c (Real.exp_pos t) θ,
    map_add, map_smul, smul_eq_mul, component_real, inner_sub_right, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, radial_norm, tangent_norm, radial_tangent, ht,
    circleHarmonic_one, circleHarmonic_neg_one]
  norm_num [ht, symmetryX, symmetryY, amp, component_smul]
  constructor
  · ring
  ring_nf
  rw [I_sq]
  ring

private theorem eq_of_polar {u v : ℝ^2 → ComplexState (ℝ^2)} (hu : Continuous u) (hv : Continuous v)
    (he : ∀ t θ, u (polarPoint (Real.exp t) θ) = v (polarPoint (Real.exp t) θ)) : u = v := by
  funext x
  obtain ⟨r, hr, θ, rfl⟩ := exists_polarPoint x
  have hp (s : ℝ) (hs : 0 < s) : u (polarPoint s θ) = v (polarPoint s θ) := by
    simpa only [Real.exp_log hs] using he (Real.log s) θ
  rcases hr.eq_or_lt with rfl | hr
  · have hc : Continuous (fun s ↦ polarPoint s θ) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_polar_radius s θ).continuousAt
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hu.comp hc).continuousWithinAt (x := 0) (s := Set.Ioi 0))
      ((hv.comp hc).continuousWithinAt (x := 0) (s := Set.Ioi 0))
      (by filter_upwards [self_mem_nhdsWithin] with s hs using hp s hs)
  exact hp _ hr

private theorem eq_symmetry_of_modes {v : ℝ^2 → ComplexState (ℝ^2)}
    (h : IsRadialProfile β K F Φ) (hv : ContDiff ℝ 2 v) (c : ℤ → ℂ)
    (hx : ∀ n, mode n (radialComponent Φ v) = c n • symmetryX F n)
    (hy : ∀ n, mode n (tangentComponent Φ v) = c n • symmetryY F Φ n) :
    v = field (profile F Φ) c := by
  apply eq_of_polar hv.continuous (field_continuous h.smooth c)
  intro t θ
  obtain ⟨hr, ht⟩ := components_smooth h.phase hv
  obtain ⟨hp, hq⟩ := components_periodic Φ v t
  have h₁ := eq_three_modes (f := slice hr.continuous t) hp (by
    intro n _ hn hn'
    rw [← mode_eq, hx]
    simp [symmetryX, hn, hn']) θ
  have h₂ := eq_three_modes (f := slice ht.continuous t) hq (by
    intro n h₀ hn hn'
    rw [← mode_eq, hy]
    simp [symmetryY, h₀, hn, hn']) θ
  simp only [← mode_eq, hx, hy, Pi.smul_apply, smul_eq_mul] at h₁ h₂
  have hR : radialComponent Φ v t θ = radialComponent Φ (field (profile F Φ) c) t θ :=
    h₁.trans (field_components h c t θ).1.symm
  have hT : tangentComponent Φ v t θ = tangentComponent Φ (field (profile F Φ) c) t θ :=
    h₂.trans (field_components h c t θ).2.symm
  unfold radialComponent at hR
  unfold tangentComponent at hT
  rw [frame_expansion (Φ (Real.exp t) + θ) (v _), hR, hT]
  exact (frame_expansion _ _).symm

theorem symmetry_of_modes {v : ℝ^2 → ComplexState (ℝ^2)}
    (h : IsRadialProfile β K F Φ) (hv : ContDiff ℝ 2 v) (c : ℤ → ℂ)
    (hx : ∀ n, mode n (radialComponent Φ v) = c n • symmetryX F n)
    (hy : ∀ n, mode n (tangentComponent Φ v) = c n • symmetryY F Φ n) :
    v ∈ coreSymmetrySubspace (profile F Φ) := by
  rw [eq_symmetry_of_modes h hv c hx hy]
  exact field_mem _ _

theorem zero_of_modes {v : ℝ^2 → ComplexState (ℝ^2)}
    (h : IsRadialProfile β K F Φ) (hv : ContDiff ℝ 2 v)
    (hz : ∀ n, mode n (radialComponent Φ v) = 0 ∧ mode n (tangentComponent Φ v) = 0) :
    v = 0 := by
  rw [eq_symmetry_of_modes h hv (fun _ ↦ 0)
    (fun n ↦ by rw [(hz n).1, zero_smul]) (fun n ↦ by rw [(hz n).2, zero_smul])]
  funext x
  simp [field]

end SpiralWave.CGL.Core
