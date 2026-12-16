/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Limit.Coefficients
public import SpiralWave.CGL.Core.Translation.SignedBounds
public import SpiralWave.CGL.Core.Translation.Transpose
public import SpiralWave.CGL.Core.Translation.Vortex.Classification
public import SpiralWave.General.Dynamics.LinearLimit

/-! # Compactness of the normalized translation modes -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate
open Filter Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {k : ℝ → ℝ} {F Φ : ℝ → ℝ → ℝ}
  (h : ∀ᶠ β in 𝓝 0, IsRadialProfile β (k β) (F β) (Φ β))
  {b : ι → ℝ} (hb : Tendsto b l (𝓝 0))

structure SignedSolution (side : Side) (β K : ℝ) (F Φ : ℝ → ℝ) (ν : ℂ) (X : ℝ → State) : Prop where
  equation : Solution side β K F Φ ν X 0
  nonneg : 0 ≤ ν.re
  signs : Signs side β F X

variable {side : Side} {ν : ι → ℂ} {X : ι → ℝ → State}

private theorem position_bound {β K : ℝ} {F Φ : ℝ → ℝ} {ν : ℂ} {X : ℝ → State}
    (m : SignedSolution side β K F Φ ν X) (h : IsRadialProfile β K F Φ)
    (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 12) (t : ℝ) (ht : t ≤ -50 ∨ 200 ≤ t) :
    ‖(X t).1‖ ^ 2 ≤ 96 * ‖(X (-50)).1‖ ^ 2 + 40 * |flux 1 (X 200)| := by
  rcases ht with ht | ht
  · have hβ : |β| ≤ 1 := by linarith
    have hu := pow_le_pow_left₀ (norm_nonneg _) (shear_lower side hβ (X t).1) 2
    have hv := pow_le_pow_left₀ (norm_nonneg _) (shear_bound side hβ (X (-50)).1) 2
    have he := m.signs.left_bound m.equation h hs ht
    simp only [interior, frame] at he
    linarith only [hu, hv, he, mass_lower (shear side β (X t).1),
      mass_upper (shear side β (X (-50)).1), abs_nonneg (flux 1 (X 200))]
  have he := m.signs.right_bound m.equation h hb hs m.nonneg ht
  have hm : flux 1 (X 200) ≤ flux 1 (X t) := m.equation.right_mono h hb hs m.nonneg le_rfl ht ht
  linarith only [mass_lower (X t).1, he, hm, sq_nonneg ‖(X (-50)).1‖, neg_le_abs (flux 1 (X 200))]

theorem local_pointwise {x : ℝ → State} (hc : TendstoLocallyUniformly X x l) (t : ℝ) :
    Tendsto (fun i ↦ X i t) l (𝓝 (x t)) :=
  hc.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)

theorem uniform_position_bound {x : ℝ → State} (hx : Continuous (fun t ↦ (x t).1))
    (hc : TendstoLocallyUniformly X x l)
    (hm : ∀ᶠ i in l, IsRadialProfile (b i) (k (b i)) (F (b i)) (Φ (b i)) ∧
      0 < |b i| ∧ |b i| ≤ 1 / 10 ^ 12 ∧
      SignedSolution side (b i) (k (b i)) (F (b i)) (Φ (b i)) (ν i) (X i)) :
    ∃ B > (0 : ℝ), ∀ᶠ i in l, ∀ t, ‖(X i t).1‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-50 : ℝ)) (b := 200)).bddAbove_image
    hx.norm.continuousOn
  let C := 96 * ‖(x (-50)).1‖ ^ 2 + 40 * |flux 1 (x 200)|
  have he : Tendsto (fun i ↦ 96 * ‖(X i (-50)).1‖ ^ 2 + 40 * |flux 1 (X i 200)|) l (𝓝 C) :=
    (((local_pointwise hc (-50)).fst_nhds.norm.pow 2).const_mul 96).add
      ((((flux_continuous 1).tendsto _).comp (local_pointwise hc 200)).abs.const_mul 40)
  have hu := Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hc (Icc (-50) 200) isCompact_Icc)
    1 zero_lt_one
  refine ⟨max (|B| + 1) (C + 2), lt_max_of_lt_left (by positivity), ?_⟩
  filter_upwards [hm, hu, he.eventually (gt_mem_nhds (lt_add_one C))] with i hi hu' hc'
  intro t
  by_cases ht : t ∈ Icc (-50 : ℝ) 200
  · have hh := hu' t ht
    rw [dist_comm, dist_eq_norm] at hh
    apply le_max_of_le_left
    have hl := norm_fst_le (X i t - x t)
    rw [Prod.fst_sub] at hl
    linarith only [norm_sub_norm_le (X i t).1 (x t).1, hl, hh, hB (mem_image_of_mem _ ht), le_abs_self B]
  have hv : t ≤ -50 ∨ 200 ≤ t := by simp at ht; grind
  have hh := position_bound hi.2.2.2 hi.1 hi.2.1 hi.2.2.1 t hv
  exact le_max_of_le_right (by linarith only [hh, hc', sq_nonneg (‖(X i t).1‖ - 1 / 2)])

include h hb

theorem limit_classification [l.NeBot] {μ : ℂ} {v : State}
    (hν : Tendsto ν l (𝓝 μ)) (hi : Tendsto (fun i ↦ X i 0) l (𝓝 v))
    (hm : ∀ᶠ i in l, 0 < |b i| ∧ |b i| ≤ 1 / 10 ^ 12 ∧ ‖X i 0‖ = 1 ∧
      SignedSolution side (b i) (k (b i)) (F (b i)) (Φ (b i)) (ν i) (X i)) :
    μ = 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ TendstoLocallyUniformly (fun i ↦ c • X i)
      (Vortex.direction side (F 0)) l := by
  have hh := h.self_of_nhds
  let x := LinearODE.flow (matrix_continuous hh side μ) v
  have hx : Solution side 0 (k 0) (F 0) (Φ 0) μ x 0 := solution_flow hh _ _ _
  have he : x 0 = v := LinearODE.flow_zero _ _
  have hc : TendstoLocallyUniformly X x l := by
    refine LinearODE.tendsto_trajectory
      (A := fun i ↦ matrix side (b i) (k (b i)) (F (b i)) (Φ (b i)) (ν i))
      (matrix_continuous hh side μ)
      (matrix_limit h hb hν side) hx.homogeneous ?_ (by rwa [he])
    exact hm.mono fun _ hi ↦ hi.2.2.2.equation.homogeneous
  have hp : 0 ≤ μ.re := ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hν)
    (hm.mono fun _ hi ↦ hi.2.2.2.nonneg)
  have hn : ‖x 0‖ = 1 := by
    rw [he]
    exact tendsto_nhds_unique_of_eventuallyEq hi.norm tendsto_const_nhds
      (hm.mono fun _ h' ↦ h'.2.2.1)
  obtain ⟨B, _, hB⟩ := uniform_position_bound hx.continuous.fst hc
    ((hb.eventually h).and (hm.mono fun _ hi ↦ ⟨hi.1, hi.2.1, hi.2.2.2⟩))
  have hu (t : ℝ) : ‖(x t).1‖ ≤ B :=
    le_of_tendsto (local_pointwise hc t).fst_nhds.norm (hB.mono fun _ hi ↦ hi t)
  obtain ⟨hz, d, hd, hx'⟩ := Vortex.classification hh hx hp hu hn
  refine ⟨hz, d⁻¹, inv_ne_zero hd, ?_⟩
  have hw : TendstoLocallyUniformly (fun i ↦ d⁻¹ • X i) (d⁻¹ • x) l :=
    (uniformContinuous_const_smul d⁻¹).comp_tendstoLocallyUniformly hc
  rwa [hx', inv_smul_smul₀ hd] at hw

end SpiralWave.CGL.Core.Translation
