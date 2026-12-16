/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Signs

/-! # A nonzero transpose solution with both flux signs -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open Complex
open scoped ComplexConjugate
open Filter
open scoped Topology

private def wedge (z x : Pair) : ℂ := z.1 * conj x.2 - z.2 * conj x.1

private theorem wedge_zero {z x : Pair} (hx : x ≠ 0) (hw : wedge z x = 0) :
    ∃ c : ℂ, z.1 = c * conj x.1 ∧ z.2 = c * conj x.2 := by
  have he := sub_eq_zero.mp hw
  by_cases hh : x.2 = 0
  · have hn : conj x.1 ≠ 0 := (map_ne_zero _).2 (fun h ↦ hx (Prod.ext h hh))
    rw [hh, map_zero, mul_zero] at he
    exact ⟨z.1 / conj x.1, (div_mul_cancel₀ _ hn).symm, by
      rw [hh, map_zero, mul_zero]; exact (mul_eq_zero.mp he.symm).resolve_right hn⟩
  have hn := (map_ne_zero (starRingEnd ℂ)).2 hh
  exact ⟨z.2 / conj x.2, by rw [div_mul_eq_mul_div, eq_div_iff hn, he],
    (div_mul_cancel₀ _ hn).symm⟩

private theorem transfer {Z X : State} (hx : X.1 ≠ 0) (hb : bracket Z X = 0)
    (hw : wedge Z.1 X.1 = 0) (r : ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ flux 1 Z + r * mass Z.1 = a * (flux 1 X + r * mass X.1) := by
  obtain ⟨c, hc, hd⟩ := wedge_zero hx hw
  have he : herm Z.1 Z.2 = ↑(‖c‖ ^ 2) * herm X.1 X.2 := by
    rw [ofReal_pow, ← conj_mul']
    simp only [herm, hc, hd, map_mul, starRingEnd_self_apply]
    simp only [bracket, dot, hc, hd] at hb
    linear_combination -conj c * hb
  have hm : mass Z.1 = ‖c‖ ^ 2 * mass X.1 := by
    simp only [mass, hc, hd, norm_mul, norm_conj]
    ring
  refine ⟨_, sq_nonneg ‖c‖, ?_⟩
  rw [flux, flux, one_mul, one_mul, he, re_ofReal_mul, hm]
  ring

private def constraints (L : State →ₗ[ℂ] ℝ → State) (X : ℝ → State) (β N : ℝ) :
    State →ₗ[ℂ] ℂ × Pair where
  toFun z := (bracket z (X 0), wedge (L z N).1 (X N).1,
    wedge (shear .transpose β (L z (-N)).1) (shear .primal β (X (-N)).1))
  map_add' x y := by
    ext1
    · simp only [bracket, dot, Prod.fst_add, Prod.snd_add]
      ring
    ext1 <;> simp only [wedge, shear, map_add, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c x := by
    ext1
    · simp only [bracket, dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      ring
    ext1 <;> simp only [wedge, shear, map_smul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, RingHom.id_apply] <;> ring

private theorem unit_kernel (A : State →ₗ[ℂ] ℂ × Pair) : ∃ z, ‖z‖ = 1 ∧ A z = 0 := by
  have he : A.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp [State, Pair, Module.finrank_prod])
  obtain ⟨z, hz, hn⟩ := (Submodule.ne_bot_iff _).mp he
  refine ⟨(‖z‖ : ℂ)⁻¹ • z, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  rw [map_smul, LinearMap.mem_ker.mp hz, smul_zero]

variable {β K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile β K F Φ)
  (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 12)
include h hb hs

private theorem finite_transpose (N : ℝ) (hN : 200 ≤ N) :
    let L := LinearODE.flow (matrix_continuous h .transpose 0)
    ∃ z, ‖z‖ = 1 ∧ 0 ≤ leftFlux (interior .transpose β F (L z)) (-N) ∧ flux 1 (L z N) ≤ 0 := by
  intro L
  let T := translation β F Φ
  have hm := translation_solution h
  have ht := hm.signs h hb hs le_rfl (translation_admissible h hb (by linarith))
  obtain ⟨z, hz, hc⟩ := unit_kernel (constraints L T β N)
  have he : bracket z (T 0) = 0 := congrArg Prod.fst hc
  have hw : wedge (L z N).1 (T N).1 = 0 := congrArg (fun x ↦ x.2.1) hc
  have hw' : wedge (interior .transpose β F (L z) (-N)).1 (interior .primal β F T (-N)).1 = 0 :=
    congrArg (fun x ↦ x.2.2) hc
  have ha (t : ℝ) : bracket (L z t) (T t) = 0 := by
    rw [bracket_constant (solution_flow h .transpose 0 z) hm t 0]
    simpa only [LinearODE.flow_zero] using he
  have hp (t : ℝ) : (T t).1 ≠ 0 := fun he ↦ translation_phase_ne h t (congrArg Prod.snd he)
  refine ⟨z, hz, ?_, ?_⟩
  · have hl : (interior .primal β F T (-N)).1 ≠ 0 := by
      intro hu
      have hh := congrArg (shear .primal (-β)) hu
      change shear .primal (-β) (shear .primal β (T (-N)).1) = _ at hh
      rw [shear_inverse] at hh
      apply hp (-N)
      rw [hh]
      simp [shear]
    have hu : bracket (interior .transpose β F (L z) (-N)) (interior .primal β F T (-N)) = 0 :=
      (frame_bracket _ _ _ _).trans (ha _)
    obtain ⟨a, ha', he'⟩ := transfer hl hu hw' (10 ^ 7 * Real.exp (-N) ^ 2)
    exact (mul_nonneg ha' (ht.left (-N) (by linarith))).trans_eq he'.symm
  obtain ⟨a, ha', he'⟩ := transfer (hp N) (ha N) hw 0
  rw [zero_mul, add_zero, zero_mul, add_zero] at he'
  rw [he']
  exact mul_nonpos_of_nonneg_of_nonpos ha' (ht.right _ hN)

omit h hb hs in
theorem flux_continuous (ζ : ℂ) : Continuous (flux ζ) := by
  unfold flux herm
  fun_prop

omit h hb hs in
theorem leftFlux_continuous (side : Side) (t : ℝ) :
    Continuous (fun x : ℝ × ℝ × State ↦
      flux 1 (frame side x.1 x.2.1 x.2.2) + 10 ^ 7 * Real.exp t ^ 2 *
        mass (frame side x.1 x.2.1 x.2.2).1) := by
  have he : Continuous (fun x : ℝ × ℝ × State ↦ frame side x.1 x.2.1 x.2.2) := by
    cases side <;> simp only [frame, shear] <;> fun_prop
  exact ((flux_continuous _).comp he).add (continuous_const.mul
    ((show Continuous mass by unfold mass; fun_prop).comp he.fst))

theorem transpose_exists :
    ∃ Z : ℝ → State, ‖Z 0‖ = 1 ∧ Solution .transpose β K F Φ 0 Z 0 ∧ Signs .transpose β F Z := by
  let L := LinearODE.flow (matrix_continuous h .transpose 0)
  choose z hz hl hr using fun n : ℕ ↦ finite_transpose h hb hs (n + 200) (by linarith)
  obtain ⟨v, hv, φ, hφ, hc⟩ := (isCompact_sphere (0 : State) 1).tendsto_subseq
    (x := z) (fun n ↦ by simpa [Metric.mem_sphere] using hz n)
  have he (t : ℝ) : Tendsto (fun n ↦ L (z (φ n)) t) atTop (𝓝 (L v t)) := by
    have hu : Continuous (fun x ↦ L x t) :=
      ((LinearMap.proj (φ := fun _ : ℝ ↦ State) t).comp L).continuous_of_finiteDimensional
    exact (hu.tendsto _).comp hc
  have hn : Tendsto (fun n ↦ (φ n : ℝ) + 200) atTop atTop :=
    tendsto_atTop_mono (f := fun n ↦ (φ n : ℝ)) (fun n ↦ by linarith)
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  refine ⟨L v, ?_, solution_flow h _ _ _, ?_, ?_⟩
  · simpa [Metric.mem_sphere, L] using hv
  · intro t ht
    have hh := ((leftFlux_continuous .transpose t).tendsto
      (β, slope β F t, L v t)).comp (tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (he t)))
    apply ge_of_tendsto hh
    filter_upwards [hn.eventually (eventually_ge_atTop (-t))] with n hu
    have ha : -((φ n : ℝ) + 200) ≤ t := neg_le.mp hu
    exact (hl (φ n)).trans ((solution_flow h .transpose 0 (z (φ n))).left_mono h hs le_rfl
      (ha.trans ht) ht ha)
  intro t ht
  apply le_of_tendsto (((flux_continuous 1).tendsto _).comp (he t))
  filter_upwards [hn.eventually (eventually_ge_atTop t)] with n hu
  exact ((solution_flow h .transpose 0 (z (φ n))).right_mono h hb hs le_rfl ht (ht.trans hu)
    hu).trans (hr (φ n))

end SpiralWave.CGL.Core.Translation
