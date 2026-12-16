/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.FarField.Spectrum

/-! # Outgoing stability of the CGL wave train -/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Complex Filter Function
open scoped ContDiff TensorProduct Topology

variable {β K : ℝ}

private theorem corrector_equation (hK : K ^ 2 < 1) (β : ℝ)
    {c : ℝ} (hc : c * (1 - K ^ 2) = K) (θ : ℝ) :
    K ^ 2 • iteratedDeriv 2 (c • wave K) θ + frequency β K • deriv (c • wave K) θ +
        fderiv ℝ (cgl_f β) (wave K θ) ((c • wave K) θ) =
      (2 * K) • iteratedDeriv 2 (wave K) θ + (-2 * β * K) • deriv (wave K) θ := by
  rw [iteratedDeriv_const_smul ((wave_smooth K).contDiffAt.of_le (by simp)),
    deriv_const_smul_field, Pi.smul_apply, map_smul, wave_second, wave_deriv]
  calc
    _ = (2 * (c * (1 - K ^ 2))) • (-wave K θ) +
        (-2 * β * (c * (1 - K ^ 2))) • (Real.sqrt (1 - K ^ 2) • tangent θ) := by
      have h := linearization_radial β (Real.sqrt (1 - K ^ 2)) θ
      rw [Real.sq_sqrt (sub_nonneg.mpr hK.le)] at h
      simp only [wave, map_smul, h, frequency]
      module
    _ = _ := by rw [hc]

/-- At the origin of Bloch space the radial corrector `K w / (1 - K²)`
gives group velocity `-2 β K`. -/
theorem wave_corrector (hK : K ^ 2 < 1) (β : ℝ) :
    IsBlochResolventSolution (cgl_f β) cgl_D K (frequency β K) (wave K) 0 0 0
      (fun θ ↦ realToComplex (((K / (1 - K ^ 2)) • wave K) θ))
      (fun θ ↦ 1 ⊗ₜ[ℝ] ((2 * K) • cgl_D (iteratedDeriv 2 (wave K) θ) +
        (-2 * β * K) • deriv (wave K) θ)) := by
  let c := K / (1 - K ^ 2)
  have hc : c * (1 - K ^ 2) = K := div_mul_cancel₀ _ (sub_pos.mpr hK).ne'
  have hw : ContDiff ℝ ∞ (c • wave K) := (wave_smooth K).const_smul c
  refine ⟨realToComplex.contDiff.comp (hw.of_le (by simp)), ?_, ?_⟩
  · intro θ
    simp only [Pi.smul_apply, wave_periodic K θ]
  intro θ
  rw [iteratedDeriv_realToComplex hw, deriv_realToComplex (hw.differentiable (by simp) θ)]
  simp only [cgl_D, LinearMap.baseChange_id, LinearMap.id_apply, ofReal_zero, mul_zero,
    zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, zero_smul, sub_zero]
  have h := congrArg realToComplex (corrector_equation hK β hc θ)
  rw [map_add, map_add, map_smul, map_smul] at h
  exact h

theorem stable_wave (hs : 4 * (1 + β ^ 2) * K ^ 2 < 1 - K ^ 2) (hout : β * K < 0) :
    IsStableOutgoingWaveTrain (cgl_f β) cgl_D K (frequency β K) (wave K) := by
  have ha : K ^ 2 < 1 := sub_pos.mp (lt_of_le_of_lt (by positivity) hs)
  have hk : K ≠ 0 := right_ne_zero_of_mul hout.ne
  refine ⟨hk, wave_smooth K, wave_periodic K, wave_ode β ha.le,
    ⟨1 / 2, by norm_num, ?_⟩, ⟨-2 * β * K, by linarith, _, wave_corrector ha β⟩⟩
  intro ξ ζ μ v u hξ hμ h
  exact wave_spectrum hk hs hξ hμ h

theorem eventually_stable_wave {k : ℝ → ℝ} (hk : ContinuousAt k 0) (hk₀ : k 0 = 0)
    (hout : ∀ᶠ β in 𝓝[≠] 0, β * k β < 0) :
    ∀ᶠ β in 𝓝[≠] 0,
      IsStableOutgoingWaveTrain (cgl_f β) cgl_D (k β) (frequency β (k β)) (wave (k β)) := by
  have hs : ∀ᶠ β in 𝓝 0, 4 * (1 + β ^ 2) * k β ^ 2 < 1 - k β ^ 2 := by
    apply ContinuousAt.eventually_lt <;> first | fun_prop | norm_num [hk₀]
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds, hout] with β hβ ho
  exact stable_wave hβ ho

end SpiralWave.CGL
