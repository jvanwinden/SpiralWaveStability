/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.FarField.Modes
public import SpiralWave.CGL.FarField.Dispersion

/-! # Phase mode and semisimplicity of the CGL wave train -/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Complex Function
open scoped TensorProduct

variable {β K ξ ζ : ℝ} {μ : ℂ} {v u : ℝ → ComplexState (ℝ^2)}

private theorem homogeneous_modes (hK : K ≠ 0)
    (hs : 4 * (1 + β ^ 2) * K ^ 2 < 1 - K ^ 2)
    (hξ : |ξ| ≤ |K| / 2) (hμ : -(1 / 2) * (ξ ^ 2 + ζ ^ 2) ≤ μ.re)
    (h : IsBlochResolventSolution (cgl_f β) cgl_D K (frequency β K) (wave K) ξ ζ μ v 0)
    (n : ℤ) :
    circleMode n (radialPart h.smooth.continuous) = 0 ∧
    (circleMode n (tangentPart h.smooth.continuous) ≠ 0 →
      n = 0 ∧ ξ = 0 ∧ ζ = 0 ∧ μ = 0) := by
  have ha : 0 < 1 - K ^ 2 := lt_of_le_of_lt (by positivity) hs
  have hv := bloch_modes (sub_nonneg.mp ha.le) h continuous_zero n
  have hr : radialPart (v := 0) continuous_zero = 0 := by
    ext1 t
    change component (radial t) 0 = 0
    exact map_zero _
  have ht : tangentPart (v := 0) continuous_zero = 0 := by
    ext1 t
    change component (tangent t) 0 = 0
    exact map_zero _
  dsimp only at hv
  rw [hr, ht, map_zero, neg_zero] at hv
  have hp : ξ ^ 2 ≤ (ξ + n * K) ^ 2 := by
    by_cases hn : n = 0
    · simp [hn]
    exact sq_le_sq.mpr (hξ.trans (half_le_abs_add_int_mul hξ hn))
  have hz : ((ξ + n * K) ^ 2 + ζ ^ 2) / 2 ≤
      (shift (frequency β K) (ξ + n * K) ζ μ n).re := by
    generalize ξ + n * K = p at hp ⊢
    simp [shift, ← ofReal_pow]
    linarith
  obtain ⟨hA, hB⟩ := dispersion hs hz hv.1 hv.2
  refine ⟨hA, fun hb ↦ ?_⟩
  obtain ⟨hp0, hζ, hz0⟩ := hB hb
  rw [hp0] at hp
  have hx : ξ = 0 := by nlinarith
  rw [hx, zero_add] at hp0
  have hn : n = 0 := by exact_mod_cast (mul_eq_zero.mp hp0).resolve_right hK
  exact ⟨hn, hx, hζ, by simpa [shift, hn, hx, hζ] using hz0⟩

/-- Only the phase mode survives. At frequency zero its radial projection
vanishes, whereas the two components of a range vector are proportional. -/
theorem wave_spectrum (hK : K ≠ 0)
    (hs : 4 * (1 + β ^ 2) * K ^ 2 < 1 - K ^ 2)
    (hξ : |ξ| ≤ |K| / 2) (hμ : -(1 / 2) * (ξ ^ 2 + ζ ^ 2) ≤ μ.re)
    (h : IsBlochResolventSolution (cgl_f β) cgl_D K (frequency β K) (wave K) ξ ζ μ v 0) :
    v ∈ ℂ ∙ (fun t ↦ realToComplex (deriv (wave K) t)) ∧
      (IsBlochResolventSolution (cgl_f β) cgl_D K (frequency β K) (wave K) ξ ζ μ u v → v = 0) := by
  have ha : 0 < 1 - K ^ 2 := lt_of_le_of_lt (by positivity) hs
  have hm := homogeneous_modes hK hs hξ hμ h
  have hr := eq_zero_of_circleMode_eq_zero (radialPart_periodic h.smooth.continuous h.periodic)
    (fun n ↦ (hm n).1)
  have ht := eq_mean_of_circleMode_eq_zero (tangentPart_periodic h.smooth.continuous h.periodic)
    (fun n hn ↦ by_contra fun hb ↦ hn ((hm n).2 hb).1)
  let B := circleMode 0 (tangentPart h.smooth.continuous)
  have he (θ : ℝ) : v θ = B • realToComplex (tangent θ) := by
    have hrθ : component (radial θ) (v θ) = 0 := hr θ
    have htθ : component (tangent θ) (v θ) = B := ht θ
    simpa only [hrθ, htθ, zero_smul, zero_add] using frame_expansion θ (v θ)
  constructor
  · apply Submodule.mem_span_singleton.mpr
    refine ⟨B / (Real.sqrt (1 - K ^ 2) : ℂ), ?_⟩
    funext θ
    rw [Pi.smul_apply, he, wave_deriv]
    rw [map_smul, ← IsScalarTower.algebraMap_smul ℂ (Real.sqrt (1 - K ^ 2)),
      smul_smul]
    exact congrArg (· • realToComplex (tangent θ))
      (div_mul_cancel₀ B (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'))
  · intro hu
    suffices hB : B = 0 by
      funext θ
      rw [he, hB, zero_smul, Pi.zero_apply]
    by_contra hn
    obtain ⟨_, hx, hζ, hμ⟩ := (hm 0).2 hn
    have hmode := bloch_modes (sub_nonneg.mp ha.le) hu h.smooth.continuous 0
    dsimp only at hmode
    rw [(hm 0).1] at hmode
    simp only [shift, hx, hζ, hμ, Int.cast_zero, ofReal_zero, zero_mul,
      zero_add, add_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_zero, neg_zero] at hmode
    apply hn
    unfold B
    linear_combination hmode.2 - (β : ℂ) * hmode.1

end SpiralWave.CGL
