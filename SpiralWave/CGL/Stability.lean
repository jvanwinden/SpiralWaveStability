/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Continuation
public import SpiralWave.CGL.Core.Stability
public import SpiralWave.CGL.FarField.WaveTrain

/-! # Spectral stability of degree-one CGL spirals -/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open Filter
open scoped Topology

theorem spiral_satisfies_hypotheses {k : ℝ → ℝ} {F Φ : ℝ → ℝ → ℝ}
    (h : ∀ᶠ β in 𝓝 0, IsRadialProfile β (k β) (F β) (Φ β)) :
    ∀ᶠ β in 𝓝[≠] 0,
      IsSmoothParabolic (cgl_f β) cgl_D ∧
      IsSmoothSpiral (cgl_f β) cgl_D (frequency β (k β)) 1 (profile (F β) (Φ β))
        (k β) (wave (k β)) ∧
      IsStableOutgoingWaveTrain (cgl_f β) cgl_D (k β) (frequency β (k β)) (wave (k β)) ∧
      IsStableCore (cgl_f β) cgl_D (frequency β (k β)) (profile (F β) (Φ β)) := by
  obtain ⟨hc, hk, _⟩ := wavenumber_continuation h
  have hout : ∀ᶠ β in 𝓝[≠] 0, β * k β < 0 := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with β hβ hn
    exact hβ.outgoing hn
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, eventually_stable_wave hc hk hout,
    eventually_stable_core h] with β hβ hw hcore
  exact ⟨parabolic β, hβ.spiral, hw, hcore⟩

end SpiralWave.CGL
