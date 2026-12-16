/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Modes.Conjugate
public import SpiralWave.CGL.Core.Modes.Higher
public import SpiralWave.CGL.Core.Rotation.Stability
public import SpiralWave.CGL.Core.Translation.Stability

/-! # Core stability by classification of the angular modes -/

@[expose] public noncomputable section

namespace SpiralWave.CGL
open SpiralWave.CGL.Core

theorem IsRadialProfile.stable_core_of_translation {β K : ℝ} {F Φ : ℝ → ℝ}
    (h : IsRadialProfile β K F Φ) (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 300)
    (ht : StableMode β F Φ (|β * K| / 4) 1) :
    IsStableCore (cgl_f β) cgl_D (frequency β K) (profile F Φ) := by
  refine stable_core_of_modes h (div_pos (abs_pos.mpr
    (h.outgoing (abs_pos.mp hb)).ne) (by norm_num : (0 : ℝ) < 4)) fun n ↦ ?_
  by_cases hn : n = 0
  · subst n
    exact stable_rotation h hb hs
  by_cases hp : n = 1
  · exact hp.symm ▸ ht
  by_cases hm : n = -1
  · exact hm.symm ▸ stable_negative_one ht
  apply stable_higher h (hs.trans (by gcongr <;> norm_num)) hb
  have he : (2 : ℤ) ≤ |n| := by rw [le_abs]; omega
  exact_mod_cast he

open Filter
open scoped Topology

theorem eventually_stable_core {k : ℝ → ℝ} {F Φ : ℝ → ℝ → ℝ}
    (h : ∀ᶠ β in 𝓝 0, IsRadialProfile β (k β) (F β) (Φ β)) :
    ∀ᶠ β in 𝓝[≠] 0, IsStableCore (cgl_f β) cgl_D (frequency β (k β)) (profile (F β) (Φ β)) := by
  have hs : ∀ᶠ β : ℝ in 𝓝 0, |β| < 1 / 10 ^ 300 :=
    continuous_abs.continuousAt.eventually_lt_const (by norm_num)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, Translation.eventual_stability h,
    hs.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with β hβ ht hb hn
  exact hβ.stable_core_of_translation (abs_pos.mpr hn) hb.le ht

end SpiralWave.CGL
