/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Existence

/-! # Selection of the degree-one CGL spiral -/

@[expose] public noncomputable section

namespace SpiralWave
open Filter
open scoped Topology

namespace CGL

/-- Select the wavenumber and both radial functions in one choice.
Outside the shooting interval all three are assigned zero. -/
def selected (β : ℝ) : ℝ × (ℝ → ℝ) × (ℝ → ℝ) :=
  if h : |β| ≤ 1 / 10 ^ 8 then
    let H := exists_radial_profile h
    (H.choose, H.choose_spec.choose, H.choose_spec.choose_spec.choose)
  else 0

theorem selected_profile : ∀ᶠ β in 𝓝 (0 : ℝ),
    IsRadialProfile β (selected β).1 (selected β).2.1 (selected β).2.2 := by
  have he : ∀ᶠ β in 𝓝 (0 : ℝ), |β| < 1 / 10 ^ 8 :=
    continuous_abs.continuousAt.eventually_lt_const (by norm_num)
  filter_upwards [he] with β hβ
  rw [selected, dite_eq_left hβ.le]
  exact (exists_radial_profile hβ.le).choose_spec.choose_spec.choose_spec

end CGL

-- An abbreviation keeps the height of the selection procedure out of the
-- unfolding hint for cgl_ω₀, which the comparator checks against Challenge.
/-- Signed radial wavenumber of the selected spiral. -/
abbrev cgl_K (β : ℝ) : ℝ := (CGL.selected β).1

-- As in cgl_f, reuse the proof for the Euclidean vector notation from aderiv.
set_option linter.auxLemma false in
attribute [local instance] aderiv._proof_1 in
/-- Counterclockwise far-field wave train at the selected wavenumber. -/
def cgl_w (β θ : ℝ) : ℝ^2 :=
  Real.sqrt (1 - (cgl_K β) ^ 2) • !₂[Real.cos θ, Real.sin θ]

/-- Angular velocity of the rotating core. -/
def cgl_ω₀ (β : ℝ) : ℝ := β * (1 - (cgl_K β) ^ 2)

/-- Core profile of the same spiral in real coordinates. -/
def cgl_U (β : ℝ) : ℝ^2 → ℝ^2 :=
  CGL.profile (CGL.selected β).2.1 (CGL.selected β).2.2

end SpiralWave
