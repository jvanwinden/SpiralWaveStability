/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Rotation.Vanishing

/-! # The rotation mode is simple and has no generalized eigenfunction -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core
open LogRadius Rotation

variable {β K : ℝ} {F Φ : ℝ → ℝ} {x y : ℝ → ℂ} {ν z : ℂ}

private theorem sheared_rotation (β : ℝ) (F Φ : ℝ → ℝ) (z : ℂ) :
    sheared β Φ 0 (z • symmetryY F Φ 0) = source β F Φ z := by
  funext t
  simp only [sheared, Pi.zero_apply, mul_zero, sub_zero, weighted, scale,
    Pi.smul_apply, smul_eq_mul, symmetryY, ite_true, source, weight, Complex.real_smul,
    Complex.ofReal_mul]
  ring

private theorem sheared_injective {y' : ℝ → ℂ} (he : sheared β Φ 0 y = sheared β Φ 0 y') :
    y = y' := by
  funext t
  have ht := congrFun he t
  simp only [sheared, sub_left_inj, weighted] at ht
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (scale_pos β Φ t).ne') ht

private theorem rotation_pair (h : IsRadialProfile β K F Φ)
    (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 300) (hν : 0 ≤ ν.re)
    (hg : Growth (|β * K| / 4) x y)
    (m : IsMode β F Φ 0 ν x y 0 (z • symmetryY F Φ 0)) :
    x = 0 ∧ ∃ d : ℂ, y = d • symmetryY F Φ 0 ∧ z + ν * d = 0 := by
  have hw := m.weighted_system h
  rw [weighted_zero, sheared_rotation] at hw
  obtain ⟨hx, ha, hc⟩ := vanishing h hw hb hs hν (weighted_left h hg)
    (weighted_decay h (abs_pos.mp hb) hg)
  have he := weighted_eq_zero hx
  let C := sheared β Φ x y
  let φ (t : ℝ) := C t / ↑(weight β F Φ t)
  have hd (t : ℝ) : HasDerivAt φ 0 t := by
    have hu := ratio_deriv h (hw.phase t)
    rw [hc, Pi.zero_apply, zero_div] at hu
    exact hu
  let d := φ 0
  have hC : C = source β F Φ d := by
    funext t
    have hu : φ t = d := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
      (fun s ↦ (hd s).deriv) t 0
    rw [source, Complex.real_smul, mul_comm]
    exact (div_eq_iff (Complex.ofReal_ne_zero.mpr (h.weight_pos t).ne')).mp hu
  refine ⟨he, d, ?_, ?_⟩
  · apply sheared_injective (β := β) (Φ := Φ)
    rw [sheared_rotation, ← he]
    exact hC
  have hu := (subtract_system h hw d).second 0
  have hz : subtractPhase β F Φ (sheared β Φ x y) d 0 = 0 := by
    change C 0 - _ = _
    rw [hC, source, sub_self]
  rw [hx, ha, hc, hz] at hu
  have hn := (h.weight_pos 0).ne'
  have hu' := hu.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  apply (mul_eq_zero.mp (show (weight β F Φ 0 : ℂ) * (z + ν * d) = 0 from ?_)).resolve_left
    (Complex.ofReal_ne_zero.mpr hn)
  simpa [source, mul_add] using hu'

theorem stable_rotation (h : IsRadialProfile β K F Φ)
    (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 300) :
    StableMode β F Φ (|β * K| / 4) 0 := by
  intro ν x y hν hg m
  have hm : IsMode β F Φ 0 ν x y 0 ((0 : ℂ) • symmetryY F Φ 0) := by simpa
  obtain ⟨hx, d, hy, hd⟩ := rotation_pair h hb hs hν hg hm
  constructor
  · have hz : symmetryX F 0 = 0 := by funext t; simp [symmetryX]
    exact ⟨d, by rw [hz, smul_zero, hx], hy⟩
  intro u v huv hm'
  rw [hx, hy] at hm'
  obtain ⟨_, e, _, he⟩ := rotation_pair h hb hs hν huv hm'
  have hz : d = 0 := by
    rcases mul_eq_zero.mp (zero_add (ν * d) ▸ hd : ν * d = 0) with hν' | hd'
    · simpa [hν'] using he
    exact hd'
  exact ⟨hx, by rw [hy, hz, zero_smul]⟩

end SpiralWave.CGL.Core
