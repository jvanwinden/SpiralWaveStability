/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Overlap.Variables
public import SpiralWave.CGL.Core.Translation.Propagation.Error

/-! # Phase approximation through the long interval before the decay radius -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate
open Filter Set
open scoped Topology

variable {β K t : ℝ} {ν : ℂ} {F Φ : ℝ → ℝ} {X : ℝ → State} {side : Side}

private theorem multiplier_le {f g z : ℂ} (β t : ℝ) (hz : ‖z‖ ≤ ‖f‖ + ‖g‖) :
    ‖multiplier β t * z / 2‖ ≤ exp t * (‖f‖ + ‖g‖) := by
  rw [norm_div, norm_mul, multiplier_norm, Complex.norm_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hz (exp_pos t).le, mul_nonneg (exp_pos t).le
    (norm_nonneg z)]

private theorem quotient_le (g : ℂ) (β : ℝ) : ‖g / exponent β‖ ≤ ‖g‖ := by
  rw [norm_div]
  exact div_le_self (norm_nonneg g) (exponent_norm β)

namespace ExteriorSolution
variable (m : ExteriorSolution side β K F Φ ν X)
include m

theorem incoming_increment (ht : 400 ≤ t) (hu : t ≤ cutoff β K ν - 50) :
    ‖incoming β X t - incoming β X 400‖ ≤ 1 / 10 ^ 10 := by
  refine le_trans (norm_sub_le_increment ht ?_) (m.errorPrimitive_increment le_rfl ht hu)
  intro s hs
  obtain ⟨f, g, hc, hd, he⟩ := m.phase_errors hs.1 (hs.2.trans hu)
  exact ⟨_, _, incoming_deriv hc hd, (m.errorPrimitive_diff s).hasDerivAt,
    (multiplier_le β s ((norm_sub_le _ _).trans (add_le_add_right (quotient_le g β) _))).trans he⟩

theorem outgoing_increment {u : ℝ} (ht : 400 ≤ t) (htu : t ≤ u) (hu : u ≤ cutoff β K ν - 50) :
    ‖backward β t u * outgoing β X u - outgoing β X t‖ ≤ 1 / 10 ^ 10 := by
  have hh : backward β t t = 1 := by simp [backward]
  have he : ‖backward β t u * outgoing β X u - backward β t t * outgoing β X t‖ ≤ 1 / 10 ^ 10 := by
    refine le_trans (norm_sub_le_increment (x := fun s ↦ backward β t s * outgoing β X s) htu ?_)
      (m.errorPrimitive_increment ht htu hu)
    intro s hs
    obtain ⟨f, g, hc, hd, he⟩ := m.phase_errors (ht.trans hs.1) (hs.2.trans hu)
    refine ⟨_, _, outgoing_deriv hc hd t, (m.errorPrimitive_diff s).hasDerivAt, ?_⟩
    rw [norm_mul, backward_norm]
    have hn : exp (-2 * (s - t)) ≤ 1 := exp_le_one_iff.mpr (by linarith [hs.1])
    exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans ((multiplier_le β s
      ((norm_add_le _ _).trans (add_le_add_right (quotient_le g β) _))).trans he)
  rwa [hh, one_mul] at he

theorem approximation (h₀ : ‖incoming β X 400 - Vortex.orientation side‖ ≤ 1 / 1000)
    (ht : 400 ≤ t) (hu : t ≤ cutoff β K ν - 100) :
    ‖(exp t : ℂ) * (X t).1.2 - oscillation β t * Vortex.orientation side‖ ≤ 1 / 100 := by
  let u := cutoff β K ν - 50
  have htu : t ≤ u := by unfold u; linarith
  have hi (s : ℝ) (hs : 400 ≤ s) (hs' : s ≤ u) :
      ‖incoming β X s - Vortex.orientation side‖ ≤ 1 / 500 := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (incoming β X s) (incoming β X 400)
      (Vortex.orientation side)
    linarith only [hh, h₀, m.incoming_increment hs hs']
  have hv : ‖outgoing β X u‖ ≤ 202 := by
    have h₁ : ‖incoming β X u‖ ≤ 2 := by
      have hh := norm_sub_norm_le (incoming β X u) (Vortex.orientation side)
      rw [Vortex.orientation_norm] at hh
      linarith only [hh, hi u (ht.trans htu) le_rfl]
    have h₂ : ‖incoming β X u + outgoing β X u‖ ≤ 200 := by
      rw [phase_sum, norm_mul, multiplier_norm]
      exact (mul_le_mul_of_nonneg_left (norm_snd_le _) (exp_pos _).le).trans (m.position (ht.trans htu))
    have hh := norm_sub_le (incoming β X u + outgoing β X u) (incoming β X u)
    rw [add_sub_cancel_left] at hh
    linarith
  have hw : ‖outgoing β X t‖ ≤ 1 / 500 := by
    have hd := m.outgoing_increment ht htu le_rfl
    have hh := norm_sub_norm_le (outgoing β X t) (backward β t u * outgoing β X u)
    rw [norm_sub_rev, norm_mul, backward_norm] at hh
    have he : exp (-2 * (u - t)) ≤ 1 / 10 ^ 30 :=
      (exp_le_exp.mpr (by unfold u; linarith : -2 * (u - t) ≤ -100)).trans exp_neg_hundred
    linarith only [hd, hh, mul_le_mul he hv (norm_nonneg _) (by norm_num)]
  rw [recover_phase, ← mul_sub, norm_mul, oscillation_norm, one_mul, add_sub_right_comm]
  exact (norm_add_le _ _).trans (by linarith only [hi t ht htu, hw])

end ExteriorSolution
end SpiralWave.CGL.Core.Translation
