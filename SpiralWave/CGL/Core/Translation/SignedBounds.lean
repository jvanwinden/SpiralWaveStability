/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Signs
public import SpiralWave.General.Calculus.PrimitiveComparison

/-! # Bounds for solutions with the two flux signs -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate
open Filter Set

private theorem control_of_bounded {J : ℝ → ℝ} {B : ℝ} {X : ℝ → State} {l : Filter ℝ}
    (hd : Differentiable ℝ J) (hb : ∀ᶠ t in l, |J t| ≤ B ∧ ‖(X t).2‖ ^ 2 ≤ 4 * deriv J t) :
    FluxControl l X := by
  refine ⟨fun _ ↦ 0, J, B, differentiable_const _, hd, ?_, ?_⟩
  · filter_upwards [hb] with t ht
    simpa using And.intro ((abs_nonneg _).trans ht.1) ht.1
  intro ε hε
  filter_upwards [hb] with t ht
  exact ht.2.trans (le_add_of_nonneg_right hε.le)

variable {β K t : ℝ} {F Φ : ℝ → ℝ} {side : Side} {X : ℝ → State} {ν : ℂ}

namespace Signs
variable (s : Signs side β F X) (m : Solution side β K F Φ ν X 0) (h : IsRadialProfile β K F Φ)
  (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 12) (hν : 0 ≤ ν.re)
include s m h hs hν

theorem left_control : FluxControl atBot (interior side β F X) := by
  let W := interior side β F X
  refine control_of_bounded (B := leftFlux W (-50)) (m.left_diff h) ?_
  filter_upwards [eventually_le_atBot (-50)] with t ht
  rw [abs_of_nonneg (s.left t ht)]
  refine ⟨m.left_mono h hs hν ht le_rfl ht, ?_⟩
  linarith only [m.left_energy h hs hν ht,
    mass_lower (W t).2, mul_nonneg (sq_nonneg (exp t)) (mass_nonneg (W t).1)]

omit hν in
theorem left_bound (ht : t ≤ -50) :
    mass (interior side β F X t).1 ≤ 3 * mass (interior side β F X (-50)).1 := by
  let M := fun t ↦ mass (interior side β F X t).1
  let g := fun t ↦ exp (10 ^ 8 * exp t ^ 2)
  have he : 0 - (0 : ℝ) ≤ g (-50) * M (-50) - g t * M t := by
    refine increment_le (f := fun _ ↦ 0) (g := fun u ↦ g u * M u) ht fun u hu ↦ ?_
    have hd := (((hasDerivAt_exp u).fun_pow 2).const_mul ((10 : ℝ) ^ 8)).exp
    refine ⟨_, _, hasDerivAt_const _ _, hd.fun_mul (m.interior_mass_diff h u).hasDerivAt, ?_⟩
    simp only [pow_one, Nat.cast_ofNat, Nat.reduceSub]
    have hh := abs_le.mp (m.left_mass_error h (by linarith) u)
    have hl := s.left u hu.2
    unfold M
    have hh' : 0 ≤ deriv (fun s ↦ mass (interior side β F X s).1) u +
        2 * 10 ^ 8 * exp u ^ 2 * mass (interior side β F X u).1 := by linarith only [hh.1, hl]
    linear_combination mul_nonneg (exp_pos (10 ^ 8 * exp u ^ 2)).le hh'
  have h₁ : 1 ≤ g t := one_le_exp (by positivity)
  have h₂ : g (-50) ≤ 3 := by
    refine (exp_le_exp.mpr (show 10 ^ 8 * exp (-50) ^ 2 ≤ 1 from ?_)).trans
      (by linarith [exp_one_lt_d9])
    linarith only [pow_le_pow_left₀ (exp_pos _).le (left_small (le_refl (-50))) 2]
  exact (le_mul_of_one_le_left (mass_nonneg _) h₁).trans
    ((show g t * M t ≤ g (-50) * M (-50) by linarith only [he]).trans
      (mul_le_mul_of_nonneg_right h₂ (mass_nonneg _)))

include hb

theorem right_control : FluxControl atTop X := by
  refine control_of_bounded (B := -flux 1 (X 200)) (m.flux_diff 1) ?_
  filter_upwards [eventually_ge_atTop 200] with t ht
  rw [abs_of_nonpos (s.right t ht)]
  refine ⟨neg_le_neg (m.right_mono h hb hs hν le_rfl ht ht), ?_⟩
  linarith only [m.right_energy h hb hs hν ht, energy_lower (exp t) (decayScale β K t) (X t),
    mass_lower (X t).2, mass_nonneg (X t).1, sq_nonneg ‖(X t).2‖]

theorem right_bound (ht : 200 ≤ t) : mass (X t).1 ≤ -40 * flux 1 (X t) := by
  let J := fun u ↦ flux 1 (X u)
  let M := fun u ↦ mass (X u).1
  have hd : Differentiable ℝ J := m.flux_diff 1
  have hm (u : ℝ) (hu : t ≤ u) : M t + 40 * J t ≤ M u + 40 * J u := by
    have he : 0 - (0 : ℝ) ≤ M u + 40 * J u - (M t + 40 * J t) := by
      refine increment_le (f := fun _ ↦ 0) (g := fun a ↦ M a + 40 * J a) hu fun a ha ↦ ?_
      refine ⟨_, _, hasDerivAt_const _ _, (m.mass_diff a).hasDerivAt.fun_add
        ((hd a).hasDerivAt.const_mul 40), ?_⟩
      have hh := ht.trans ha.1
      linarith only [(abs_le.mp (m.right_mass h hb hs hh)).1, m.right_energy h hb hs hν hh,
        energy_nonneg (exp a) (decayScale β K a) (X a)]
    linarith only [he]
  by_contra! hgt
  have hp : 0 < (M t + 40 * J t) / 2 := by unfold M J; linarith
  have hu : ∀ᶠ u in atTop, |(0 : ℝ)| ≤ -J t ∧
      |deriv (fun _ : ℝ ↦ (0 : ℝ)) u / 2 - J u| ≤ -J t := by
    filter_upwards [eventually_ge_atTop t] with u hu
    have h₁ : J t ≤ J u := m.right_mono h hb hs hν ht (ht.trans hu) hu
    have h₂ : J u ≤ 0 := s.right _ (ht.trans hu)
    simp only [abs_zero, deriv_const, zero_div, zero_sub, abs_neg, abs_of_nonpos h₂]
    constructor <;> linarith only [h₁, h₂]
  obtain ⟨u, hu', ht'⟩ := ((frequently_small_deriv_of_flux (.inl rfl)
    (differentiable_const _) hd hu hp).and_eventually (eventually_ge_atTop t)).exists
  have h₁ := hm u ht'
  have h₂ : J u ≤ 0 := s.right _ (ht.trans ht')
  linarith only [hu', h₁, h₂, energy_lower (exp u) (decayScale β K u) (X u),
    m.right_energy h hb hs hν (ht.trans ht'), mass_nonneg (X u).2]

end Signs
end SpiralWave.CGL.Core.Translation
