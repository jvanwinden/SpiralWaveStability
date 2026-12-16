/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Modes.Decay
public import SpiralWave.CGL.Core.Modes.HigherFlux
public import SpiralWave.General.Calculus.MonotoneFlux

/-! # Exclusion of higher angular modes -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core
open Filter Real LogRadius
open scoped InnerProductSpace Topology

variable {β K : ℝ} {F Φ : ℝ → ℝ} {n : ℤ} {ν : ℂ} {A C a c : ℝ → ℂ}

private def mass (A C : ℝ → ℂ) (t : ℝ) := ‖A t‖ ^ 2 + ‖C t‖ ^ 2

private theorem mass_nonneg (A C : ℝ → ℂ) (t : ℝ) : 0 ≤ mass A C t := by
  unfold mass
  positivity

private theorem mass_le (A C : ℝ → ℂ) (t : ℝ) :
    mass A C t ≤ (‖A t‖ + ‖C t‖) ^ 2 := by
  unfold mass
  linarith only [mul_nonneg (norm_nonneg (A t)) (norm_nonneg (C t))]

namespace WeightedSystem

private theorem flux_error (m : WeightedSystem β F Φ n ν A C a c 0 0)
    (h : IsRadialProfile β K F Φ) (hb : |β| ≤ 1 / 65536) (hb' : 0 < |β|) (t : ℝ) :
    |deriv (mass A C) t / 2 - higherFlux β K F Φ A C a c t| ≤ 32 * (1 + exp t) * mass A C t := by
  have hk : |β * K| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
      (by linarith [h.wavenumber_small hb hb'])
  have hq := mul_le_of_le_one_left (exp_pos t).le hk
  have hd : |drift β F Φ t| ≤ 8 * (1 + exp t) := by linarith only [hq, h.drift_bound hb t]
  have hw : |2 * (1 + β ^ 2) * twist Φ t * ⟪A t, C t⟫_ℝ| ≤ exp t * ‖A t‖ * ‖C t‖ := by
    have hu : 2 * (1 + β ^ 2) ≤ 4 := by nlinarith [sq_abs β, abs_nonneg β]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (1 + β ^ 2)), mul_assoc (exp t)]
    apply mul_le_mul _ (abs_real_inner_le_norm _ _) (abs_nonneg _) (exp_pos _).le
    linarith only [mul_le_mul hu (h.twist_quarter hb t) (abs_nonneg _) (by norm_num)]
  have he (z : ℂ) := mul_le_mul_of_nonneg_right (abs_le.mp hd).1 (sq_nonneg ‖z‖)
  have he' (z : ℂ) := mul_le_mul_of_nonneg_right (abs_le.mp hd).2 (sq_nonneg ‖z‖)
  have hm : deriv (mass A C) t = _ :=
    ((mass_deriv (m.amplitude t)).fun_add (mass_deriv (m.phase t))).deriv
  rw [hm, higherFlux, amplitudeFlux, phaseFlux, tailFlux, mass, abs_le]
  constructor <;> linarith only [he (A t), he (C t), he' (A t), he' (C t),
    (abs_le.mp hw).1, (abs_le.mp hw).2, mul_le_mul_of_nonneg_right hq (sq_nonneg ‖C t‖),
    mul_nonneg (by positivity : 0 ≤ |β * K| * exp t) (sq_nonneg ‖C t‖),
    mul_nonneg (exp_pos t).le (sq_nonneg (‖A t‖ - ‖C t‖)), sq_nonneg ‖A t‖, sq_nonneg ‖C t‖,
    mul_nonneg (exp_pos t).le (sq_nonneg ‖A t‖), mul_nonneg (exp_pos t).le (sq_nonneg ‖C t‖)]

theorem higher_zero (m : WeightedSystem β F Φ n ν A C a c 0 0)
    (h : IsRadialProfile β K F Φ) (hb : |β| ≤ 1 / 10 ^ 40) (hb' : 0 < |β|)
    (hν : 0 ≤ ν.re) (hn : 2 ≤ |(n : ℝ)|)
    (hl : ∃ B, ∀ t ≤ 0, ‖A t‖ + ‖C t‖ ≤ B)
    (hr : Tendsto (fun t ↦ exp t * (‖A t‖ + ‖C t‖)) atTop (𝓝 0)) :
    A = 0 ∧ C = 0 := by
  let J := higherFlux β K F Φ A C a c
  have hd : Differentiable ℝ J := m.higher_differentiable h
  have hu (t : ℝ) : mass A C t / 10 ^ 21 ≤ deriv J t := m.higher_lower h hb hb' hν hn t
  have hm : Monotone J := monotone_of_deriv_nonneg hd fun t ↦
    (div_nonneg (mass_nonneg A C t) (by norm_num)).trans (hu t)
  have hd' : Differentiable ℝ (mass A C) := fun t ↦
    ((mass_deriv (m.amplitude t)).fun_add (mass_deriv (m.phase t))).differentiableAt
  have he (t : ℝ) := m.flux_error h (by linarith) hb' t
  have hs : Tendsto (fun t ↦ (1 + exp t) * mass A C t) atTop (𝓝 0) := by
    have ht := (hr.pow 2).const_mul 2
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
    refine squeeze_zero' (.of_forall fun t ↦ mul_nonneg (by positivity) (mass_nonneg A C t)) ?_ ht
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul (by nlinarith [one_le_exp ht]) (mass_le A C t) (mass_nonneg A C t)
      (by positivity)
  obtain ⟨B, hB⟩ := hl
  have hz : J = 0 := by
    refine monotone_flux_zero (B := 64 * B ^ 2) (L := 64 * 10 ^ 21) hd hd' hm
      (mass_nonneg A C) (by norm_num) ?_ ?_ ?_
    · intro t ht
      have hl' : mass A C t ≤ B ^ 2 :=
        (mass_le A C t).trans (pow_le_pow_left₀ (by positivity) (hB t ht) 2)
      have he' : |deriv (mass A C) t / 2 - J t| ≤ 64 * mass A C t :=
        (he t).trans (mul_le_mul_of_nonneg_right (by linarith [exp_le_one_iff.mpr ht])
          (mass_nonneg _ _ _))
      exact ⟨by linarith [sq_nonneg B], by linarith, by linarith [(abs_le.mp he').2, hu t]⟩
    · exact squeeze_zero (mass_nonneg A C) (fun t ↦ le_mul_of_one_le_left (mass_nonneg _ _ _)
        (le_add_of_nonneg_right (exp_pos t).le)) hs
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    have ht := hs.const_mul 32
    rw [mul_zero] at ht
    exact squeeze_zero (fun t ↦ abs_nonneg _) (fun t ↦ by rw [← mul_assoc]; exact he t) ht
  have hv (t : ℝ) : A t = 0 ∧ C t = 0 := by
    have hs' := hu t
    rw [hz, Pi.zero_def, deriv_const', div_le_iff₀ (by norm_num), zero_mul,
      mass] at hs'
    exact ⟨norm_eq_zero.mp (by nlinarith [sq_nonneg ‖C t‖]),
      norm_eq_zero.mp (by nlinarith [sq_nonneg ‖A t‖])⟩
  exact ⟨funext fun t ↦ (hv t).1, funext fun t ↦ (hv t).2⟩

end WeightedSystem

/-- Every angular mode except the rotation and translation modes has
trivial eigenspace throughout the closed right half-plane. -/
theorem stable_higher (h : IsRadialProfile β K F Φ) (hb : |β| ≤ 1 / 10 ^ 40)
    (hb' : 0 < |β|) (hn : 2 ≤ |(n : ℝ)|) : StableMode β F Φ (|β * K| / 4) n := by
  intro ν x y hν hg m
  have hw := m.weighted_system h
  rw [weighted_zero, sheared_zero] at hw
  obtain ⟨hx, hy⟩ := hw.higher_zero h hb hb' hν hn (weighted_left h hg)
    (weighted_decay h (abs_pos.mp hb') hg)
  have he := weighted_eq_zero hx
  have hf : y = 0 := by
    refine weighted_eq_zero (β := β) (Φ := Φ) ?_
    simpa [sheared, hx, funext_iff] using hy
  exact ⟨⟨0, by simp [he], by simp [hf]⟩, fun _ _ _ _ ↦ ⟨he, hf⟩⟩

end SpiralWave.CGL.Core
