/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Rotation.Limits
public import SpiralWave.General.Calculus.SmallFlux

/-! # Small boundary fluxes at both ends of a rotation mode -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Rotation
open Real LogRadius Filter
open scoped InnerProductSpace Topology

variable {β K : ℝ} {F Φ : ℝ → ℝ} {A C a c : ℝ → ℂ} {ν z : ℂ} {L : Filter ℝ}

theorem small_weight (hs : |β| ≤ 1 / 10 ^ 300) : 10 ^ 34 * |β| ^ 2 ≤ 1 := by
  have hb : |β| ≤ 1 / 10 ^ 40 := hs.trans (by gcongr <;> norm_num)
  linarith only [pow_le_pow_left₀ (abs_nonneg _) hb 2]

theorem small_twist (hs : |β| ≤ 1 / 10 ^ 300) : |β| ≤ 1 / 65536 :=
  hs.trans (by rw [show (300 : ℕ) = 150 + 150 from rfl, pow_add]; norm_num)

private theorem drift_control (h : IsRadialProfile β K F Φ)
    (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 300) (t : ℝ) :
    |drift β F Φ t| ≤ 8 * (1 + exp t) := by
  have ht := small_twist hs
  have hk : |β * K| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
      (by linarith [h.wavenumber_small ht hb])
  exact (h.drift_bound ht t).trans (by gcongr; exact mul_le_of_le_one_left (exp_pos _).le hk)

private theorem twist_pair (h : IsRadialProfile β K F Φ)
    (hs : |β| ≤ 1 / 10 ^ 300) (t : ℝ) (x y : ℂ) :
    |2 * (1 + β ^ 2) * twist Φ t * ⟪x, y⟫_ℝ| ≤ (1 + exp t) * ‖x‖ * ‖y‖ := by
  have hu : 2 * (1 + β ^ 2) ≤ 4 := by nlinarith [sq_abs β, abs_nonneg β, small_twist hs]
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (1 + β ^ 2)), mul_assoc (1 + exp t)]
  apply mul_le_mul _ (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
  linarith only [mul_le_mul hu (h.twist_quarter (small_twist hs) t) (abs_nonneg _) (by norm_num)]

private def mass (β : ℝ) (A C : ℝ → ℂ) (t : ℝ) := ‖A t‖ ^ 2 + 10 ^ 34 * |β| ^ 2 * ‖C t‖ ^ 2

private theorem mass_bound (h : IsRadialProfile β K F Φ)
    (m : WeightedSystem β F Φ 0 ν A C a c 0 (source β F Φ z))
    (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 300) {B t : ℝ}
    (ht : (1 + exp t) * (‖A t‖ + ‖C t‖) ≤ B) :
    |mass β A C t| ≤ 32 * B ^ 2 ∧
      |deriv (mass β A C) t / 2 - flux β F Φ A C a c t| ≤ 32 * B ^ 2 := by
  have hd : deriv (mass β A C) t = _ :=
    ((mass_deriv (m.amplitude t)).fun_add ((mass_deriv (m.phase t)).const_mul
      (10 ^ 34 * |β| ^ 2))).deriv
  have hu : (1 + exp t) * (‖A t‖ + ‖C t‖) ^ 2 ≤ B ^ 2 := by
    rw [sq (‖A t‖ + ‖C t‖), ← mul_assoc, sq B]
    have hn : ‖A t‖ + ‖C t‖ ≤ B := by
      linarith only [ht, mul_nonneg (exp_pos t).le (add_nonneg (norm_nonneg (A t)) (norm_nonneg (C t)))]
    exact mul_le_mul ht hn (by positivity) (le_trans (by positivity) hn)
  have he (x : ℂ) : |drift β F Φ t * ‖x‖ ^ 2| ≤ 8 * (1 + exp t) * ‖x‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
    exact mul_le_mul_of_nonneg_right (drift_control h hb hs t) (sq_nonneg _)
  have hh (x : ℝ) : |10 ^ 34 * |β| ^ 2 * x| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 10 ^ 34 * |β| ^ 2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (small_weight hs)
  have ha := abs_le.mp (he (A t))
  have hc := abs_le.mp ((hh _).trans (he (C t)))
  have hw := abs_le.mp ((hh _).trans (twist_pair h hs t (A t) (C t)))
  have hx : 0 ≤ (1 + exp t) * ‖A t‖ * ‖C t‖ := by positivity
  constructor
  · rw [mass, abs_of_nonneg (by positivity)]
    linarith only [hu, hx, mul_le_mul_of_nonneg_right (small_weight hs) (sq_nonneg ‖C t‖),
      sq_nonneg B, mul_nonneg (exp_pos t).le (add_nonneg (sq_nonneg ‖A t‖) (sq_nonneg ‖C t‖))]
  rw [hd, flux, amplitudeFlux, phaseFlux, abs_le]
  constructor <;> linarith only [hu, ha.1, ha.2, hc.1, hc.2, hw.1, hw.2, hx, sq_nonneg B,
    mul_nonneg (show 0 ≤ 1 + exp t by positivity) (sq_nonneg ‖A t‖)]

theorem small_energy (h : IsRadialProfile β K F Φ)
    (m : WeightedSystem β F Φ 0 ν A C a c 0 (source β F Φ z))
    (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 300) (hν : 0 ≤ ν.re)
    (hl : L = atTop ∨ L = atBot) {B : ℝ}
    (hu : ∀ᶠ t in L, (1 + exp t) * (‖A t‖ + ‖C t‖) ≤ B)
    (hc : Tendsto (fun t ↦ exp t * ‖C t‖) L (𝓝 0))
    (hg : Tendsto (fun t ↦ exp t * weight β F Φ t) L (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) : ∃ᶠ t in L, energy β A a c t ≤ δ := by
  have hd : Differentiable ℝ (mass β A C) := fun t ↦
    ((mass_deriv (m.amplitude t)).fun_add ((mass_deriv (m.phase t)).const_mul
      (10 ^ 34 * |β| ^ 2))).differentiableAt
  have hf := frequently_small_deriv_of_flux hl hd (flux_differentiable h m)
    (hu.mono fun _ ht ↦ mass_bound h m hb hs ht) (show 0 < δ / 10 ^ 21 by positivity)
  have he := (remainder_zero (β := β) (K := K) hl hu hc).sub (forcing_zero h hc hg z)
  rw [sub_zero] at he
  apply (hf.and_eventually (he.eventually (gt_mem_nhds (show 0 < δ / 10 ^ 21 by positivity)))).mono
  rintro t ⟨ht, ht'⟩
  linarith only [ht, ht', hδ, flux_lower h m hb hs hν t]

private theorem boundary_bound (h : IsRadialProfile β K F Φ)
    (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 300) {B δ t : ℝ} (hδ : 0 < δ)
    (ht : (1 + exp t) * (‖A t‖ + ‖C t‖) ≤ B)
    (he : energy β A a c t ≤ (|β| * δ) ^ 2) (d : ℂ) :
    |flux β F Φ A (subtractPhase β F Φ C d) a c t| ≤ δ * (11 * B + 2 * ‖d‖) := by
  let y := subtractPhase β F Φ C d t
  have hn : ‖A t‖ + ‖C t‖ ≤ B := by
    linarith only [ht, mul_nonneg (exp_pos t).le (add_nonneg (norm_nonneg (A t)) (norm_nonneg (C t)))]
  have hx : ‖A t‖ ≤ B := (le_add_of_nonneg_right (norm_nonneg _)).trans hn
  have hy : ‖y‖ ≤ B + ‖d‖ := by
    refine (norm_sub_le _ _).trans (add_le_add (by linarith [norm_nonneg (A t)]) ?_)
    rw [norm_smul, norm_eq_abs, abs_of_pos (h.weight_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.weight_le t)
  have ht' : (|β| * δ) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left hδ.le ((small_twist hs).trans (by norm_num))) 2
  unfold energy at he
  have h₁ : ‖a t‖ ≤ δ := (sq_le_sq₀ (norm_nonneg _) hδ.le).mp (by
    linarith only [he, ht', sq_nonneg ((1 + exp t) * ‖A t‖), mul_nonneg (sq_nonneg |β|) (sq_nonneg ‖c t‖)])
  have h₂ : (1 + exp t) * ‖A t‖ ≤ δ := (sq_le_sq₀ (by positivity) hδ.le).mp (by
    linarith only [he, ht', sq_nonneg ‖a t‖, mul_nonneg (sq_nonneg |β|) (sq_nonneg ‖c t‖)])
  have h₃ : ‖c t‖ ≤ δ := by
    apply le_of_mul_le_mul_left _ hb
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [he, sq_nonneg ‖a t‖, sq_nonneg ((1 + exp t) * ‖A t‖)]
  have ha : |amplitudeFlux β F Φ A a t| ≤ 9 * δ * B := by
    refine (abs_add_le _ _).trans ?_
    have hp := (abs_real_inner_le_norm (a t) (A t)).trans (mul_le_mul h₁ hx (norm_nonneg _) hδ.le)
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖A t‖), abs_of_pos (by positivity : 0 < (10 : ℝ) ^ 18)]
    linarith only [hp, mul_le_mul_of_nonneg_right (drift_control h hb hs t) (sq_nonneg ‖A t‖),
      mul_le_mul h₂ hx (norm_nonneg _) hδ.le, mul_nonneg hδ.le ((norm_nonneg _).trans hx)]
  have hc : |phaseFlux β Φ A (subtractPhase β F Φ C d) c t| ≤ 2 * δ * (B + ‖d‖) := by
    refine (abs_sub _ _).trans ?_
    have he₁ := (abs_real_inner_le_norm (c t) y).trans (mul_le_mul h₃ hy (norm_nonneg _) hδ.le)
    have he₂ := (twist_pair h hs t (A t) y).trans (mul_le_mul h₂ hy (norm_nonneg _) hδ.le)
    change |⟪c t, y⟫_ℝ| + |2 * (1 + β ^ 2) * twist Φ t * ⟪A t, y⟫_ℝ| ≤ _
    linarith only [he₁, he₂]
  rw [flux]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 10 ^ 34 * |β| ^ 2)]
  exact (add_le_add ha ((mul_le_of_le_one_left (abs_nonneg _) (small_weight hs)).trans hc)).trans_eq
    (by ring)

theorem small_boundary (h : IsRadialProfile β K F Φ)
    (m : WeightedSystem β F Φ 0 ν A C a c 0 (source β F Φ z))
    (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 300) (hν : 0 ≤ ν.re)
    (hl : L = atTop ∨ L = atBot) (hleft : ∃ B, ∀ t ≤ 0, ‖A t‖ + ‖C t‖ ≤ B)
    (hright : Tendsto (fun t ↦ exp t * (‖A t‖ + ‖C t‖)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ t in L, ∀ d : ℂ, |flux β F Φ A (subtractPhase β F Φ C d) a c t| ≤ ε * (1 + ‖d‖ ^ 2) := by
  obtain ⟨B, hB, hu, hc, hg⟩ := endpoint_limits h hb hl hleft hright
  let δ := ε / (11 * B + 2)
  have hδ : 0 < δ := by unfold δ; positivity
  have he := small_energy h m hb hs hν hl hu hc hg (sq_pos_of_pos (mul_pos hb hδ))
  apply (he.and_eventually hu).mono
  rintro t ⟨het, ht⟩ d
  refine (boundary_bound h hb hs hδ ht het d).trans ?_
  rw [show ε = δ * (11 * B + 2) from (div_mul_cancel₀ _ (by positivity)).symm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hδ.le
  linarith only [sq_nonneg (1 - ‖d‖), sq_nonneg ‖d‖, mul_nonneg hB.le (sq_nonneg ‖d‖)]

end SpiralWave.CGL.Core.Rotation
