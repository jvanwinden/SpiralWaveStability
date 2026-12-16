/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Vortex.Flux

/-! # The only bounded vortex modes are the translations -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open Complex
open scoped ComplexConjugate
open LogRadius

namespace Vortex
variable {K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile 0 K F Φ)

def direction (side : Side) (F : ℝ → ℝ) (t : ℝ) : State :=
  let a : ℂ := height F t * logSlope F t
  let c : ℂ := orientation side * height F t
  ((a, c), (radialSlope F t * a, -c))

variable {side : Side} {ν : ℂ} {X : ℝ → State} (m : Solution side 0 K F Φ ν X 0)
  (hν : 0 ≤ ν.re) {B : ℝ} (hb : ∀ t, ‖(X t).1‖ ≤ B)

include h

theorem direction_phase (side : Side) (t : ℝ) : (direction side F t).1.2 ≠ 0 :=
  mul_ne_zero (norm_ne_zero_iff.mp (by rw [orientation_norm]; norm_num))
    (ofReal_ne_zero.mpr (height_pos h t).ne')

include m hν hb

private theorem phase_multiple :
    ∃ c : ℂ, ∀ t, (X t).1.2 = c * (direction side F t).1.2 := by
  let D := fun t ↦ (direction side F t).1.2
  let g := fun t ↦ (X t).1.2 / D t
  have hd (t : ℝ) : HasDerivAt g 0 t := by
    have hc := (state_deriv (motion h m t)).2.1
    have he := (rigidity h m hν hb t).1
    have hf : HasDerivAt D (orientation side * ↑((logSlope F t - 1) * height F t)) t :=
      (height_deriv h t).ofReal_comp.const_mul _
    apply (hc.fun_div hf (direction_phase h side t)).congr_deriv
    rw [velocity, he]
    simp only [reduced, D, direction, ofReal_mul, Prod.snd_zero]
    ring
  refine ⟨g 0, fun t ↦ ?_⟩
  have hg := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ (hd t).deriv) 0 t
  rw [hg]
  exact (div_mul_cancel₀ _ (direction_phase h side t)).symm

theorem classification (hn : ‖X 0‖ = 1) :
    ν = 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ X = c • direction side F := by
  obtain ⟨c, hc⟩ := phase_multiple h m hν hb
  have he : X = c • direction side F := by
    funext t
    obtain ⟨hp, ha⟩ := rigidity h m hν hb t
    have he₁ : (X t).1.1 = c * (direction side F t).1.1 := by
      rw [mismatch, hc t] at ha
      simp only [direction] at ha ⊢
      linear_combination ha - c * (height F t : ℂ) * (logSlope F t : ℂ) * orientation_sq side
    have hu : (X t).2.1 - radialSlope F t * (X t).1.1 = 0 := congrArg Prod.fst hp
    have hv : (X t).2.2 + (X t).1.2 = 0 := congrArg Prod.snd hp
    refine Prod.ext (Prod.ext he₁ (hc t)) (Prod.ext ?_ ?_)
    · change (X t).2.1 = c * (radialSlope F t * (direction side F t).1.1)
      rw [sub_eq_zero.mp hu, he₁, mul_left_comm]
    change (X t).2.2 = c * -(direction side F t).1.2
    rw [eq_neg_of_add_eq_zero_left hv, hc t, mul_neg]
  have hc' : c ≠ 0 := by
    intro hz
    simp [he, hz] at hn
  refine ⟨?_, c, hc', he⟩
  have hd := (state_deriv (motion h m 0)).2.2.2
  have hz : (fun t ↦ (reduced F X t).2.2) = fun _ ↦ 0 :=
    funext fun t ↦ congrArg Prod.snd (rigidity h m hν hb t).1
  have hh := hd.unique (hz.symm ▸ hasDerivAt_const (0 : ℝ) (0 : ℂ))
  rw [force, (rigidity h m hν hb 0).1] at hh
  have hm := (rigidity h m hν hb 0).2
  simp only [reduced, hm, mul_zero, Prod.snd_zero, neg_zero, zero_add, sub_zero, Real.exp_zero,
    ofReal_one, one_pow, mul_one] at hh
  exact (mul_eq_zero.mp hh).resolve_right ((hc 0).symm ▸ mul_ne_zero hc' (direction_phase h side 0))


omit m hν hb in
theorem direction_flux (side : Side) (t : ℝ) :
    -(Real.exp t ^ 2) * flux 1 (direction side F t) ≤ 100 := by
  have he : flux 1 (direction side F t) =
      radialSlope F t * (height F t * logSlope F t) ^ 2 - height F t ^ 2 := by
    let a : ℂ := ↑(height F t * logSlope F t)
    let c : ℂ := orientation side * height F t
    have ha : (direction side F t).1.1 = a := (ofReal_mul _ _).symm
    have hc : ‖c‖ ^ 2 = height F t ^ 2 := by
      simp only [c, norm_mul, orientation_norm, one_mul, norm_real, Real.norm_eq_abs, sq_abs]
    have hm : herm (direction side F t).1 (direction side F t).2 =
        radialSlope F t * (conj a * a) - conj c * c := by
      change conj (direction side F t).1.1 * (radialSlope F t * (direction side F t).1.1) +
        conj c * -c = _
      rw [ha]
      ring
    rw [flux, one_mul, hm, conj_mul' c, ← ofReal_pow, hc, sub_re, ofReal_re]
    rw [show conj a = a from conj_ofReal _, ← sq, show a = ↑(height F t * logSlope F t) from rfl,
      ← ofReal_pow, ← ofReal_mul, ofReal_re]
  have hh : -(Real.exp t ^ 2) * flux 1 (direction side F t) =
      amp F t ^ 2 * (1 + logSlope F t ^ 2 - logSlope F t * deriv (logSlope F) t) := by
    have hp := slope_pos h t
    rw [he, radialSlope, height]
    field_simp
    ring
  have hp := h.logSlope_le_two (t := t) (fun u _ ↦ by rw [twist_zero h, abs_zero]; norm_num)
  have hn := slope_pos h t
  have hu : -40 ≤ deriv (logSlope F) t := by
    rw [(h.slope_deriv t).deriv, potential, twist_zero h]
    nlinarith only [h.early_deficit (by norm_num) (by simp : |(0 : ℝ)| * t ≤ 1 / 16),
      hp, hn, Real.exp_one_lt_d9, Real.exp_pos 1]
  rw [hh]
  refine (mul_le_mul_of_nonneg_left (show 1 + logSlope F t ^ 2 -
    logSlope F t * deriv (logSlope F) t ≤ 100 by
      nlinarith only [hn, hp, mul_le_mul_of_nonneg_left hu hn.le]) (sq_nonneg _)).trans ?_
  exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (h.amp_pos _).le (h.amp_le _))

end Vortex
end SpiralWave.CGL.Core.Translation
