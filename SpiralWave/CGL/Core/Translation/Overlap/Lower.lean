/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Overlap.Projection

/-! # The pairing grows linearly with the length of the overlap -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate
open Filter Set
open scoped Topology

variable {β K t : ℝ} {ν : ℂ} {F Φ : ℝ → ℝ} {X : ℝ → State} {side : Side}

variable {Z : ℝ → State} {P : ℝ → ℂ} {N : ℝ}

namespace ExteriorSolution
variable (m : ExteriorSolution side β K F Φ ν X)
include m

theorem amplitude_lower (ht : 400 ≤ t) :
    (exp t * ‖(X t).1.1‖) ^ 2 / 2 ≤ deriv (fun s ↦ flux 1 (X s)) t := by
  refine le_trans ?_ (m.lower ht)
  rw [mul_pow, energy]
  gcongr
  exact le_add_of_nonneg_left (add_nonneg (mass_nonneg _) (mul_nonneg (by positivity) (mass_nonneg _)))

theorem start_lower : -101 ≤ flux 1 (X 400) := by
  have he := m.start
  unfold scaledFlux at he
  have hh := mul_le_mul_of_nonpos_right
    (one_le_pow₀ (one_le_exp (by norm_num : (0 : ℝ) ≤ 400)) (n := 2)) (m.signs.right 400 (by norm_num))
  linarith only [hh, he]

end ExteriorSolution

namespace VanishingPairing
variable (p : VanishingPairing Z X P)
  (z : ExteriorSolution .transpose β K F Φ 0 Z) (x : ExteriorSolution .primal β K F Φ ν X)
  (hZ : ‖incoming β Z 400 - Vortex.orientation .transpose‖ ≤ 1 / 1000)
  (hX : ‖incoming β X 400 - Vortex.orientation .primal‖ ≤ 1 / 1000)
include p z x hZ hX

omit p in
private theorem overlap_deriv (ht : 400 ≤ t) (ht' : t ≤ N) (hu : N ≤ cutoff β K ν - 100) :
    9 / 10 - (β * (2 * t - 400 - N)) ^ 2 / 2 ≤
      (projection β N * ((exp t : ℂ) ^ 2 * dot (Z t).1 (X t).1)).re +
        deriv (fun s ↦ flux 1 (Z s)) t + deriv (fun s ↦ flux 1 (X s)) t := by
  have hz := z.approximation hZ ht (by linarith only [ht', hu, cutoff_le x.wave ν])
  have hx := x.approximation hX ht (ht'.trans hu)
  have he := projected_lower β N t hz hx
  let a := (exp t : ℂ) * (Z t).1.1
  let b := (exp t : ℂ) * (X t).1.1
  have ha := projection_error β N (a * b)
  rw [norm_mul, show ‖a‖ = exp t * ‖(Z t).1.1‖ by
    simp [a],
    show ‖b‖ = exp t * ‖(X t).1.1‖ by
    simp [b]] at ha
  have hd : (exp t : ℂ) ^ 2 * dot (Z t).1 (X t).1 =
      a * b + ((exp t : ℂ) * (Z t).1.2) * ((exp t : ℂ) * (X t).1.2) := by
    unfold a b dot
    ring
  rw [hd, mul_add, Complex.add_re]
  linarith only [he, (abs_le.mp ha).1, z.amplitude_lower ht, x.amplitude_lower ht,
    sq_nonneg (exp t * ‖(Z t).1.1‖ - exp t * ‖(X t).1.1‖)]

theorem overlap_lower (hN : 400 ≤ N) (hu : N ≤ cutoff β K ν - 100) :
    (N - 400) / 5 ≤ ‖P N - P 400‖ + 202 := by
  let f := fun t ↦ (projection β N * P t).re + flux 1 (Z t) + flux 1 (X t)
  have he : lowerPrimitive β N N - lowerPrimitive β N 400 ≤ f N - f 400 := by
    refine increment_le hN fun t ht ↦ ?_
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((p.derivative t).const_mul (projection β N))
    exact ⟨_, _, lowerPrimitive_deriv _ _ _, (hd.fun_add
      (z.equation.flux_diff 1 t).hasDerivAt).fun_add (x.equation.flux_diff 1 t).hasDerivAt,
      overlap_deriv z x hZ hX ht.1 ht.2 hu⟩
  have hb : |β| * N ≤ 2 := by
    have hh := x.profile.phase_interval_bound (by linarith only [x.small]) (abs_pos.mp x.positive)
    rw [← cutoff_zero] at hh
    exact (mul_le_mul_of_nonneg_left (by linarith only [hu, cutoff_le x.wave ν]) x.positive.le).trans hh
  have hv := projection_error β N (P N - P 400)
  rw [mul_sub, Complex.sub_re] at hv
  unfold f at he
  linarith only [he, (abs_le.mp hv).2, lowerPrimitive_increment hN hb, z.start_lower, x.start_lower,
    z.signs.right N (by linarith), x.signs.right N (by linarith)]

end VanishingPairing
end SpiralWave.CGL.Core.Translation
