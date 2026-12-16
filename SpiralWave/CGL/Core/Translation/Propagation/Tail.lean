/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Propagation.Bound

/-! # The pairing beyond the overlap is uniformly bounded -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate
open Filter Set
open scoped Topology

variable {β K t : ℝ} {ν : ℂ} {F Φ : ℝ → ℝ} {X : ℝ → State} {side : Side}

variable {Z : ℝ → State} {P : ℝ → ℂ} {N : ℝ}

private def tailWeight (N t : ℝ) : ℝ := exp (2 * (N + 100)) * exp ((t - N) / 4)

private def tailFlux (ν : ℂ) (X : ℝ → State) (N t : ℝ) : ℝ :=
  tailWeight N t * flux (rotateShift ν) (X t)

private theorem tailWeight_pos (N t : ℝ) : 0 < tailWeight N t := mul_pos (exp_pos _) (exp_pos _)

private theorem tailWeight_deriv (N t : ℝ) :
    HasDerivAt (tailWeight N) (tailWeight N t / 4) t := by
  apply ((((hasDerivAt_id' t).sub_const N).div_const 4).exp.const_mul (exp (2 * (N + 100)))).congr_deriv
  unfold tailWeight
  ring

private theorem rotated_le (r q : ℝ) (ν : ℂ) (x : State) :
    |flux (rotateShift ν) x| ≤ energy r q x := by
  have he := flux_sq (rotateShift ν) x (q := 1) zero_le_one
  rw [one_pow, one_mul, mul_one] at he
  linarith only [he, energy_lower r q x, mul_le_mul_of_nonneg_right (rotateShift_norm ν)
    (add_nonneg (mass_nonneg x.2) (mass_nonneg x.1))]

namespace ExteriorSolution
variable (m : ExteriorSolution side β K F Φ ν X)
include m

private theorem tailFlux_start (hN : 401 ≤ N) :
    -(800 * exp 202) ≤ tailFlux ν X N N := by
  have hd := m.equation.flux_diff 1
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope (fun t ↦ flux 1 (X t)) (show N - 1 < N by linarith)
    hd.continuous.continuousOn hd.differentiableOn
  rw [show N - (N - 1) = 1 by ring, div_one] at he
  have ht : 400 ≤ N - 1 := by linarith
  have hl := m.lower (ht.trans hs.1.le)
  have hh : flux (rotateShift ν) (X s) ≤ flux (rotateShift ν) (X N) :=
    m.equation.rotated_mono m.profile m.positive m.small' m.nonneg (by linarith [hs.1] : 200 ≤ s)
      (by linarith : 200 ≤ N) hs.2.le
  have hu : 2 * flux 1 (X (N - 1)) ≤ flux (rotateShift ν) (X N) := by
    linarith only [he, hl, hh, m.signs.right N (by linarith),
      (abs_le.mp (rotated_le (exp s) (decayScale β K s) ν (X s))).1]
  have hw : tailWeight N N = exp 202 * exp (N - 1) ^ 2 := by
    rw [tailWeight, sub_self, zero_div, exp_zero, mul_one, sq, ← exp_add, ← exp_add]
    congr 1
    ring
  have hb := m.bound ht
  unfold scaledFlux at hb
  rw [tailFlux, hw]
  linarith only [mul_le_mul_of_nonneg_left hb (exp_pos 202).le,
    mul_le_mul_of_nonneg_left hu (mul_nonneg (exp_pos 202).le (sq_nonneg (exp (N - 1))))]

private theorem tailFlux_deriv (t N : ℝ) :
    HasDerivAt (tailFlux ν X N) (tailWeight N t / 4 * flux (rotateShift ν) (X t) +
      tailWeight N t * deriv (fun s ↦ flux (rotateShift ν) (X s)) t) t :=
  (tailWeight_deriv N t).fun_mul (m.equation.flux_diff _ t).hasDerivAt

private theorem tailFlux_lower (ht : 400 ≤ t) (hN : N = cutoff β K ν - 100) :
    exp ((t - N) / 4) * (exp t * ‖(X t).1‖) ^ 2 ≤ 4 * deriv (tailFlux ν X N) t := by
  have he := m.equation.right_rotated m.profile m.positive m.small' (by linarith : 200 ≤ t) m.nonneg
  have hu := (abs_le.mp (rotated_le (exp t) (decayScale β K t) ν (X t))).1
  have hh : shiftMass β K ν t * ‖(X t).1‖ ^ 2 ≤ flux (rotateShift ν) (X t) +
      4 * deriv (fun s ↦ flux (rotateShift ν) (X s)) t := by
    refine (mul_le_mul_of_nonneg_left (mass_lower _) (shiftMass_nonneg β K ν t)).trans ?_
    rw [shiftMass_eq]
    unfold energy at he hu
    linarith only [he, hu, mass_nonneg (X t).2, mass_nonneg (X t).1,
      mul_nonneg (sq_nonneg (exp t)) (sq_nonneg ‖(X t).1.1‖),
      mul_nonneg (mul_nonneg (norm_nonneg ν) (sq_nonneg (exp t))) (mass_nonneg (X t).1)]
  have hw : exp ((t - N) / 4) * (exp t * ‖(X t).1‖) ^ 2 =
      tailWeight N t * (shiftMass β K ν t * ‖(X t).1‖ ^ 2) := by
    have hc : exp (2 * (N + 100)) * shiftMass β K ν t = exp t ^ 2 := by
      rw [shiftMass_cutoff m.wave, ← exp_add, sq, ← exp_add, hN]
      congr 1
      ring
    rw [tailWeight, mul_pow, ← hc]
    ring
  rw [hw, (m.tailFlux_deriv t N).deriv]
  linarith only [mul_le_mul_of_nonneg_left hh (tailWeight_pos N t).le]

end ExteriorSolution

private def majorant (ν : ℂ) (X : ℝ → State) (N t : ℝ) :=
  1600 * (tailFlux ν X N t - exp (-((t - N) / 4)))

private theorem majorant_bound (x : ExteriorSolution .primal β K F Φ ν X)
    (ht : 400 ≤ t) (hN : N = cutoff β K ν - 100) :
    400 * (exp t * ‖(X t).1‖) ≤ 1600 * (deriv (tailFlux ν X N) t + exp (-((t - N) / 4)) / 4) := by
  let a := exp t * ‖(X t).1‖
  let u := (t - N) / 4
  have he : a ≤ exp u * a ^ 2 + exp (-u) := by
    have hu := mul_nonneg (exp_pos u).le (sq_nonneg (a - exp (-u)))
    have hh : exp u * exp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linarith only [hu, congrArg (fun r ↦ r * a) hh, congrArg (fun r ↦ r * exp (-u)) hh,
      mul_nonneg (exp_pos u).le (sq_nonneg a), exp_pos (-u)]
  linarith only [he, x.tailFlux_lower ht hN]

theorem VanishingPairing.tail_bound (p : VanishingPairing Z X P)
    (z : ExteriorSolution .transpose β K F Φ 0 Z) (x : ExteriorSolution .primal β K F Φ ν X)
    (hx : Admissible X) (hN : 401 ≤ N) (hu : N = cutoff β K ν - 100) :
    ‖P N‖ ≤ 1 + 1600 * (800 * exp 202 + 1) := by
  obtain ⟨b, hb, hNb⟩ := ((p.right 1 zero_lt_one).and_eventually (eventually_ge_atTop N)).exists
  have he : ‖P b - P N‖ ≤ majorant ν X N b - majorant ν X N N := by
    refine norm_sub_le_increment hNb fun t ht ↦ ?_
    have ht' : 400 ≤ t := by linarith [ht.1]
    have hd : HasDerivAt (fun s ↦ exp (-((s - N) / 4))) (-(exp (-((t - N) / 4)) / 4)) t := by
      apply ((((hasDerivAt_id' t).sub_const N).div_const 4).fun_neg.exp).congr_deriv
      ring
    refine ⟨_, _, p.derivative t, (((x.tailFlux_deriv t N).differentiableAt.hasDerivAt.fun_sub
      hd).const_mul 1600), ?_⟩
    rw [sub_neg_eq_add, norm_mul, norm_pow, Complex.norm_real, norm_eq_abs, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (dot_bound _ _) (sq_nonneg _)).trans
      (le_trans ?_ (majorant_bound x ht' hu))
    linarith only [mul_le_mul_of_nonneg_right (z.position ht')
      (mul_nonneg (exp_pos t).le (norm_nonneg (X t).1))]
  have hh : tailFlux ν X N b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (tailWeight_pos _ _).le
    (x.equation.rotated_nonpos x.profile x.positive x.small' x.nonneg hx (by linarith))
  unfold majorant at he
  rw [sub_self, zero_div, neg_zero, exp_zero] at he
  have ha := norm_sub_norm_le (P N) (P b)
  rw [norm_sub_rev] at ha
  linarith only [he, hh, ha, hb, x.tailFlux_start hN, exp_pos (-((b - N) / 4))]

end SpiralWave.CGL.Core.Translation
