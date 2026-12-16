/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Lagrange

/-! # Squared mass and energy flux of a translation mode -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open Complex
open scoped ComplexConjugate

def mass (x : Pair) : ℝ := ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2

def herm (x y : Pair) : ℂ := conj x.1 * y.1 + conj x.2 * y.2

def flux (ζ : ℂ) (X : State) : ℝ := (ζ * herm X.1 X.2).re

def rotateShift (ν : ℂ) := if ν.im = 0 then (1 : ℂ) else if 0 < ν.im then 1 - I else 1 + I

theorem rotateShift_re (ν : ℂ) : (rotateShift ν).re = 1 := by
  unfold rotateShift
  split_ifs <;> simp

theorem rotateShift_norm (ν : ℂ) : ‖rotateShift ν‖ ≤ 2 := by
  unfold rotateShift
  split_ifs
  · norm_num
  · simpa [one_add_one_eq_two] using norm_sub_le (1 : ℂ) I
  simpa [one_add_one_eq_two] using norm_add_le (1 : ℂ) I

theorem rotateShift_lower {ν : ℂ} (hν : 0 ≤ ν.re) : ‖ν‖ ≤ (rotateShift ν * ν).re := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_nonneg hν]
  unfold rotateShift
  split_ifs with h h'
  · simp [h]
  · simp [mul_re, abs_of_pos h']
  simp [mul_re, abs_of_nonpos (not_lt.mp h'), sub_eq_add_neg]

theorem mass_nonneg (x : Pair) : 0 ≤ mass x := by unfold mass; positivity

theorem mass_lower (x : Pair) : ‖x‖ ^ 2 ≤ mass x := by
  rw [Prod.norm_def, mass]
  rcases max_choice ‖x.1‖ ‖x.2‖ with h | h <;> rw [h] <;> linarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]

theorem mass_upper (x : Pair) : mass x ≤ 2 * ‖x‖ ^ 2 := by
  rw [mass, two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le x) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le x) 2)

theorem herm_self (x : Pair) : herm x x = ↑(mass x) := by
  simp only [herm, mass, conj_mul', ofReal_add, ofReal_pow]

theorem herm_bound (x y : Pair) : ‖herm x y‖ ≤ ‖x.1‖ * ‖y.1‖ + ‖x.2‖ * ‖y.2‖ := by
  unfold herm
  refine (norm_add_le _ _).trans ?_
  simp

theorem herm_le (x y : Pair) : ‖herm x y‖ ≤ 2 * ‖x‖ * ‖y‖ := by
  refine (herm_bound x y).trans ?_
  rw [mul_assoc, two_mul]
  gcongr <;> first | exact norm_fst_le _ | exact norm_snd_le _

theorem flux_le (ζ : ℂ) (X : State) : |flux ζ X| ≤ ‖ζ‖ * (2 * ‖X.1‖ * ‖X.2‖) := by
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (herm_le _ _) (norm_nonneg _)

theorem flux_sq (ζ : ℂ) (X : State) {q : ℝ} (hq : 0 ≤ q) :
    2 * q * |flux ζ X| ≤ ‖ζ‖ * (mass X.2 + q ^ 2 * mass X.1) := by
  have he := abs_re_le_norm (ζ * herm X.1 X.2)
  rw [norm_mul] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * q)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold mass
  linarith only [mul_le_mul_of_nonneg_left (herm_bound X.1 X.2) hq,
    sq_nonneg (q * ‖X.1.1‖ - ‖X.2.1‖), sq_nonneg (q * ‖X.1.2‖ - ‖X.2.2‖)]

variable {X : ℝ → State} {v : State} {t : ℝ}

theorem flux_deriv (ζ : ℂ) (hd : HasDerivAt X v t) :
    HasDerivAt (fun s ↦ flux ζ (X s))
      (ζ * (herm v.1 (X t).2 + herm (X t).1 v.2)).re t := by
  obtain ⟨ha, hc, hp, hs⟩ := state_deriv hd
  have ha' : HasDerivAt (fun s ↦ conj (X s).1.1) (conj v.1.1) t :=
    conjCLE.hasFDerivAt.comp_hasDerivAt t ha
  have hc' : HasDerivAt (fun s ↦ conj (X s).1.2) (conj v.1.2) t :=
    conjCLE.hasFDerivAt.comp_hasDerivAt t hc
  apply reCLM.hasFDerivAt.comp_hasDerivAt
  apply ((((ha'.fun_mul hp).fun_add (hc'.fun_mul hs))).const_mul ζ).congr_deriv
  unfold herm
  ring

theorem mass_deriv (hd : HasDerivAt X v t) :
    HasDerivAt (fun s ↦ mass (X s).1) (2 * (herm (X t).1 v.1).re) t := by
  obtain ⟨ha, hc, _, _⟩ := state_deriv hd
  apply (ha.norm_sq.fun_add hc.norm_sq).congr_deriv
  simp only [herm, add_re, real_inner_eq_re_inner ℂ, RCLike.inner_apply,
    RCLike.re_to_complex, mul_comm _ (conj _)]
  ring

end SpiralWave.CGL.Core.Translation
