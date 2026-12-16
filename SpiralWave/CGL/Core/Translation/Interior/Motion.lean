/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Interior.Coordinates

/-! # The translation equations in the frame at the origin -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open Complex
open scoped ComplexConjugate
open LogRadius

def Coeff.velocity (B : Coeff) (x : Pair) : Pair := (B.d * x.1, B.u * x.1)

def Coeff.drag (B : Coeff) (p : Pair) : Pair := (-(B.e * p.1 + B.v * p.2), 0)

def residual (side : Side) (a b c d : ℝ) (x : Pair) : Pair :=
  match side with
  | .primal => (a * x.1 + b * x.2, c * x.1 + d * x.2)
  | .transpose => (a * x.1 + c * x.2, b * x.1 + d * x.2)

def remainder (side : Side) (β K : ℝ) (F Φ : ℝ → ℝ) (t : ℝ) : Pair → Pair :=
  let w := twist Φ t
  let r := Real.exp t
  let Y := momentum β F Φ t
  let h := 1 + β ^ 2
  let V := (β * K) ^ 2 * r ^ 2 + h * (w ^ 2 - r ^ 2 * (1 - amp F t ^ 2))
  residual side (V + 2 * r ^ 2 * amp F t ^ 2 - 4 * h * w ^ 2 - 4 * β * w * Y)
    (-(2 * w * Y)) (-(2 * h * (coupling β K F Φ t + w * Y))) V

def acceleration (side : Side) (β K : ℝ) (F Φ : ℝ → ℝ) (t : ℝ) (X : State) :=
  let B := coeff side β K F Φ t
  remainder side β K F Φ t X.1 + B.drag X.2 + (slope β F t : ℂ) • B.velocity X.1

variable {β K : ℝ} {F Φ : ℝ → ℝ} {X : ℝ → State} {side : Side} {ν : ℂ} {f : ℝ → Pair}

private def singular (side : Side) (β : ℝ) (x : Pair) : Pair :=
  let u := 2 + 2 * I * β
  let v := 2 - 2 * I * β
  let b := 2 * I
  let c := -2 * I * (1 + (β : ℂ) ^ 2)
  match side with
  | .primal => (u * x.1 + b * x.2, c * x.1 + v * x.2)
  | .transpose => (u * x.1 + c * x.2, b * x.1 + v * x.2)

private theorem shear_singular (side : Side) (β : ℝ) (x : Pair) :
    shear side β (singular side β x) = angular side (shear side β x) := by
  cases side <;> ext1 <;> simp only [singular, angular, shear] <;> ring

private theorem leading (side : Side) (β K : ℝ) (F Φ : ℝ → ℝ) (t : ℝ) (x : Pair) :
    let B := coeff side β K F Φ t
    let H' := (1 + β ^ 2) * (potential F Φ t - logSlope F t ^ 2)
    (B.U * x.1 + B.R * x.2, B.S * x.1 + B.V * x.2) +
      Complex.ofReal (H' + slope β F t ^ 2) • x =
      singular side β x + remainder side β K F Φ t x := by
  cases side <;> ext1 <;>
    simp only [coeff, entries, Coeff.transpose, slope, potential, singular, remainder, residual,
      phase_potential, coupling, momentum, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, ofReal_add, ofReal_sub, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one,
      ofReal_ofNat] <;> ring

private theorem shear_add (x y : Pair) :
    shear side β (x + y) = shear side β x + shear side β y := by
  cases side <;> ext1 <;> simp only [shear, Prod.fst_add, Prod.snd_add] <;> ring

private theorem shear_smul (c : ℂ) (x : Pair) : shear side β (c • x) = c • shear side β x := by
  cases side <;> ext1 <;> simp only [shear, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem Solution.motion (m : Solution side β K F Φ ν X f) (h : IsRadialProfile β K F Φ) (t : ℝ) :
    let Y := interior side β F X t
    let B := coeff side β K F Φ t
    HasDerivAt (interior side β F X)
      (Y.2 + shear side β (B.velocity (X t).1),
        angular side Y.1 + (ν * (Real.exp t : ℂ) ^ 2) • Y.1 +
          shear side β (acceleration side β K F Φ t (X t)) +
          (Real.exp t : ℂ) ^ 2 • shear side β (f t)) t := by
  intro Y B
  apply (interior_deriv (m t) ((h.slope_deriv t).const_mul (1 + β ^ 2)) side).congr_deriv
  have he : B.H = slope β F t := by cases side <;> rfl
  change _ = ((shear side β _ + _), angular side (shear side β (X t).1) + _ + _ + _)
  ext1
  · rw [← shear_add]
    apply congrArg (shear side β)
    change (B.operator _ _ + forcing f t).1 = _
    rw [Coeff.operator_apply]
    ext1 <;> simp only [forcing, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Coeff.velocity, he, add_zero, ofReal_add, smul_eq_mul]
    ring
  change (shear side β _) = angular side (shear side β (X t).1) +
    (ν * (Real.exp t : ℂ) ^ 2) • shear side β (X t).1 + _ + _
  rw [← shear_singular, ← shear_smul, ← shear_smul, ← shear_add, ← shear_add, ← shear_add]
  apply congrArg (shear side β)
  rw [acceleration]
  have hl := leading side β K F Φ t (X t).1
  simp only [matrix, Coeff.operator_apply, Coeff.velocity, Coeff.drag, forcing, Prod.mk_add_mk, add_zero]
  have he' : (coeff side β K F Φ t).H = slope β F t := he
  ext1
  · have hh := congrArg Prod.fst hl
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, he', ofReal_add,
      ofReal_pow] at hh ⊢
    linear_combination hh
  have hh := congrArg Prod.snd hl
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, he', ofReal_add,
    ofReal_pow] at hh ⊢
  linear_combination hh

end SpiralWave.CGL.Core.Translation
