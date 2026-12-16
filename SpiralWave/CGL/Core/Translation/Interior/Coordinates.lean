/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Energy

/-! # Coordinates at the origin and the angular operator -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open Complex
open scoped ComplexConjugate
open LogRadius

def shear (side : Side) (β : ℝ) (x : Pair) : Pair :=
  match side with
  | .primal => (x.1, x.2 + β * x.1)
  | .transpose => (x.1 - β * x.2, x.2)

def frame (side : Side) (β H : ℝ) (X : State) : State :=
  (shear side β X.1, shear side β (X.2 + (H : ℂ) • X.1))

def slope (β : ℝ) (F : ℝ → ℝ) (t : ℝ) := (1 + β ^ 2) * logSlope F t

def interior (side : Side) (β : ℝ) (F : ℝ → ℝ) (X : ℝ → State) (t : ℝ) :=
  frame side β (slope β F t) (X t)

def angular (side : Side) (x : Pair) : Pair :=
  match side with
  | .primal => (2 * x.1 + 2 * I * x.2, 2 * x.2 - 2 * I * x.1)
  | .transpose => (2 * x.1 - 2 * I * x.2, 2 * x.2 + 2 * I * x.1)

variable {β K : ℝ} {F Φ : ℝ → ℝ} {X : ℝ → State} {side : Side}

theorem shear_bound (side : Side) (hb : |β| ≤ 1) (x : Pair) :
    ‖shear side β x‖ ≤ 2 * ‖x‖ := by
  have he (z : ℂ) : ‖(β : ℂ) * z‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  have hu := norm_fst_le x
  have hv := norm_snd_le x
  cases side <;> rw [Prod.norm_def (shear _ _ _), max_le_iff] <;> simp only [shear]
  · constructor
    · linarith [norm_nonneg x]
    exact (norm_add_le _ _).trans (by linarith [he x.1])
  constructor
  · exact (norm_sub_le _ _).trans (by linarith [he x.2])
  linarith [norm_nonneg x]

theorem shear_inverse (side : Side) (β : ℝ) (x : Pair) :
    shear side (-β) (shear side β x) = x := by
  cases side <;> ext1 <;> simp only [shear, ofReal_neg] <;> ring

theorem shear_lower (side : Side) (hb : |β| ≤ 1) (x : Pair) : ‖x‖ ≤ 2 * ‖shear side β x‖ := by
  simpa only [shear_inverse] using shear_bound side
    (by rwa [abs_neg] : |-β| ≤ 1) (shear side β x)

theorem frame_bracket (β H : ℝ) (Z X : State) :
    bracket (frame .transpose β H Z) (frame .primal β H X) = bracket Z X := by
  simp only [bracket, dot, frame, shear, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

theorem frame_injective (side : Side) (β H : ℝ) (X : State) (h : frame side β H X = 0) : X = 0 := by
  have h₁ := congrArg (fun x : State ↦ shear side (-β) x.1) h
  have h₂ := congrArg (fun x : State ↦ shear side (-β) x.2) h
  have he : shear side (-β) 0 = 0 := by cases side <;> simp [shear]
  simp only [frame, shear_inverse, Prod.fst_zero, Prod.snd_zero, he] at h₁ h₂
  rw [h₁, smul_zero, add_zero] at h₂
  exact Prod.ext h₁ h₂

theorem slope_bound (h : IsRadialProfile β K F Φ) (hb : |β| ≤ 1 / 65536) (t : ℝ) :
    |slope β F t| ≤ 8 := by
  unfold slope
  rw [abs_of_nonneg (mul_nonneg (by positivity) (h.slope_nonneg _))]
  exact (mul_le_mul (by nlinarith [abs_nonneg β, sq_abs β] : 1 + β ^ 2 ≤ 2)
    (h.logSlope_le_four hb t) (h.slope_nonneg t) zero_le_two).trans (by norm_num)

theorem angular_nonneg (side : Side) (x : Pair) {ζ : ℂ} (hz : ζ.re = 1) :
    0 ≤ (ζ * herm x (angular side x)).re := by
  have he : herm x (angular side x) = ↑(2 * ‖x.1 +
      (match side with | .primal => I | .transpose => -I) * x.2‖ ^ 2 : ℝ) := by
    rw [ofReal_mul, ofReal_ofNat, ofReal_pow, ← conj_mul']
    cases side <;> simp only [herm, angular, map_add, map_neg, map_mul, conj_I] <;>
      ring_nf <;> rw [I_sq] <;> ring
  rw [he, re_mul_ofReal, hz]
  positivity

theorem interior_deriv {t H' : ℝ} {v : State} (hx : HasDerivAt X v t)
    (hs : HasDerivAt (slope β F) H' t) (side : Side) :
    HasDerivAt (interior side β F X)
      (shear side β v.1, shear side β (v.2 + (H' : ℂ) • (X t).1 +
        (slope β F t : ℂ) • v.1)) t := by
  obtain ⟨ha, hc, hp, hu⟩ := state_deriv hx
  have hd := hp.fun_add (hs.ofReal_comp.fun_mul ha)
  have he := hu.fun_add (hs.ofReal_comp.fun_mul hc)
  cases side
  · apply ((ha.prodMk (hc.fun_add (ha.const_mul (β : ℂ)))).prodMk
      (hd.prodMk (he.fun_add (hd.const_mul (β : ℂ))))).congr_deriv
    simp only [shear, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, add_assoc]
  apply (((ha.fun_sub (hc.const_mul (β : ℂ))).prodMk hc).prodMk
    ((hd.fun_sub (he.const_mul (β : ℂ))).prodMk he)).congr_deriv
  simp only [shear, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, add_assoc]

end SpiralWave.CGL.Core.Translation
