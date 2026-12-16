/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import Mathlib

/-! # Comparison of primitives on an interval -/

public section

namespace SpiralWave
open Set
open scoped InnerProductSpace

theorem exists_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℝ → E} (hu : Continuous u) :
    ∃ U : ℝ → E, ∀ t, HasDerivAt U (u t) t :=
  ⟨_, fun t ↦ (hu.integral_hasStrictDerivAt 0 t).hasDerivAt⟩

theorem increment_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ x y, HasDerivAt f x t ∧ HasDerivAt g y t ∧ x ≤ y) :
    f b - f a ≤ g b - g a := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      ∃ z, HasDerivAt (fun s ↦ g s - f s) z t ∧ 0 ≤ z := by
    obtain ⟨x, y, hx, hy, he⟩ := h t ht
    exact ⟨_, hy.fun_sub hx, sub_nonneg.mpr he⟩
  have hm : MonotoneOn (fun s ↦ g s - f s) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht ↦ (hd t ht).choose_spec.1.continuousAt.continuousWithinAt) ?_ ?_
    · exact fun t ht ↦ (hd t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    intro t ht
    obtain ⟨z, hz, he⟩ := hd t (interior_subset ht)
    rwa [hz.deriv]
  linarith only [hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]

/-- The Cauchy--Schwarz bound for increments given a primitive of
a pointwise majorant of the squared speed. -/
theorem norm_sub_sq_le_increment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℝ → E} {U : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ v u, HasDerivAt x v t ∧ HasDerivAt U u t ∧ ‖v‖ ^ 2 ≤ u) :
    ‖x b - x a‖ ^ 2 ≤ (b - a) * (U b - U a) := by
  rcases hab.eq_or_lt with he | hl
  · simp [he]
  let w := x b - x a
  let f (t : ℝ) := 2 * (b - a) * ⟪w, x t⟫_ℝ
  let g (t : ℝ) := ‖w‖ ^ 2 * t + (b - a) ^ 2 * U t
  have he : f b - f a ≤ g b - g a := by
    refine increment_le hab fun t ht ↦ ?_
    obtain ⟨v, u, hv, hu, hs⟩ := h t ht
    refine ⟨_, _, (((hasDerivAt_const t w).inner ℝ hv).const_mul _),
      (((hasDerivAt_id' t).const_mul _).fun_add (hu.const_mul _)), ?_⟩
    rw [inner_zero_left, add_zero]
    linarith only [sq_nonneg (‖w‖ - (b - a) * ‖v‖),
      mul_le_mul_of_nonneg_left (abs_le.mp (abs_real_inner_le_norm w v)).2 (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_left hs (sq_nonneg (b - a))]
  unfold f g at he
  rw [← mul_sub, ← inner_sub_right, show x b - x a = w from rfl, real_inner_self_eq_norm_sq] at he
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
  change (b - a) * ‖w‖ ^ 2 ≤ _
  linarith only [he]

/-- Control an increment by a primitive of an upper bound on the speed. -/
theorem norm_sub_le_increment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℝ → E} {U : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ v u, HasDerivAt x v t ∧ HasDerivAt U u t ∧ ‖v‖ ≤ u) :
    ‖x b - x a‖ ≤ U b - U a := by
  let w := x b - x a
  by_cases hz : w = 0
  · have he : 0 - (0 : ℝ) ≤ U b - U a := by
      refine increment_le (f := fun _ ↦ 0) hab fun t ht ↦ ?_
      obtain ⟨v, _, _, hu, hv⟩ := h t ht
      exact ⟨_, _, hasDerivAt_const _ _, hu, (norm_nonneg v).trans hv⟩
    rw [sub_zero] at he
    change ‖w‖ ≤ _
    rwa [hz, norm_zero]
  have he : ⟪w, x b⟫_ℝ - ⟪w, x a⟫_ℝ ≤ ‖w‖ * U b - ‖w‖ * U a := by
    refine increment_le (f := fun t ↦ ⟪w, x t⟫_ℝ) (g := fun t ↦ ‖w‖ * U t) hab fun t ht ↦ ?_
    obtain ⟨v, _, hx, hu, hv⟩ := h t ht
    refine ⟨_, _, (hasDerivAt_const _ w).inner ℝ hx, hu.const_mul _, ?_⟩
    rw [inner_zero_left, add_zero]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  rw [← inner_sub_right, show x b - x a = w from rfl, real_inner_self_eq_norm_sq, sq, ← mul_sub] at he
  exact le_of_mul_le_mul_left he (norm_pos_iff.mpr hz)

end SpiralWave
