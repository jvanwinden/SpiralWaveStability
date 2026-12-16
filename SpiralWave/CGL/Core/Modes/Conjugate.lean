/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Modes.Classification

/-! # Conjugation of the radial systems -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core
open Complex Function
open scoped ComplexConjugate

variable {β η : ℝ} {F Φ : ℝ → ℝ} {n : ℤ} {ν : ℂ} {x y f g : ℝ → ℂ}

private theorem deriv_conj (hx : Differentiable ℝ x) :
    deriv (conj ∘ x) = conj ∘ deriv x := by
  funext t
  exact (conjCLE.hasFDerivAt.comp_hasDerivAt t (hx t).hasDerivAt).deriv

private theorem diagonal_conj (hx : ContDiff ℝ 2 x) (t : ℝ) :
    diagonal F Φ (-n) (conj ν) (conj ∘ x) t = conj (diagonal F Φ n ν x t) := by
  have hd : ContDiff ℝ 1 (deriv x) := hx.deriv'
  simp only [diagonal, deriv_conj (hx.differentiable (by decide)),
    deriv_conj (hd.differentiable one_ne_zero), comp_apply, Int.cast_neg, neg_sq, map_sub,
    map_mul, map_add, map_pow, map_intCast, conj_ofReal]

private theorem transport_conj (hx : ContDiff ℝ 2 x) (t : ℝ) :
    transport F Φ (-n) (conj ∘ x) t = conj (transport F Φ n x t) := by
  simp only [transport, deriv_conj (hx.differentiable (by decide)), comp_apply, Int.cast_neg,
    map_mul, map_add, map_neg, map_sub, conj_ofReal, map_intCast, conj_I, mul_neg, neg_mul]

theorem IsMode.conjugate (m : IsMode β F Φ n ν x y f g) :
    IsMode β F Φ (-n) (conj ν) (conj ∘ x) (conj ∘ y) (conj ∘ f) (conj ∘ g) := by
  refine ⟨conjCLE.contDiff.comp m.radial, conjCLE.contDiff.comp m.tangent, ?_, ?_⟩
  · intro t
    rw [diagonal_conj m.radial, transport_conj m.tangent]
    simpa only [map_mul, map_pow, map_sub, map_ofNat, conj_ofReal, comp_apply] using
      congrArg conj (m.first t)
  intro t
  rw [diagonal_conj m.tangent, transport_conj m.radial]
  simpa only [map_mul, map_pow, map_sub, map_add, map_ofNat, conj_ofReal, comp_apply] using
    congrArg conj (m.second t)

theorem Growth.conjugate (hg : Growth η x y) : Growth η (conj ∘ x) (conj ∘ y) := by
  simpa only [Growth, comp_apply, norm_conj]

theorem stable_negative_one (h : StableMode β F Φ η 1) : StableMode β F Φ η (-1) := by
  intro ν x y hν hg m
  have hm := m.conjugate
  have hz : conj ∘ (0 : ℝ → ℂ) = 0 := by funext t; simp
  rw [neg_neg, hz] at hm
  obtain ⟨⟨d, hx, hy⟩, hchain⟩ := h (conj ν) _ _ hν hg.conjugate hm
  constructor
  · refine ⟨conj d, ?_, ?_⟩
    · funext t
      simpa [symmetryX] using congrArg conj (congrFun hx t)
    funext t
    simpa [symmetryY, -ofReal_exp, neg_div] using congrArg conj (congrFun hy t)
  intro u v huv hm'
  have he := hm'.conjugate
  rw [neg_neg] at he
  obtain ⟨hx', hy'⟩ := hchain _ _ huv.conjugate he
  exact ⟨funext fun t ↦ by simpa using congrArg conj (congrFun hx' t),
    funext fun t ↦ by simpa using congrArg conj (congrFun hy' t)⟩

end SpiralWave.CGL.Core
