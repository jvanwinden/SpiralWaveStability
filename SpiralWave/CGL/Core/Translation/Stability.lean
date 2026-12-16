/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Limit.Counterexample
public import SpiralWave.CGL.Core.Translation.Overlap.Initial
public import SpiralWave.CGL.Core.Translation.Overlap.Lower
public import SpiralWave.CGL.Core.Translation.Propagation.Tail

/-! # Stability of the first angular mode -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate
open Filter Set
open scoped Topology

private theorem Branch.position_bound {l : Filter ℝ} {k : ℝ → ℝ} {F Φ : ℝ → ℝ → ℝ} {side : Side}
    {ν : ℝ → ℂ} {X : ℝ → ℝ → State} (m : Branch l k F Φ side ν X)
    (h : ∀ᶠ β in 𝓝 0, IsRadialProfile β (k β) (F β) (Φ β)) (hl : l ≤ 𝓝[≠] 0) :
    ∃ B > (0 : ℝ), ∀ᶠ β in l, ∀ t, ‖(X β t).1‖ ≤ B := by
  have hh := h.self_of_nhds
  have ha : Continuous (Vortex.height (F 0)) := continuous_iff_continuousAt.mpr fun t ↦
    (Vortex.height_deriv hh t).continuousAt
  have hp : Continuous (logSlope (F 0)) := continuous_iff_continuousAt.mpr fun t ↦
    (hh.slope_deriv t).continuousAt
  have hc : Continuous (fun t ↦ (Vortex.direction side (F 0) t).1) := by
    simp only [Vortex.direction]
    fun_prop
  refine uniform_position_bound (b := id) (k := k) (F := F) (Φ := Φ) (side := side) (ν := ν)
    hc m.convergence ?_
  filter_upwards [m.exterior h hl] with β hm
  exact ⟨hm.profile, hm.positive, hm.small', hm.toSignedSolution⟩

private theorem VanishingPairing.left_bound {Z X : ℝ → State} {P : ℝ → ℂ}
    (p : VanishingPairing Z X P) {B C : ℝ} (hb : 0 < B) (hc : 0 < C)
    (hZ : ∀ t, ‖(Z t).1‖ ≤ B) (hX : ∀ t, ‖(X t).1‖ ≤ C) :
    ‖P 400‖ ≤ 1 + B * C * exp 400 ^ 2 := by
  obtain ⟨a, ha, ha'⟩ := ((p.left 1 zero_lt_one).and_eventually (eventually_le_atBot 400)).exists
  have he : ‖P 400 - P a‖ ≤ B * C * exp 400 ^ 2 - B * C * exp a ^ 2 := by
    refine norm_sub_le_increment (U := fun t ↦ B * C * exp t ^ 2) ha' fun t _ ↦ ?_
    refine ⟨_, _, p.derivative t, ((hasDerivAt_exp t).fun_pow 2).const_mul _, ?_⟩
    rw [norm_mul, norm_pow, Complex.norm_real, norm_eq_abs, abs_of_pos (exp_pos _)]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have hu := (dot_bound (Z t).1 (X t).1).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hZ t) zero_le_two) (hX t) (norm_nonneg _) (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (exp t))]
  linarith only [he, ha, norm_sub_norm_le (P 400) (P a), show 0 ≤ B * C * exp a ^ 2 by positivity]

theorem eventual_criterion {k : ℝ → ℝ} {F Φ : ℝ → ℝ → ℝ}
    (h : ∀ᶠ β in 𝓝 0, IsRadialProfile β (k β) (F β) (Φ β)) :
    ∀ᶠ β in 𝓝[≠] 0, TranslationCriterion β (k β) (F β) (Φ β) := by
  by_contra hf
  obtain ⟨l, ν, X, Z, P, hn, hl, mx, mz, hx, hp⟩ := counterexample h hf
  obtain ⟨B, hb, hB⟩ := mz.position_bound h hl
  obtain ⟨C, hc, hC⟩ := mx.position_bound h hl
  let L := 1 + B * C * exp 400 ^ 2
  let R := 1 + 1600 * (800 * exp 202 + 1)
  have he : ∀ᶠ β in l, 401 ≤ cutoff β (k β) (ν β) - 100 ∧
      L + R + 202 < (cutoff β (k β) (ν β) - 100 - 400) / 5 := by
    filter_upwards [(mx.cutoff_limit h hl).eventually
      (eventually_gt_atTop (max 501 (5 * (L + R + 202) + 500)))] with β ht
    rw [max_lt_iff] at ht
    constructor <;> linarith only [ht.1, ht.2]
  suffices hh : ∀ᶠ _ in l, False from hh.exists.choose_spec
  filter_upwards [he, mz.exterior h hl, mx.exterior h hl, mz.initial h hl, mx.initial h hl,
    hB, hC, hx, hp] with β ht z x hz₀ hx₀ hZ hX hA p
  let N := cutoff β (k β) (ν β) - 100
  have h₁ : ‖P β 400‖ ≤ L := p.left_bound hb hc hZ hX
  have h₂ : ‖P β N‖ ≤ R := p.tail_bound z x hA ht.1 rfl
  have h₃ := p.overlap_lower z x hz₀ hx₀ ((by norm_num : (400 : ℝ) ≤ 401).trans ht.1) le_rfl
  linarith only [ht.2, h₁, h₂, h₃, norm_sub_le (P β N) (P β 400)]

theorem eventual_stability {k : ℝ → ℝ} {F Φ : ℝ → ℝ → ℝ}
    (h : ∀ᶠ β in 𝓝 0, IsRadialProfile β (k β) (F β) (Φ β)) :
    ∀ᶠ β in 𝓝[≠] 0, StableMode β (F β) (Φ β) (|β * k β| / 4) 1 := by
  filter_upwards [eventual_criterion h, h.filter_mono nhdsWithin_le_nhds,
    small_parameters le_rfl] with β ht hβ hs
  exact stable_translation hβ hs.1 (by linarith [hs.2]) ht

end SpiralWave.CGL.Core.Translation
