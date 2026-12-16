/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Growth

/-! # The two tests required of nonzero translation-mode solutions -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation

variable {β K : ℝ} {F Φ : ℝ → ℝ} {ν : ℂ} {X Y : ℝ → State} {side : Side}

theorem shift_as_source (m : Solution .primal β K F Φ ν X 0) :
    Solution .primal β K F Φ 0 X (fun t ↦ ν • (X t).1) := by
  intro t
  apply (m.homogeneous t).congr_deriv
  simp only [matrix, Coeff.operator_apply, zero_mul, forcing]
  ext1
  · exact (add_zero _).symm
  change (_, _) = (_, _) + ((Real.exp t : ℂ) ^ 2 • ν • (X t).1)
  ext1
  · change _ = _ + (Real.exp t : ℂ) ^ 2 * (ν * (X t).1.1)
    ring
  change _ = _ + (Real.exp t : ℂ) ^ 2 * (ν * (X t).1.2)
  ring

/-- The nonzero eigensolutions can be normalized by their phase component
at radius one. The range at shift zero intersects their span trivially. -/
def TranslationCriterion (β K : ℝ) (F Φ : ℝ → ℝ) : Prop :=
  ∀ (ν : ℂ) (X : ℝ → State), 0 ≤ ν.re → Solution .primal β K F Φ ν X 0 → Admissible X →
    X ≠ 0 → (X 0).1.2 ≠ 0 ∧
      ∀ d : ℂ, ∀ Y : ℝ → State, Admissible Y →
        Solution .primal β K F Φ 0 Y (fun t ↦ d • (X t).1) → d = 0

private theorem multiple (h : IsRadialProfile β K F Φ)
    (hb : 0 < |β|) (hs : |β| ≤ 1 / 65536) (ht : TranslationCriterion β K F Φ)
    (m : Solution .primal β K F Φ 0 X 0) (hx : Admissible X) :
    ∃ d : ℂ, X = d • translation β F Φ := by
  let d := (X 0).1.2 / (translation β F Φ 0).1.2
  refine ⟨d, sub_eq_zero.mp ?_⟩
  by_contra hn
  have he := (ht 0 _ le_rfl (Solution.sub m (Solution.smul (translation_solution h) d))
    (hx.sub ((translation_admissible h hb hs).smul d)) hn).1
  apply he
  change (X 0).1.2 - d * (translation β F Φ 0).1.2 = 0
  unfold d
  rw [div_mul_cancel₀ _ (translation_phase_ne h 0), sub_self]

private def lift (β : ℝ) (F Φ : ℝ → ℝ) (x y : ℝ → ℂ) :=
  state β F Φ (weighted β Φ x) (sheared β Φ x y)
    (gradient β F Φ x) (phaseGradient β F Φ x y)

private theorem of_multiple {x y : ℝ → ℂ} {d : ℂ} (h : IsRadialProfile β K F Φ)
    (he : lift β F Φ x y = d • translation β F Φ) :
    x = d • symmetryX F 1 ∧ y = d • symmetryY F Φ 1 := by
  have hv (t : ℝ) := congrArg Prod.fst (congrFun he t)
  have hc (t : ℝ) : (weighted β Φ x t, sheared β Φ x y t) =
      d • (weighted β Φ (symmetryX F 1) t, sheared β Φ (symmetryX F 1) (symmetryY F Φ 1) t) := by
    rw [← translation_position h]
    exact hv t
  have hx (t : ℝ) : x t = d * symmetryX F 1 t := by
    have hh : weighted β Φ x t = d * weighted β Φ (symmetryX F 1) t := congrArg Prod.fst (hc t)
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (scale_pos β Φ t).ne')
    rw [mul_left_comm _ d]
    exact hh
  refine ⟨funext hx, funext fun t ↦ ?_⟩
  have hh : sheared β Φ x y t = d * sheared β Φ (symmetryX F 1) (symmetryY F Φ 1) t :=
    congrArg Prod.snd (hc t)
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (scale_pos β Φ t).ne')
  simp only [sheared, weighted, hx, Pi.smul_apply, smul_eq_mul] at hh ⊢
  linear_combination hh

theorem stable_translation (h : IsRadialProfile β K F Φ)
    (hb : 0 < |β|) (hs : |β| ≤ 1 / 65536) (ht : TranslationCriterion β K F Φ) :
    StableMode β F Φ (|β * K| / 4) 1 := by
  intro ν x y hν hg m
  have hm := m.weighted_system h
  rw [weighted_zero, sheared_zero] at hm
  let X := lift β F Φ x y
  have he : Solution .primal β K F Φ ν X 0 := solution_of_weighted h hm
  have hx : Admissible X := admissible_of_growth h hb hg (fun _ ↦ rfl)
  by_cases hn : X = 0
  · have hh : X = (0 : ℂ) • translation β F Φ := hn.trans (zero_smul _ _).symm
    obtain ⟨hp, hq⟩ := of_multiple h hh
    simp only [zero_smul] at hp hq
    exact ⟨⟨0, by rwa [zero_smul], by rwa [zero_smul]⟩, fun _ _ _ _ ↦ ⟨hp, hq⟩⟩
  have hr := (ht ν X hν he hx hn).2
  have hz : ν = 0 := hr ν X hx (shift_as_source he)
  subst ν
  obtain ⟨d, hd⟩ := multiple h hb hs ht he hx
  refine ⟨⟨d, of_multiple h hd⟩, ?_⟩
  intro u v huv hu
  have hy : Admissible (lift β F Φ u v) := admissible_of_growth h hb huv (fun _ ↦ rfl)
  apply False.elim
  apply one_ne_zero (α := ℂ)
  apply hr 1 _ hy
  simp only [one_smul]
  exact solution_of_weighted h (hu.weighted_system h)

end SpiralWave.CGL.Core.Translation
