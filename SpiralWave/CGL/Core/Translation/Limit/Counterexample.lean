/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Limit.Normalization

/-! # Reduction of the translation test to a family with vanishing pairing -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate
open Filter Set
open scoped Topology

private theorem choose_eventually {E : Type*} [Nonempty E] {l : Filter ℝ} {p : ℝ → E → Prop}
    (h : ∀ᶠ β in l, ∃ y, p β y) : ∃ f : ℝ → E, ∀ᶠ β in l, p β (f β) :=
  ⟨fun β ↦ Classical.epsilon (p β), h.mono fun _ hy ↦ Classical.epsilon_spec hy⟩

private theorem pairing_of_failure {β K : ℝ} {F Φ : ℝ → ℝ} {ν c : ℂ} {X Z : ℝ → State}
    (h : IsRadialProfile β K F Φ) (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 12)
    (hf : Failure β K F Φ ν X) (hz : SignedSolution .transpose β K F Φ 0 Z)
    (hc : c ≠ 0) (hn : ((c • X) 0).1.2 ≠ 0) :
    ∃ P, VanishingPairing Z (c • X) P := by
  rcases hf.defect with he | ⟨d, Y, hd, hy, my⟩
  · exact (hn (by simp [he])).elim
  refine vanishing_pairing h hb hs hz.equation hz.signs (hf.admissible.smul c)
    hy (div_ne_zero hd hc) ?_
  simpa only [Pi.smul_apply, Prod.smul_fst, ← mul_smul, div_mul_cancel₀ _ hc] using! my

theorem counterexample {k : ℝ → ℝ} {F Φ : ℝ → ℝ → ℝ}
    (h : ∀ᶠ β in 𝓝 0, IsRadialProfile β (k β) (F β) (Φ β))
    (hf : ¬∀ᶠ β in 𝓝[≠] 0, TranslationCriterion β (k β) (F β) (Φ β)) :
    ∃ (l : Filter ℝ) (ν : ℝ → ℂ) (X Z : ℝ → ℝ → State) (P : ℝ → ℝ → ℂ),
      l.NeBot ∧ l ≤ 𝓝[≠] 0 ∧ Branch l k F Φ .primal ν X ∧ Branch l k F Φ .transpose 0 Z ∧
      (∀ᶠ β in l, Admissible (X β)) ∧ ∀ᶠ β in l, VanishingPairing (Z β) (X β) (P β) := by
  have he := frequently_iff_neBot.mp (not_eventually.mp hf)
  obtain ⟨l, hl⟩ := @Ultrafilter.exists_le ℝ _ he
  have hl' : (l : Filter ℝ) ≤ 𝓝[≠] (0 : ℝ) := hl.trans inf_le_left
  have hu : ∀ᶠ β in (l : Filter ℝ), ¬TranslationCriterion β (k β) (F β) (Φ β) :=
    le_principal_iff.mp (hl.trans inf_le_right)
  have hh := h.filter_mono (hl'.trans nhdsWithin_le_nhds)
  have hb := small_parameters hl'
  have ha : ∀ᶠ β in (l : Filter ℝ), ∃ x : ℂ × (ℝ → State), Failure β (k β) (F β) (Φ β) x.1 x.2 := by
    filter_upwards [hh, hb, hu] with β hβ hs hn
    obtain ⟨ν, X, hx⟩ := failure hβ hs.1 hs.2 hn
    exact ⟨(ν, X), hx⟩
  obtain ⟨x, hx⟩ := choose_eventually ha
  have hd : ∀ᶠ β in (l : Filter ℝ), ∃ Z : ℝ → State,
      ‖Z 0‖ = 1 ∧ SignedSolution .transpose β (k β) (F β) (Φ β) 0 Z := by
    filter_upwards [hh, hb] with β hβ hs
    obtain ⟨Z, hz, mz, sz⟩ := transpose_exists hβ hs.1 hs.2
    exact ⟨Z, hz, mz, le_rfl, sz⟩
  obtain ⟨z, hz⟩ := choose_eventually hd
  let ν := fun β ↦ (x β).1
  obtain ⟨c, hc, hX⟩ := normalize (side := .primal) (ν := ν) (X := fun β ↦ (x β).2)
    h hl' (hx.mono fun _ hi ↦ ⟨hi.bound, hi.unit, hi.mode⟩)
  obtain ⟨d, _, hZ⟩ := normalize (side := .transpose) (ν := 0) (X := z)
    h hl' (hz.mono fun _ hi ↦ ⟨by norm_num, hi⟩)
  let X := fun β ↦ c • (x β).2
  let Z := fun β ↦ d • z β
  have hn : ∀ᶠ β in (l : Filter ℝ), (X β 0).1.2 ≠ 0 :=
    (local_pointwise hX.convergence 0).fst_nhds.snd_nhds.eventually
      (eventually_ne_nhds (Vortex.direction_phase h.self_of_nhds .primal 0))
  have hp : ∀ᶠ β in (l : Filter ℝ), ∃ P, VanishingPairing (Z β) (X β) P := by
    filter_upwards [hh, hb, hx, hn, hZ.solutions] with β hβ hs h₁ h₂ h₃
    exact pairing_of_failure hβ hs.1 hs.2 h₁ h₃ hc h₂
  obtain ⟨P, hP⟩ := choose_eventually hp
  exact ⟨l, ν, X, Z, P, inferInstance, hl', hX, hZ, hx.mono fun _ hi ↦ hi.admissible.smul _, hP⟩

end SpiralWave.CGL.Core.Translation
