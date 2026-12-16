/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Limit.Compactness
public import SpiralWave.CGL.Core.Translation.Criterion
public import SpiralWave.CGL.Core.Translation.Pairing

/-! # Normalizing families of solutions at zero twist -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate
open Filter Set
open scoped Topology

/-- Both normalizations use the same vortex amplitude at radius one.
On the transpose side the sign of the imaginary phase is reversed. -/
structure Branch (l : Filter ℝ) (k : ℝ → ℝ) (F Φ : ℝ → ℝ → ℝ) (side : Side)
    (ν : ℝ → ℂ) (X : ℝ → ℝ → State) : Prop where
  solutions : ∀ᶠ β in l, SignedSolution side β (k β) (F β) (Φ β) (ν β) (X β)
  shift : Tendsto ν l (𝓝 0)
  convergence : TendstoLocallyUniformly X (Vortex.direction side (F 0)) l

section
variable {β K : ℝ} {F Φ : ℝ → ℝ} {X : ℝ → State} {side : Side} {ν : ℂ}

private theorem flux_smul (x : State) (c : ℂ) :
    flux 1 (c • x) = ‖c‖ ^ 2 * flux 1 x := by
  have he : herm (c • x).1 (c • x).2 = ↑(‖c‖ ^ 2) * herm x.1 x.2 := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    simp only [herm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]
    ring
  rw [flux, flux, one_mul, one_mul, he, Complex.re_ofReal_mul]

private theorem left_smul (X : ℝ → State) (c : ℂ) (t : ℝ) :
    leftFlux (interior side β F (c • X)) t = ‖c‖ ^ 2 * leftFlux (interior side β F X) t := by
  have he : interior side β F (c • X) t = c • interior side β F X t := by
    cases side <;> ext <;> simp only [interior, frame, shear, Pi.smul_apply, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
  have hm (x : Pair) : mass (c • x) = ‖c‖ ^ 2 * mass x := by
    simp only [mass, Prod.smul_fst, Prod.smul_snd, norm_smul]
    ring
  rw [leftFlux, he, flux_smul, Prod.smul_fst, hm, leftFlux]
  ring

theorem SignedSolution.smul (m : SignedSolution side β K F Φ ν X) (c : ℂ) :
    SignedSolution side β K F Φ ν (c • X) := by
  refine ⟨m.equation.smul c, m.nonneg, ?_, ?_⟩
  · intro t ht
    rw [left_smul]
    exact mul_nonneg (sq_nonneg _) (m.signs.left t ht)
  intro t ht
  rw [Pi.smul_apply, flux_smul]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (m.signs.right t ht)

/-- Failure of either test, with the initial state scaled to a unit vector. -/
structure Failure (β K : ℝ) (F Φ : ℝ → ℝ) (ν : ℂ) (X : ℝ → State) : Prop where
  mode : SignedSolution .primal β K F Φ ν X
  unit : ‖X 0‖ = 1
  bound : ‖ν‖ ≤ 10 ^ 6
  admissible : Admissible X
  defect : (X 0).1.2 = 0 ∨ ∃ (d : ℂ) (Y : ℝ → State), d ≠ 0 ∧ Admissible Y ∧
    Solution .primal β K F Φ 0 Y (fun t ↦ d • (X t).1)

theorem failure (h : IsRadialProfile β K F Φ) (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 12)
    (ht : ¬TranslationCriterion β K F Φ) : ∃ ν X, Failure β K F Φ ν X := by
  unfold TranslationCriterion at ht
  push Not at ht
  obtain ⟨ν, X, hν, m, hx, hn, he⟩ := ht
  have hp : X 0 ≠ 0 := by
    intro hz
    exact hn ((m.eq_flow h).trans (by rw [hz, map_zero]))
  let c : ℂ := ↑‖X 0‖
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp)
  have hm : SignedSolution .primal β K F Φ ν X := ⟨m, hν, m.signs h hb hs hν hx⟩
  refine ⟨ν, c⁻¹ • X, hm.smul _, ?_, m.shift_bound h hb hs hν hx hn, hx.smul _, ?_⟩
  · rw [Pi.smul_apply, norm_smul, norm_inv, show ‖c‖ = ‖X 0‖ by simp [c]]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)
  by_cases hz : (X 0).1.2 = 0
  · left
    simp [hz]
  obtain ⟨d, Y, hy, my, hd⟩ := he hz
  refine Or.inr ⟨d * c, Y, mul_ne_zero hd hc, hy, ?_⟩
  simpa only [Pi.smul_apply, Prod.smul_fst, mul_smul, smul_inv_smul₀ hc] using! my

end

private theorem compact_limit {E : Type*} [TopologicalSpace E] {S : Set E} (hs : IsCompact S)
    {l : Ultrafilter ℝ} {x : ℝ → E} (h : ∀ᶠ β in (l : Filter ℝ), x β ∈ S) :
    ∃ a : E, Tendsto x (l : Filter ℝ) (𝓝 a) := by
  obtain ⟨a, _, he⟩ := isCompact_iff_ultrafilter_le_nhds'.mp hs (l.map x) h
  exact ⟨a, he⟩

variable {l : Ultrafilter ℝ} {k : ℝ → ℝ} {F Φ : ℝ → ℝ → ℝ} {side : Side}
  {ν : ℝ → ℂ} {X : ℝ → ℝ → State}
  (h : ∀ᶠ β in 𝓝 0, IsRadialProfile β (k β) (F β) (Φ β))
  (hl : (l : Filter ℝ) ≤ 𝓝[≠] 0)

theorem small_parameters {L : Filter ℝ} (hl : L ≤ 𝓝[≠] 0) :
    ∀ᶠ β in L, 0 < |β| ∧ |β| ≤ 1 / 10 ^ 12 := by
  have he : ∀ᶠ β : ℝ in 𝓝 0, |β| < 1 / 10 ^ 12 :=
    continuous_abs.continuousAt.eventually_lt_const (by norm_num)
  filter_upwards [he.filter_mono (hl.trans nhdsWithin_le_nhds),
    eventually_mem_nhdsWithin.filter_mono hl] with β hb hn
  exact ⟨abs_pos.mpr hn, hb.le⟩

include h hl in
theorem normalize (hm : ∀ᶠ β in (l : Filter ℝ), ‖ν β‖ ≤ 10 ^ 6 ∧ ‖X β 0‖ = 1 ∧
    SignedSolution side β (k β) (F β) (Φ β) (ν β) (X β)) :
    ∃ c : ℂ, c ≠ 0 ∧ Branch l k F Φ side ν (fun β ↦ c • X β) := by
  obtain ⟨μ, hμ⟩ := compact_limit (x := ν) (l := l) (isCompact_closedBall 0 (10 ^ 6))
    (hm.mono fun _ hi ↦ by simpa [Metric.mem_closedBall] using hi.1)
  obtain ⟨v, hv⟩ := compact_limit (x := fun β ↦ X β 0) (l := l) (isCompact_sphere 0 1)
    (hm.mono fun _ hi ↦ by simpa [Metric.mem_sphere] using hi.2.1)
  have he : Tendsto id (l : Filter ℝ) (𝓝 0) := tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)
  obtain ⟨rfl, c, hc, hx⟩ := limit_classification (side := side) (X := X) h he hμ hv
    ((small_parameters hl).mp (hm.mono fun _ hi hs ↦ ⟨hs.1, hs.2, hi.2⟩))
  exact ⟨c, hc, hm.mono fun _ hi ↦ hi.2.2.smul c, hμ, hx⟩

end SpiralWave.CGL.Core.Translation
