/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Nonlinear.FarField.LinearComparison
public import SpiralWave.Nonlinear.FarField.SpatialControl

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function Set
open scoped ContDiff NNReal Topology

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! Preservation of the spiral, wave-train and spectral hypotheses by the reaction cutoff. -/

variable {f g : H → H} {D : H →ₗ[ℝ] H} {ω₀ K Ω : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

theorem IsStableCore.of_fderiv_eq (hc : IsStableCore f D ω₀ U)
    (hd : ∀ x, fderiv ℝ g (U x) = fderiv ℝ f (U x)) : IsStableCore g D ω₀ U := by
  have he {α : ℕ} (μ : ℂ) (v b : ℝ^2 → ComplexState H) (hv : IsCoreResolventSolution g D ω₀ U α μ v b) :
      IsCoreResolventSolution f D ω₀ U α μ v b :=
    ⟨hv.smooth, hv.growth, fun x ↦ by rw [← hd]; exact hv.equation x⟩
  intro μ v₁ v₂ hμ hv₁
  obtain ⟨hspan, hj⟩ := hc μ v₁ v₂ hμ (he _ _ _ hv₁)
  exact ⟨hspan, fun hv₂ ↦ hj (he _ _ _ hv₂)⟩

theorem IsStableOutgoingWaveTrain.of_reaction_eq (hw : IsStableOutgoingWaveTrain f D K Ω w)
    (heq : ∀ θ, g (w θ) = f (w θ)) (hd : ∀ θ, fderiv ℝ g (w θ) = fderiv ℝ f (w θ)) :
    IsStableOutgoingWaveTrain g D K Ω w := by
  have he (ξ ζ : ℝ) (μ : ℂ) (v b : ℝ → ComplexState H) :
      IsBlochResolventSolution g D K Ω w ξ ζ μ v b ↔
      IsBlochResolventSolution f D K Ω w ξ ζ μ v b := by
    constructor
    · intro hv
      exact ⟨hv.smooth, hv.periodic, fun θ ↦ by rw [← hd]; exact hv.equation θ⟩
    · intro hv
      exact ⟨hv.smooth, hv.periodic, fun θ ↦ by rw [hd]; exact hv.equation θ⟩
  refine ⟨hw.wavenumber, hw.smooth, hw.periodic, fun θ ↦ ?_, ?_, ?_⟩
  · rw [heq]
    exact hw.ode θ
  · obtain ⟨d, hd0, h⟩ := hw.spectrum
    refine ⟨d, hd0, fun ξ ζ μ v₁ v₂ hξ hμ hv₁ ↦ ?_⟩
    obtain ⟨hspan, hj⟩ := h ξ ζ μ v₁ v₂ hξ hμ ((he _ _ _ _ _).mp hv₁)
    exact ⟨hspan, fun hv₂ ↦ hj ((he _ _ _ _ _).mp hv₂)⟩
  · obtain ⟨c, hc, χ, hχ⟩ := hw.outgoing
    exact ⟨c, hc, χ, (he _ _ _ _ _).mpr hχ⟩

theorem IsSmoothSpiral.cutoff_hypotheses (h : IsSmoothSpiral f D ω₀ m U K w)
    (hp : IsSmoothParabolic f D) (hw : IsStableOutgoingWaveTrain f D K ((m : ℝ) * ω₀) w)
    (hc : IsStableCore f D ω₀ U) (hg : ContDiff ℝ ∞ g)
    {R : ℝ} (hR : ∀ x, ‖U x‖ + 1 ≤ R) (hW : ∀ θ, ‖w θ‖ + 1 ≤ R)
    (heq : ∀ z, ‖z‖ ≤ R → g z = f z) :
    IsSmoothParabolic g D ∧ IsSmoothSpiral g D ω₀ m U K w ∧
      IsStableOutgoingWaveTrain g D K ((m : ℝ) * ω₀) w ∧ IsStableCore g D ω₀ U := by
  have he (z : H) (hz : ‖z‖ + 1 ≤ R) : g =ᶠ[𝓝 z] f := by
    have hz' : ‖z‖ < R := by linarith
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz')] with y hy
    exact heq y hy.le
  have hwg (θ : ℝ) := he (w θ) (hW θ)
  refine ⟨⟨hg, hp.elliptic, hp.finite_dim⟩, ⟨h.smooth, fun x ↦ ?_, h.periodic, h.asymptotic⟩,
    hw.of_reaction_eq (fun θ ↦ (hwg θ).eq_of_nhds) (fun θ ↦ (hwg θ).fderiv_eq),
    hc.of_fderiv_eq (fun x ↦ (he _ (hR x)).fderiv_eq)⟩
  rw [(he _ (hR x)).eq_of_nhds]
  exact h.pde x

private theorem lipschitz_fderiv_of_compactSupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : H → F} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    ∃ Q : ℝ≥0, LipschitzWith Q (fderiv ℝ v) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ)
    (hv.fderiv_right (m := ∞) le_rfl) (by simp)

namespace IsSmoothSpiral
variable [FiniteDimensional ℝ H]

/-! A uniform cutoff-flow estimate gives the exact nonlinear stability conclusion. -/
theorem uniform_stability_of_cutoff_flow_bound
    (h : IsSmoothSpiral g D ω₀ m U K w) (hp : IsSmoothParabolic g D) (hw : ContDiff ℝ ∞ w)
    {L : ℝ≥0} (hgL : LipschitzWith L g) {R C ε : ℝ}
    (hR : ∀ x, ‖U x‖ + 1 ≤ R) (heq : ∀ x, ‖x‖ ≤ R → g x = f x)
    (hC : 1 ≤ C) (hε : 0 < ε)
    (hb : ∀ u : BUC (ℝ^2) H, ‖u - h.profileBUC hw‖ ≤ ε → ∀ t ≥ 0,
      ‖hp.nonlinearEvolution hgL t u - h.referenceBUC hw t‖ ≤ C * ‖u - h.profileBUC hw‖) :
    ∃ B ≥ 1, ∀ᶠ E₀ in 𝓝[>] (0 : ℝ), ∀ u₀, UniformContinuous u₀ →
      (∀ x, ‖u₀ x - U x‖ ≤ E₀) → ∃ u,
        IsRDESolution f D u ∧ u 0 = u₀ ∧
        ∀ t ≥ 0, ∀ x, ‖u t x - U (rotate (-ω₀ * t) x)‖ ≤ B * E₀ := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hsmall : 0 < min ε (1 / C) := lt_min hε (one_div_pos.mpr hC0)
  refine ⟨C, hC, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hsmall), self_mem_nhdsWithin] with E₀ hE hE0
  intro u₀ hu₀ hdist
  let v := BUC.ofBounded u₀ hu₀ ⟨E₀ + R, fun x ↦
    (norm_le_norm_sub_add _ (U x)).trans
      (add_le_add (hdist x) ((le_add_of_nonneg_right zero_le_one).trans (hR x)))⟩
  have hv : ‖v - h.profileBUC hw‖ ≤ E₀ := (BUC.norm_le (le_of_lt hE0)).mpr hdist
  have hvε : ‖v - h.profileBUC hw‖ ≤ ε := hv.trans ((le_of_lt hE).trans (min_le_left _ _))
  have hCE : C * E₀ ≤ 1 := by
    have he := (le_div_iff₀ hC0).mp ((le_of_lt hE).trans (min_le_right _ _))
    simpa only [mul_comm] using! he
  let u : ℝ → ℝ^2 → H := fun t x ↦ hp.nonlinearEvolution hgL t v x
  have hbound (t : ℝ) (ht : 0 ≤ t) (x : ℝ^2) : ‖u t x - U (rotate (-ω₀ * t) x)‖ ≤ C * E₀ := by
    have hn := (hp.nonlinearEvolution hgL t v - h.referenceBUC hw t).norm_apply_le x
    exact hn.trans ((hb v hvε t ht).trans (mul_le_mul_of_nonneg_left hv hC0.le))
  refine ⟨u, ?_, ?_, hbound⟩
  · apply (hp.nonlinearEvolution_isRDESolution hgL v).of_reaction_eq
    intro t ht x
    apply heq
    exact (norm_le_norm_sub_add (u t x) (U (rotate (-ω₀ * t) x))).trans
      ((add_le_add ((hbound t ht.le x).trans hCE) le_rfl).trans (by rw [add_comm]; exact hR _))
  · funext x
    exact congrArg (fun z : BUC (ℝ^2) H ↦ z x) (hp.nonlinearEvolution_zero hgL v)

/-- Extend the finite-interval estimate by controlling short times and excluding a first exit. -/
theorem global_estimate_of_finite_interval
    (h : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)
    (hw : ContDiff ℝ ∞ w) {L : ℝ≥0} (hgL : LipschitzWith L f)
    {C δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hbound : ∀ u : BUC (ℝ^2) H, ‖u - h.profileBUC hw‖ ≤ ε → ∀ H₀ ≥ 1,
      (∀ t ∈ Icc 0 H₀, ‖hp.nonlinearEvolution hgL t u - h.referenceBUC hw t‖ ≤ δ) →
      ‖hp.nonlinearEvolution hgL H₀ u - h.referenceBUC hw H₀‖ ≤ C * ‖u - h.profileBUC hw‖) :
    ∃ B ≥ 1, ∃ d > 0, ∀ u : BUC (ℝ^2) H, ‖u - h.profileBUC hw‖ ≤ d → ∀ t ≥ 0,
      ‖hp.nonlinearEvolution hgL t u - h.referenceBUC hw t‖ ≤ B * ‖u - h.profileBUC hw‖ := by
  let M := hp.diffusionSemigroup.growthBound L 1
  let B := max M C
  have hB : 1 ≤ B := (hp.diffusionSemigroup.one_le_growthBound L 1).trans (le_max_left _ _)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hsmall : 0 < min ε (δ / 2 / B) := lt_min hε (by positivity)
  refine ⟨B, hB, _, hsmall, fun u hu ↦ ?_⟩
  have hsub : B * ‖u - h.profileBUC hw‖ < δ := by
    rw [mul_comm]
    exact ((le_div_iff₀ hB0).mp (hu.trans (min_le_right _ _))).trans_lt (half_lt_self hδ)
  apply bound_of_first_exit
    (e := fun t ↦ ‖hp.nonlinearEvolution hgL t u - h.referenceBUC hw t‖)
    (((hp.nonlinearEvolution_mild hgL u).1.sub (h.continuous_referenceBUC hw)).norm)
    _ hsub
  · intro t ht htube
    rcases le_total 1 t with hlong | hshort
    · exact (hbound u (hu.trans (min_le_left _ _)) t hlong htube).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · rw [← h.nonlinearEvolution_reference hp hw hgL ht]
      exact (hp.nonlinearEvolution_norm_sub_le_of_le hgL u _ hshort).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [hp.nonlinearEvolution_zero, h.referenceBUC_zero_eq_profileBUC hw]
    exact (le_mul_of_one_le_left (norm_nonneg _) hB).trans_lt hsub

/-- For the cutoff reaction, the core and exterior estimates give a uniform bound
on the entire trajectory. -/
theorem cutoff_flow_bound (hs : IsSmoothSpiral g D ω₀ m U K w) (hp : IsSmoothParabolic g D)
    (hw : IsStableOutgoingWaveTrain g D K (m * ω₀) w) (hc : IsStableCore g D ω₀ U)
    {L : ℝ≥0} (hgL : LipschitzWith L g) (hgc : HasCompactSupport g) :
    ∃ B ≥ 1, ∃ d > 0, ∀ u : BUC (ℝ^2) H, ‖u - hs.profileBUC hw.smooth‖ ≤ d → ∀ t ≥ 0,
      ‖hp.nonlinearEvolution hgL t u - hs.referenceBUC hw.smooth t‖ ≤
        B * ‖u - hs.profileBUC hw.smooth‖ := by
  obtain ⟨Q, hgD⟩ := lipschitz_fderiv_of_compactSupport hp.smooth hgc
  obtain ⟨P, hgH⟩ := lipschitz_fderiv_of_compactSupport
    (hp.smooth.fderiv_right le_rfl) (hgc.fderiv ℝ)
  obtain ⟨C, δ, hδ, ε, hε, hbound⟩ := hs.finite_interval_estimate_of_exterior hp hw hc hgL hgD (by
    intro hz
    obtain ⟨s⟩ := hw.exists_phaseSplit hp hz
    obtain ⟨q⟩ := hs.exists_planarComparison hp hw hgL hgD hz
    obtain ⟨G⟩ := s.exists_gradientCorrectors
    obtain ⟨T⟩ := q.exists_fitChart hs G hz
    have hwindow := T.spatial_control hgD hgH hgL
    exact ⟨hs.linear_comparison hp hw hgL hgD T hgH hwindow,
      T.exterior_of_phaseEstimates hgL (T.phaseEstimates_of_windowControl hgL hgD hgH hwindow)⟩)
  exact hs.global_estimate_of_finite_interval hp hw.smooth hgL hδ hε hbound
end IsSmoothSpiral
end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (f : E → E) (D : E →ₗ[ℝ] E) (ω₀ : ℝ) (m : ℤ) (U : ℝ^2 → E) (K : ℝ) (w : ℝ → E)

/-- Uniform nonlinear stability of the rotating spiral. -/
theorem uniform_stability
    (hparabolic : IsSmoothParabolic f D)
    (hspiral : IsSmoothSpiral f D ω₀ m U K w)
    (hwave : IsStableOutgoingWaveTrain f D K (m * ω₀) w)
    (hcore : IsStableCore f D ω₀ U) :
    ∃ C ≥ 1, ∀ᶠ E₀ in 𝓝[>] 0, ∀ u₀, UniformContinuous u₀ →
      (∀ x, ‖u₀ x - U x‖ ≤ E₀) → ∃ u,
        IsRDESolution f D u ∧ u 0 = u₀ ∧
        ∀ t ≥ 0, ∀ x, ‖u t x - U (rotate (-ω₀ * t) x)‖ ≤ C * E₀ := by
  let _ := hparabolic.finite_dim
  have hw := hwave.smooth
  let R := max ‖hspiral.profileBUC hw‖ ‖hwave.waveProfile‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hU (x : ℝ^2) : ‖U x‖ + 1 ≤ R :=
    add_le_add_left (((hspiral.profileBUC hw).norm_apply_le x).trans (le_max_left _ _)) _
  have hW (θ : ℝ) : ‖w θ‖ + 1 ≤ R :=
    add_le_add_left ((hwave.waveProfile.norm_apply_le θ).trans (le_max_right _ _)) _
  obtain ⟨g, hg, hgc, L, hgL, heq⟩ := exists_reaction_cutoff hparabolic.smooth hR
  obtain ⟨hp, hs, hw, hc⟩ := hspiral.cutoff_hypotheses hparabolic hwave hcore hg hU hW heq
  obtain ⟨B, hB, d, hd, hflow⟩ := hs.cutoff_flow_bound hp hw hc hgL hgc
  exact hs.uniform_stability_of_cutoff_flow_bound hp hw.smooth hgL hU heq hB hd hflow

end SpiralWave
