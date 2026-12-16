/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.FunctionSpaces.BUC

@[expose] public noncomputable section

namespace SpiralWave.BUC
open Filter Function Metric Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common compact support makes joint continuity uniform in space. -/
theorem exists_compact_path {u : ℝ → ℝ^2 → E} {s : Set ℝ} (hs : IsCompact s)
    (hc : ContinuousOn (uncurry u) (s ×ˢ univ))
    {K : Set (ℝ^2)} (hk : IsCompact K) (hz : ∀ t ∈ s, ∀ x ∉ K, u t x = 0) :
    ∃ U : ℝ → BUC (ℝ^2) E, ContinuousOn U s ∧ ∀ t ∈ s, ∀ x, U t x = u t x := by
  have hex (t : ℝ) (ht : t ∈ s) : ∃ v : BUC (ℝ^2) E, ∀ x, v x = u t x := by
    have hu : Continuous (u t) := continuousOn_univ.mp
      (hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx ↦ ⟨ht, hx⟩))
    exact ⟨ofCompact hu (HasCompactSupport.intro hk (hz t ht)), fun _ ↦ rfl⟩
  choose! U he using hex
  refine ⟨U, ?_, he⟩
  have huc := (hs.prod hk).uniformContinuousOn_of_continuous
    (hc.mono (prod_mono_right (subset_univ K)))
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp huc _ (half_pos hε)
  refine ⟨δ, hδ, fun r hr hrt ↦ ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (norm_le (half_pos hε).le).mpr
  intro x
  rw [sub_apply, he r hr, he t ht]
  by_cases hx : x ∈ K
  · rw [← dist_eq_norm]
    exact (hd (x := (r, x)) (y := (t, x)) ⟨hr, hx⟩ ⟨ht, hx⟩ (by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hrt)).le
  rw [hz r hr _ hx, hz t ht _ hx, sub_self, norm_zero]
  exact (half_pos hε).le

/-- On the interior of a time slab the BUC derivative of a compactly
supported field agrees with the pointwise time derivative. -/
theorem hasDerivAt_of_compact_support {U : ℝ → BUC (ℝ^2) E} {u : ℝ → ℝ^2 → E}
    {T : ℝ} (he : ∀ s ∈ Icc 0 T, ∀ x, U s x = u s x)
    (hc : ContDiffOn ℝ 1 (uncurry u) (Ioi 0 ×ˢ univ))
    {K : Set (ℝ^2)} (hk : IsCompact K) (hz : ∀ s, ∀ x ∉ K, u s x = 0)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ V : BUC (ℝ^2) E, HasDerivAt U V t ∧
      ∀ x, HasDerivAt (fun s ↦ u s x) (V x) t := by
  let W (s : ℝ) (x : ℝ^2) := fderiv ℝ (uncurry u) (s, x) (1, 0)
  let I := Icc (t / 2) T
  have hI : I ⊆ Ioi 0 := fun _ h ↦ lt_of_lt_of_le (half_pos ht.1) h.1
  have hd (s : ℝ) (hs : s ∈ I) (x : ℝ^2) : HasDerivAt (fun r ↦ u r x) (W s x) s := by
    have hu := (hc.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (s, x) ∈ Ioi 0 ×ˢ univ from ⟨hI hs, mem_univ _⟩))).differentiableAt one_ne_zero
    exact hu.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have hW : ContinuousOn (uncurry W) (I ×ˢ univ) := by
    have hf := hc.fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ) (m := 0) (by simp)
    exact (hf.continuousOn.clm_apply continuousOn_const).mono (prod_mono_left hI)
  obtain ⟨V, hV, hVeq⟩ := exists_compact_path (u := W) isCompact_Icc hW hk (by
    intro s hs x hx
    exact (hd s hs x).unique (by simp only [hz _ x hx]; exact hasDerivAt_const _ _))
  have htI : I ∈ 𝓝 t := Icc_mem_nhds (half_lt_self ht.1) ht.2
  have ht' := mem_of_mem_nhds htI
  refine ⟨V t, ?_, fun x ↦ (hVeq t ht' x).symm ▸ hd t ht' x⟩
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hv := (hV.continuousAt htI).eventually (Metric.ball_mem_nhds (V t) hε)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp (inter_mem htI hv)
  filter_upwards [ball_mem_nhds t hδ] with s hs
  have hsubset (r) (hr : r ∈ ball t δ) : r ∈ Icc 0 T :=
    ⟨le_of_lt (hI (hδ' hr).1), (hδ' hr).1.2⟩
  apply (norm_le (by positivity)).mpr
  intro x
  simp only [sub_apply, smul_apply, he _ (hsubset s hs), he _ (hsubset t (mem_ball_self hδ))]
  have hder (r) (hr : r ∈ ball t δ) : HasDerivAt (fun q ↦ u q x) (V r x) r :=
    (hd r (hδ' hr).1 x).congr_deriv (hVeq r (hδ' hr).1 x).symm
  have hh := (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r ↦ u r x - (r - t) • V t x)
    (fun r hr ↦ ((hder r hr).sub (((hasDerivAt_id' r).sub_const t).smul_const
      (V t x))).hasDerivWithinAt)
    (C := ε) (fun r hr ↦ by
      rw [one_smul, ← dist_eq_norm]
      exact (dist_apply_le _ _ _).trans (mem_ball.mp (hδ' hr).2).le)
    (mem_ball_self hδ) hs
  simpa only [sub_self, zero_smul, sub_zero, sub_right_comm] using hh

end SpiralWave.BUC
