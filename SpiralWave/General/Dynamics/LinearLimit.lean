/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import Mathlib

/-! # Continuous dependence for a linear differential equation on the line -/

public section

namespace SpiralWave.LinearODE
open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem two_sided_gronwall {f g : ℝ → E} {T K δ : ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hδ : 0 ≤ δ) (hk : 0 ≤ K) (hi : ‖f 0‖ ≤ δ)
    (he : ∀ t, |t| ≤ T → ‖g t‖ ≤ K * ‖f t‖ + δ) {t : ℝ} (ht : |t| ≤ T) :
    ‖f t‖ ≤ gronwallBound δ K δ T := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have hu := abs_le.mp ht
  rcases le_total 0 t with hp | hp
  · have hh := norm_le_gronwallBound_of_norm_deriv_right_le (b := T) hc.continuousOn
      (fun t _ ↦ (hd t).hasDerivWithinAt) hi
      (fun t h ↦ he t (by rw [abs_of_nonneg h.1]; exact h.2.le)) t ⟨hp, hu.2⟩
    rw [sub_zero] at hh
    exact hh.trans (gronwallBound_mono hδ hδ hk hu.2)
  have hd' (u : ℝ) : HasDerivAt (fun s ↦ f (-s)) (-g (-u)) u := by
    simpa using! (hd (-u)).scomp u (hasDerivAt_id' u).fun_neg
  have hb (u : ℝ) (hu : u ∈ Ico 0 T) : ‖-g (-u)‖ ≤ K * ‖f (-u)‖ + δ := by
    rw [norm_neg]
    exact he _ (by rw [abs_neg, abs_of_nonneg hu.1]; exact hu.2.le)
  have ht' : -t ≤ T := by linarith [hu.1]
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le (hc.comp continuous_neg).continuousOn
    (fun u _ ↦ (hd' u).hasDerivWithinAt) (by rwa [Function.comp_apply, neg_zero] : ‖(f ∘ Neg.neg) 0‖ ≤ δ)
    hb (-t) ⟨by linarith, ht'⟩
  simpa using hh.trans (gronwallBound_mono hδ hδ hk (by simpa using ht' : -t - 0 ≤ T))

variable [NormedSpace ℂ E] {ι : Type*} {l : Filter ι} {A : ι → ℝ → E →L[ℂ] E} {a : ℝ → E →L[ℂ] E}
  {X : ι → ℝ → E} {x : ℝ → E}

theorem tendsto_trajectory (ha : Continuous a)
    (hA : ∀ t, Tendsto (fun p ↦ A p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (a t)))
    (hx : ∀ t, HasDerivAt x (a t (x t)) t)
    (hX : ∀ᶠ i in l, ∀ t, HasDerivAt (X i) (A i t (X i t)) t)
    (hi : Tendsto (fun i ↦ X i 0) l (𝓝 (x 0))) :
    TendstoLocallyUniformly X x l := by
  have hu : TendstoLocallyUniformly A a l := by
    refine tendstoLocallyUniformly_iff_filter.mpr fun t ↦
      tendstoUniformlyOnFilter_iff_tendsto.mpr ?_
    exact (((ha.tendsto t).comp tendsto_snd).prodMk_nhds (hA t)).mono_right (nhds_le_uniformity _)
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt
  refine tendstoLocallyUniformly_iff_forall_isCompact.mpr fun S hS ↦
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  obtain ⟨T, hT⟩ := hS.bddAbove_image continuous_abs.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -T) (b := T)).bddAbove_image ha.norm.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -T) (b := T)).bddAbove_image hc.norm.continuousOn
  let K := |B| + 1
  have hk : 0 < K := by unfold K; positivity
  have hg : Continuous (fun d ↦ gronwallBound d K d T) := by
    simp only [gronwallBound_of_K_ne_0 hk.ne']
    fun_prop
  obtain ⟨δ, hδ, he⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually
    ((hg.tendsto 0).eventually (gt_mem_nhds (show gronwallBound 0 K 0 T < ε by
      rwa [gronwallBound_ε0_δ0])))).exists
  have hd : 0 < |C| + 1 := by positivity
  have h₀ := Metric.tendsto_nhds.mp hi δ hδ
  have hl := Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hu (Icc (-T) T) isCompact_Icc)
    (min 1 (δ / (|C| + 1))) (by positivity)
  filter_upwards [h₀, hl, hX] with i hi' hl' hX'
  intro t ht
  rw [dist_eq_norm]
  rw [dist_comm, dist_eq_norm] at hi'
  refine lt_of_le_of_lt (two_sided_gronwall (fun s ↦ (hx s).fun_sub (hX' s))
    hδ.le hk.le hi'.le ?_ (hT (mem_image_of_mem _ ht))) he
  intro s hs
  have hs' : s ∈ Icc (-T) T := abs_le.mp hs
  have h₁ := hl' s hs'
  rw [dist_eq_norm, lt_min_iff, lt_div_iff₀ hd] at h₁
  have h₂ : ‖A i s‖ ≤ K := by
    have hh := norm_sub_norm_le (A i s) (a s)
    rw [norm_sub_rev] at hh
    unfold K
    linarith only [hh, h₁.1, hB (mem_image_of_mem _ hs'), le_abs_self B]
  have h₃ : ‖x s‖ ≤ |C| + 1 := by linarith only [hC (mem_image_of_mem _ hs'), le_abs_self C]
  rw [show a s (x s) - A i s (X i s) =
      A i s (x s - X i s) + (a s - A i s) (x s) by rw [map_sub, sub_apply]; abel]
  refine (norm_add_le _ _).trans (add_le_add (((A i s).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) ?_)
  exact ((a s - A i s).le_opNorm _).trans ((mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)).trans h₁.2.le)

end SpiralWave.LinearODE
