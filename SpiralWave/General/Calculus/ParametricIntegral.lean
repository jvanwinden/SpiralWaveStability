/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import Mathlib

/-! # Differentiating a family of functions under a compact interval integral -/

public section

namespace SpiralWave
open Filter Function MeasureTheory Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivAt_parametric_integral {F G : ℝ → ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hcF : ∀ x, Continuous (F x)) (hcG : Continuous (uncurry G))
    (hdiff : ∀ s x, HasDerivAt (fun y ↦ F y s) (G x s) x) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in a..b, F x s) (∫ s in a..b, G t s) t := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (t - 1) (t + 1) ×ˢ Icc a b)).exists_bound_of_continuousOn hcG.continuousOn
  have hc : Continuous (G t) := hcG.comp (continuous_const.prodMk continuous_id')
  simp only [intervalIntegral.integral_of_le hab]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc a b)) (F := F) (F' := G) (bound := fun _ ↦ C)
    (Icc_mem_nhds (sub_lt_self t zero_lt_one) (lt_add_one t))
    (.of_forall fun x ↦ (hcF x).aestronglyMeasurable)
    ((hcF t).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    hc.aestronglyMeasurable ?_ (integrableOn_const (by simp : volume (Ioc a b) ≠ ⊤))
    (.of_forall fun s x _ ↦ hdiff s x)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact fun x hx ↦ hC (x, s) ⟨hx, Ioc_subset_Icc_self hs⟩

theorem contDiff_deriv_first {F : ℝ → ℝ → E} {n : ℕ∞ω}
    (hf : ContDiff ℝ (n + 1) (uncurry F)) :
    ContDiff ℝ n (uncurry (fun t θ ↦ deriv (fun s ↦ F s θ) t)) := by
  have h (z : ℝ × ℝ) : deriv (fun s ↦ F s z.2) z.1 =
      fderiv ℝ (uncurry F) z (1, 0) := by
    have hg := (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact ((hf.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1 hg).deriv
  unfold uncurry
  simp_rw [h]
  exact (hf.fderiv_right le_rfl).clm_apply contDiff_const

end SpiralWave
