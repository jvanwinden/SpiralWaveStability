/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Calculus.SpatialRegularity
public import SpiralWave.General.Geometry.PolarGeometry

@[expose] public noncomputable section

namespace SpiralWave
open Filter MeasureTheory Set
open scoped ContDiff Laplacian Topology

namespace SpatialRegularity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m k : ℕ} {s : Set ℝ}
variable {u v : ℝ → ℝ^2 → E}

theorem of_buc (hu : SpatialRegularity .buc k s u) : SpatialRegularity (.joint 0) k s u := by
  induction k generalizing E with
  | zero => exact contDiffOn_zero.mpr hu.continuousOn_eval
  | succ k ih =>
      exact ⟨contDiffOn_zero.mpr hu.continuousOn_eval, hu.2.1, ih hu.derivative⟩
end SpatialRegularity

/-! Recovering joint differentiability and higher regularity from partial derivatives. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def jointDerivative (u F : ℝ → ℝ^2 → E) (p : ℝ × ℝ^2) : (ℝ × ℝ^2) →L[ℝ] E :=
  ((StrongDual.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ))
    (F p.1 p.2)).coprod (fderiv ℝ (u p.1) p.2)

theorem hasFDerivAt_uncurry_of_partials {u F : ℝ → ℝ^2 → E}
    (hF : ContinuousOn (fun p : ℝ × ℝ^2 ↦ F p.1 p.2) (Ioi 0 ×ˢ univ))
    (hX : ContinuousOn (fun p : ℝ × ℝ^2 ↦ fderiv ℝ (u p.1) p.2) (Ioi 0 ×ˢ univ))
    (hd : ∀ t > 0, Differentiable ℝ (u t))
    (htime : ∀ t > 0, ∀ x, HasDerivAt (fun s ↦ u s x) (F t x) t)
    {p : ℝ × ℝ^2} (hp : 0 < p.1) :
    HasFDerivAt (fun q : ℝ × ℝ^2 ↦ u q.1 q.2) (jointDerivative u F p) p := by
  let T : E →L[ℝ] ℝ →L[ℝ] E := StrongDual.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)
  have hpos : ∀ᶠ q : ℝ × ℝ^2 in 𝓝 p, 0 < q.1 :=
    continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp)
  have hnhds : Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ^2)) ∈ 𝓝 p :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩
  have hT : ContinuousAt (fun q : ℝ × ℝ^2 ↦ T (F q.1 q.2)) p :=
    T.continuous.continuousAt.comp ((hF p ⟨hp, mem_univ _⟩).continuousAt hnhds)
  apply HasStrictFDerivAt.hasFDerivAt
  apply hasStrictFDerivAt_uncurry_coprod (f := u)
    (f₁ := fun t x ↦ T (F t x)) (f₂ := fun t x ↦ fderiv ℝ (u t) x) ?_ ?_ hT
      ((hX p ⟨hp, mem_univ _⟩).continuousAt hnhds)
  · filter_upwards [hpos] with q hq
    exact (htime q.1 hq q.2).hasFDerivAt
  · filter_upwards [hpos] with q hq
    exact (hd q.1 hq q.2).hasFDerivAt

theorem contDiffOn_jointDerivative {m : ℕ} {u F : ℝ → ℝ^2 → E}
    (hF : ContDiffOn ℝ m (fun p : ℝ × ℝ^2 ↦ F p.1 p.2) (Ioi 0 ×ˢ univ))
    (hX : ContDiffOn ℝ m (fun p : ℝ × ℝ^2 ↦ fderiv ℝ (u p.1) p.2) (Ioi 0 ×ˢ univ)) :
    ContDiffOn ℝ m (jointDerivative u F) (Ioi 0 ×ˢ univ) := by
  let T : E →L[ℝ] ℝ →L[ℝ] E := StrongDual.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)
  have hT := T.contDiff.comp_contDiffOn hF
  have hsum := (hT.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ (ℝ^2)))).add
    (hX.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ (ℝ^2))))
  apply hsum.congr
  intro p _
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem contDiffOn_uncurry_succ {m : ℕ} {u F : ℝ → ℝ^2 → E}
    (hF : ContDiffOn ℝ m (fun p : ℝ × ℝ^2 ↦ F p.1 p.2) (Ioi 0 ×ˢ univ))
    (hX : ContDiffOn ℝ m (fun p : ℝ × ℝ^2 ↦ fderiv ℝ (u p.1) p.2) (Ioi 0 ×ˢ univ))
    (hd : ∀ t > 0, Differentiable ℝ (u t))
    (htime : ∀ t > 0, ∀ x, HasDerivAt (fun s ↦ u s x) (F t x) t) :
    ContDiffOn ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ^2 ↦ u p.1 p.2) (Ioi 0 ×ˢ univ) := by
  rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by simp]
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
    (isOpen_Ioi.prod isOpen_univ).uniqueDiffOn).mpr
  refine ⟨by simp, jointDerivative u F, contDiffOn_jointDerivative hF hX, ?_⟩
  intro p hp
  exact (hasFDerivAt_uncurry_of_partials hF.continuousOn hX.continuousOn hd htime hp.1).hasFDerivWithinAt

/-! Spatial differentiation under a compact time integral using local joint regularity. -/
theorem SpatialRegularity.continuousOn_time {m k : ℕ} {s : Set ℝ} {u : ℝ → ℝ^2 → E}
    (hu : SpatialRegularity (.joint m) k s u) (x : ℝ^2) : ContinuousOn (fun t ↦ u t x) s :=
  hu.joint.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht ↦ ⟨ht, mem_univ x⟩)

theorem SpatialRegularity.hasFDerivAt_intervalIntegral {m k : ℕ} {a b : ℝ} (hab : a ≤ b)
    {u : ℝ → ℝ^2 → E} (hu : SpatialRegularity (.joint m) (k + 1) (Icc a b) u) (x : ℝ^2) :
    HasFDerivAt (fun y ↦ ∫ t in a..b, u t y) (∫ t in a..b, fderiv ℝ (u t) x) x := by
  simp only [intervalIntegral.integral_of_le hab]
  apply hasFDerivAt_integral_of_continuousOn_fderiv (u := univ) univ_mem
    (k := Icc a b) isCompact_Icc measurableSet_Ioc (by simp) Ioc_subset_Icc_self
  · exact hu.joint.continuousOn.comp continuous_swap.continuousOn (fun p hp ↦ ⟨hp.2, hp.1⟩)
  · exact fun t ht ↦ (hu.differentiable ht).differentiableOn
  · exact hu.derivative.joint.continuousOn.comp continuous_swap.continuousOn (fun p hp ↦ ⟨hp.2, hp.1⟩)

namespace SpatialRegularity
/-- Commuting one spatial derivative with the evolution only needs joint
continuity on compact time intervals inside the positive half-line. -/
theorem hasDerivAt_spatial_derivative [CompleteSpace E] {m : ℕ} {u F : ℝ → ℝ^2 → E}
    (hu : SpatialRegularity (.joint m) 1 (Ioi 0) u) (hF : SpatialRegularity (.joint m) 1 (Ioi 0) F)
    (htime : ∀ t > 0, ∀ x, HasDerivAt (fun s ↦ u s x) (F t x) t)
    {t : ℝ} (ht : 0 < t) (x : ℝ^2) :
    HasDerivAt (fun s ↦ fderiv ℝ (u s) x) (fderiv ℝ (F t) x) t := by
  let a := t / 2
  have ha : 0 < a := half_pos ht
  have hat : a < t := half_lt_self ht
  have hf := hF.derivative.continuousOn_time x
  have hp := intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (show Icc a t ⊆ Ioi 0 from fun _ hr ↦ ha.trans_le hr.1)).intervalIntegrable_of_Icc hat.le)
    (hf.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hf.continuousAt (Ioi_mem_nhds ht))
  apply (hp.const_add (fderiv ℝ (u a) x)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hat] with s hs
  have hFs := hF.mono (show Icc a s ⊆ Ioi 0 from fun _ hr ↦ ha.trans_le hr.1)
  have he : u s = fun y ↦ u a y + ∫ r in a..s, F r y := by
    funext y
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ htime r (ha.trans_le (uIcc_of_le hs.le ▸ hr : r ∈ Icc a s).1) y)
      ((hFs.continuousOn_time y).intervalIntegrable_of_Icc hs.le)]
    abel
  rw [he]
  exact ((hu.differentiable ha x).hasFDerivAt.add (hFs.hasFDerivAt_intervalIntegral hs.le x)).fderiv

/-! One additional joint derivative from a time evolution equation. -/
theorem bootstrap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : ℕ} {u F : ℝ → ℝ^2 → E} (hu : ∀ k, SpatialRegularity (.joint m) k (Ioi 0) u)
    (hF : ∀ k, SpatialRegularity (.joint m) k (Ioi 0) F)
    (htime : ∀ t > 0, ∀ x, HasDerivAt (fun s ↦ u s x) (F t x) t) (k : ℕ) :
    SpatialRegularity (.joint (m + 1)) k (Ioi 0) u := by
  induction k generalizing E with
  | zero =>
      exact contDiffOn_uncurry_succ (hF 0).joint (hu 1).derivative.joint
        (fun _ ht ↦ (hu 1).differentiable ht) htime
  | succ k ih =>
      refine ⟨(ih hu hF htime).joint, fun _ ht ↦ (hu 1).differentiable ht, ?_⟩
      exact ih (fun j ↦ (hu (j + 1)).derivative) (fun j ↦ (hF (j + 1)).derivative)
        (fun _ ht x ↦ (hu 1).hasDerivAt_spatial_derivative (hF 1) htime ht x)

end SpatialRegularity

/-! Mixed spatial regularity of fields smooth on an open time interval. -/
theorem contDiffOn_spatial_fderiv {s : Set ℝ} (hs : IsOpen s) {u : ℝ → ℝ^2 → E}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ^2 ↦ u p.1 p.2) (s ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ^2 ↦ fderiv ℝ (u p.1) p.2) (s ×ˢ univ) := by
  let F (p : ℝ × ℝ^2) := u p.1 p.2
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ F) (s ×ˢ univ) :=
    hu.fderiv_of_isOpen (hs.prod isOpen_univ) (by simp)
  have hc : ContDiffOn ℝ ∞ (fun p ↦ (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ^2)))
      (s ×ˢ univ) := hd.clm_comp contDiffOn_const
  apply hc.congr
  intro p hp
  have hg : HasFDerivAt (fun x : ℝ^2 ↦ (p.1, x)) (ContinuousLinearMap.inr ℝ ℝ (ℝ^2)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hF := (hu.contDiffAt ((hs.prod isOpen_univ).mem_nhds hp)).differentiableAt (by simp)
  exact (hF.hasFDerivAt.comp p.2 hg).fderiv

theorem SpatialRegularity.of_contDiffOn {s : Set ℝ} (hs : IsOpen s) {u : ℝ → ℝ^2 → E}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ^2 ↦ u p.1 p.2) (s ×ˢ univ)) (m k : ℕ) :
    SpatialRegularity (.joint m) k s u := by
  induction k generalizing E with
  | zero => exact hu.of_le (by simp)
  | succ k ih =>
      refine ⟨hu.of_le (by simp), ?_, ih (contDiffOn_spatial_fderiv hs hu)⟩
      intro t ht x
      have hF := (hu.contDiffAt ((hs.prod isOpen_univ).mem_nhds
        (show (t, x) ∈ s ×ˢ (univ : Set (ℝ^2)) from ⟨ht, mem_univ x⟩))).differentiableAt
        (by simp)
      exact hF.comp x (differentiableAt_const t |>.prodMk differentiableAt_id)

/-- Spatial derivatives commute with averaging a family over a moving time interval. -/
theorem SpatialRegularity.movingIntegral {a T : ℝ} (hT : 0 ≤ T) {k : ℕ}
    {u : ℝ → ℝ^2 → E} (hu : SpatialRegularity (.joint 0) k (Ici a) u) :
    SpatialRegularity (.joint 0) k (Ici a) (fun t x ↦ ∫ r in t..t + T, u r x) := by
  induction k generalizing E with
  | zero =>
      let F (p : ℝ × ℝ^2) (r : ℝ) := u (max a (p.1 + r)) p.2
      have hf : Continuous (Function.uncurry F) :=
        hu.joint.continuousOn.comp_continuous
          (show Continuous (fun p : (ℝ × ℝ^2) × ℝ ↦ (max a (p.1.1 + p.2), p.1.2)) by fun_prop)
          (fun _ ↦ ⟨le_max_left _ _, mem_univ _⟩)
      apply contDiffOn_zero.mpr
      apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hf 0 T).continuousOn.congr
      intro p hp
      have he := intervalIntegral.integral_comp_add_left (fun r ↦ u r p.2) (a := 0) (b := T) p.1
      rw [add_zero] at he
      dsimp only
      rw [← he]
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hT] at hr
      exact congrArg (fun t ↦ u t p.2) (max_eq_right (hp.1.trans
        (le_add_of_nonneg_right hr.1))).symm
  | succ k ih =>
      have hd (t : ℝ) (ht : t ∈ Ici a) (x : ℝ^2) :=
        (hu.mono (show Icc t (t + T) ⊆ Ici a from fun _ hr ↦ le_trans ht hr.1)).hasFDerivAt_intervalIntegral
          (le_add_of_nonneg_right hT) x
      exact ⟨(ih hu.of_succ).zero, fun t ht x ↦ (hd t ht x).differentiableAt,
        (ih hu.derivative).congr fun t ht x ↦ (hd t ht x).fderiv⟩

theorem norm_movingIntegral_le {u : ℝ → ℝ^2 → E} {x : ℝ^2} {a T M : ℝ} (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc a (a + T), ‖u t x‖ ≤ M) :
    ‖∫ t in a..a + T, u t x‖ ≤ M * T := by
  conv_rhs => rw [← abs_of_nonneg hT, ← add_sub_cancel_left a T]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  apply hu
  rw [← uIcc_of_le (le_add_of_nonneg_right hT)]
  exact uIoc_subset_uIcc ht

/-! Commuting the planar Laplacian and angular derivative with compact time integrals. -/

namespace SpatialRegularity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {u : ℝ → ℝ^2 → E}

theorem aderiv_intervalIntegral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℝ → ℝ^2 → E} (hu : SpatialRegularity (.joint 0) 1 (Icc a b) u) (hab : a ≤ b) (x : ℝ^2) :
    aderiv (fun y ↦ ∫ t in a..b, u t y) x = ∫ t in a..b, aderiv (u t) x := by
  simp only [aderiv_eq_angularDirection]
  rw [(hu.hasFDerivAt_intervalIntegral hab x).fderiv]
  exact ContinuousLinearMap.intervalIntegral_apply
    ((hu.derivative.continuousOn_time x).intervalIntegrable_of_Icc hab) _

theorem second_fderiv_intervalIntegral (hu : SpatialRegularity (.joint 0) 2 (Icc a b) u) (hab : a ≤ b)
    (x : ℝ^2) :
    fderiv ℝ (fderiv ℝ (fun y ↦ ∫ t in a..b, u t y)) x =
      ∫ t in a..b, fderiv ℝ (fderiv ℝ (u t)) x := by
  have he : fderiv ℝ (fun y ↦ ∫ t in a..b, u t y) = fun y ↦ ∫ t in a..b, fderiv ℝ (u t) y :=
    funext fun y ↦ (hu.hasFDerivAt_intervalIntegral hab y).fderiv
  rw [he]
  exact (hu.derivative.hasFDerivAt_intervalIntegral hab x).fderiv

theorem laplacian_intervalIntegral [CompleteSpace E]
    (hu : SpatialRegularity (.joint 0) 2 (Icc a b) u) (hab : a ≤ b)
    (x : ℝ^2) : Δ (fun y ↦ ∫ t in a..b, u t y) x = ∫ t in a..b, Δ (u t) x := by
  simp only [← BUC.hessianTrace_fderiv]
  rw [hu.second_fderiv_intervalIntegral hab x]
  have : CompleteSpace (ℝ^2 →L[ℝ] E) :=
    (SeparatingDual.completeSpace_continuousLinearMap_iff ℝ (ℝ^2) E).mpr inferInstance
  have : CompleteSpace (ℝ^2 →L[ℝ] ℝ^2 →L[ℝ] E) :=
    (SeparatingDual.completeSpace_continuousLinearMap_iff ℝ (ℝ^2) _).mpr inferInstance
  exact (BUC.hessianTrace.intervalIntegral_comp_comm
    ((hu.derivative.derivative.continuousOn_time x).intervalIntegrable_of_Icc (μ := volume) hab)).symm

theorem continuousOn_aderiv_time {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℝ → ℝ^2 → E} {s : Set ℝ} (hu : SpatialRegularity (.joint 0) 1 s u) (x : ℝ^2) :
    ContinuousOn (fun t ↦ aderiv (u t) x) s := by
  simp only [aderiv_eq_angularDirection]
  exact (hu.derivative.continuousOn_time x).clm_apply continuousOn_const

theorem continuousOn_laplacian_time {s : Set ℝ} (hu : SpatialRegularity (.joint 0) 2 s u) (x : ℝ^2) :
    ContinuousOn (fun t ↦ Δ (u t) x) s := by
  simp only [← BUC.hessianTrace_fderiv]
  exact BUC.hessianTrace.continuous.comp_continuousOn (hu.derivative.derivative.continuousOn_time x)
end SpatialRegularity
end SpiralWave
