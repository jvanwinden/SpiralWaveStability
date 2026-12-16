/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.FunctionSpaces.WeightedEstimates

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

/-- Two regularity conditions used at every spatial derivative order.
The BUC condition controls the entire plane uniformly. Joint regularity
allows unbounded profiles, including those with exponential growth. -/
inductive ProfileRegularity where
  | buc
  | joint (m : ℕ)

def ProfileRegularity.holds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set ℝ) (u : ℝ → ℝ^2 → E) : ProfileRegularity → Prop
  | .buc => ∃ U : ℝ → BUC (ℝ^2) E, ContinuousOn U s ∧ ∀ t ∈ s, ∀ x, U t x = u t x
  | .joint m => ContDiffOn ℝ m (fun p : ℝ × ℝ^2 ↦ u p.1 p.2) (s ×ˢ univ)

def SpatialRegularity (b : ProfileRegularity) (k : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Set ℝ) (u : ℝ → ℝ^2 → E) : Prop :=
  match k with
  | 0 => b.holds s u
  | k + 1 => b.holds s u ∧ (∀ t ∈ s, Differentiable ℝ (u t)) ∧
      SpatialRegularity b k s (fun t ↦ fderiv ℝ (u t))
termination_by structural k

namespace SpatialRegularity
variable {b : ProfileRegularity} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {k : ℕ} {s r : Set ℝ} {u v : ℝ → ℝ^2 → E}

theorem zero (hu : SpatialRegularity b k s u) : SpatialRegularity b 0 s u := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1

theorem differentiable (hu : SpatialRegularity b (k + 1) s u) {t : ℝ} (ht : t ∈ s) :
    Differentiable ℝ (u t) := hu.2.1 t ht

theorem derivative (hu : SpatialRegularity b (k + 1) s u) :
    SpatialRegularity b k s (fun t ↦ fderiv ℝ (u t)) := hu.2.2

theorem joint {m : ℕ} (hu : SpatialRegularity (.joint m) k s u) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ^2 ↦ u p.1 p.2) (s ×ˢ univ) := hu.zero

theorem zero_mono (hu : SpatialRegularity b 0 s u) (hrs : r ⊆ s) :
    SpatialRegularity b 0 r u := by
  cases b with
  | buc =>
      obtain ⟨U, hU, he⟩ := hu
      exact ⟨U, hU.mono hrs, fun t ht ↦ he t (hrs ht)⟩
  | joint m => exact hu.joint.mono (prod_mono_left hrs)

theorem mono (hu : SpatialRegularity b k s u) (hrs : r ⊆ s) : SpatialRegularity b k r u := by
  induction k generalizing E with
  | zero => exact hu.zero_mono hrs
  | succ k ih =>
      exact ⟨hu.zero.zero_mono hrs, fun t ht ↦ hu.differentiable (hrs ht), ih hu.derivative⟩

theorem zero_congr (hu : SpatialRegularity b 0 s u) (he : ∀ t ∈ s, ∀ x, v t x = u t x) :
    SpatialRegularity b 0 s v := by
  cases b with
  | buc =>
      obtain ⟨U, hU, hUe⟩ := hu
      exact ⟨U, hU, fun t ht x ↦ (hUe t ht x).trans (he t ht x).symm⟩
  | joint m => exact hu.joint.congr fun p hp ↦ he p.1 hp.1 p.2

theorem congr (hu : SpatialRegularity b k s u) (he : ∀ t ∈ s, ∀ x, v t x = u t x) :
    SpatialRegularity b k s v := by
  induction k generalizing E with
  | zero => exact hu.zero_congr he
  | succ k ih =>
      have hfun (t : ℝ) (ht : t ∈ s) : v t = u t := funext (he t ht)
      refine ⟨hu.zero.zero_congr he, fun t ht ↦ (hfun t ht).symm ▸ hu.differentiable ht, ?_⟩
      exact ih hu.derivative fun t ht x ↦ by rw [hfun t ht]

theorem of_succ (hu : SpatialRegularity b (k + 1) s u) : SpatialRegularity b k s u := by
  induction k generalizing E with
  | zero => exact hu.zero
  | succ k ih => exact ⟨hu.zero, hu.2.1, ih hu.derivative⟩

/-! Linear operations and smooth composition act on both kinds of profiles. -/

theorem zero_postcomp (hu : SpatialRegularity b 0 s u) (A : E →L[ℝ] F) :
    SpatialRegularity b 0 s (fun t x ↦ A (u t x)) := by
  cases b with
  | joint m => exact A.contDiff.comp_contDiffOn hu.joint
  | buc =>
      obtain ⟨U, hU, he⟩ := hu
      refine ⟨fun t ↦ BUC.postcomp A (U t), (BUC.postcomp A).continuous.comp_continuousOn hU, ?_⟩
      intro t ht x
      simp only [BUC.postcomp_apply, he t ht x]

theorem postcomp (hu : SpatialRegularity b k s u) (A : E →L[ℝ] F) :
    SpatialRegularity b k s (fun t x ↦ A (u t x)) := by
  induction k generalizing E F with
  | zero => exact zero_postcomp hu A
  | succ k ih =>
      refine ⟨zero_postcomp hu.zero A, fun t ht ↦ A.differentiable.comp (hu.differentiable ht), ?_⟩
      let B : (ℝ^2 →L[ℝ] E) →L[ℝ] ℝ^2 →L[ℝ] F := ContinuousLinearMap.compL ℝ (ℝ^2) E F A
      apply (ih hu.derivative B).congr
      intro t ht x
      exact (A.hasFDerivAt.comp x (hu.differentiable ht x).hasFDerivAt).fderiv

theorem zero_add (hu : SpatialRegularity b 0 s u) (hv : SpatialRegularity b 0 s v) :
    SpatialRegularity b 0 s (fun t x ↦ u t x + v t x) := by
  cases b with
  | joint m => exact hu.joint.add hv.joint
  | buc =>
      obtain ⟨U, hU, heU⟩ := hu
      obtain ⟨V, hV, heV⟩ := hv
      refine ⟨fun t ↦ U t + V t, hU.add hV, ?_⟩
      intro t ht x
      simp only [BUC.add_apply, heU t ht x, heV t ht x]

theorem add (hu : SpatialRegularity b k s u) (hv : SpatialRegularity b k s v) :
    SpatialRegularity b k s (fun t x ↦ u t x + v t x) := by
  induction k generalizing E with
  | zero => exact zero_add hu hv
  | succ k ih =>
      refine ⟨zero_add hu.zero hv.zero, fun t ht ↦ (hu.differentiable ht).add (hv.differentiable ht), ?_⟩
      apply (ih hu.derivative hv.derivative).congr
      intro t ht x
      exact fderiv_fun_add (hu.differentiable ht x) (hv.differentiable ht x)

theorem prod (hu : SpatialRegularity b k s u) {w : ℝ → ℝ^2 → F}
    (hw : SpatialRegularity b k s w) : SpatialRegularity b k s (fun t x ↦ (u t x, w t x)) := by
  have hp := (hu.postcomp (ContinuousLinearMap.inl ℝ E F)).add
    (hw.postcomp (ContinuousLinearMap.inr ℝ E F))
  apply hp.congr
  intro t _ x
  simp

theorem zero_comp [ProperSpace E] (hu : SpatialRegularity b 0 s u)
    (g : E → F) (hg : ContDiff ℝ ∞ g) : SpatialRegularity b 0 s (fun t x ↦ g (u t x)) := by
  cases b with
  | joint m => exact (hg.of_le (by simp)).comp_contDiffOn hu.joint
  | buc =>
      obtain ⟨U, hU, he⟩ := hu
      refine ⟨fun t ↦ BUC.compContinuous g hg.continuous (U t),
        (BUC.continuous_compContinuous g hg.continuous).comp_continuousOn hU, ?_⟩
      intro t ht x
      simp only [BUC.compContinuous_apply, he t ht x]

theorem comp [FiniteDimensional ℝ E] (hu : SpatialRegularity b k s u) (g : E → F) (hg : ContDiff ℝ ∞ g) :
    SpatialRegularity b k s (fun t x ↦ g (u t x)) := by
  induction k generalizing E F with
  | zero => exact zero_comp hu.zero g hg
  | succ k ih =>
      have hgd : Differentiable ℝ g := hg.differentiable (by simp)
      have hgd' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
      refine ⟨zero_comp hu.zero g hg,
        fun t ht ↦ hgd.comp (hu.differentiable ht), ?_⟩
      let Φ (p : E × (ℝ^2 →L[ℝ] E)) := (fderiv ℝ g p.1).comp p.2
      have hΦ : ContDiff ℝ ∞ Φ := (hgd'.comp contDiff_fst).clm_comp contDiff_snd
      apply (ih (hu.of_succ.prod hu.derivative) Φ hΦ).congr
      intro t ht x
      exact ((hgd (u t x)).hasFDerivAt.comp x (hu.differentiable ht x).hasFDerivAt).fderiv

theorem clm_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {k : ℕ} {s : Set ℝ} {A : ℝ → ℝ^2 → E →L[ℝ] F} {u : ℝ → ℝ^2 → E} (hA : SpatialRegularity b k s A)
    (hu : SpatialRegularity b k s u) : SpatialRegularity b k s (fun t x ↦ A t x (u t x)) :=
  (hA.prod hu).comp (fun p : (E →L[ℝ] F) × E ↦ p.1 p.2) (contDiff_fst.clm_apply contDiff_snd)

/-! BUC representatives and changes of variables. -/

theorem zero_of_continuousOn {U : ℝ → BUC (ℝ^2) E} (hU : ContinuousOn U s) :
    SpatialRegularity .buc 0 s (fun t x ↦ U t x) := ⟨U, hU, fun _ _ _ ↦ rfl⟩

theorem contDiff (hu : SpatialRegularity b k s u) {t : ℝ} (ht : t ∈ s) : ContDiff ℝ k (u t) := by
  induction k generalizing E with
  | zero =>
      apply contDiff_zero.mpr
      cases b with
      | buc =>
          obtain ⟨U, hU, he⟩ := hu
          rw [show u t = (U t : ℝ^2 → E) from (funext (he t ht)).symm]
          exact (U t).continuous
      | joint m =>
          exact hu.joint.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
            (fun x ↦ ⟨ht, mem_univ x⟩)
  | succ k ih =>
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by simp]
      exact contDiff_succ_iff_fderiv.mpr ⟨hu.differentiable ht, by simp, ih hu.derivative⟩

theorem precomp_param {r : Set ℝ}
    (hu : SpatialRegularity .buc k s u) {q : ℝ → ℝ} (hq : ContinuousOn q r) (hm : MapsTo q r s) :
    SpatialRegularity .buc k r (fun t ↦ u (q t)) := by
  induction k generalizing E with
  | zero =>
      obtain ⟨U, hU, he⟩ := hu
      exact ⟨fun t ↦ U (q t), hU.comp hq hm, fun t ht ↦ he (q t) (hm ht)⟩
  | succ k ih =>
      obtain ⟨U, hU, he⟩ := hu.zero
      exact ⟨⟨fun t ↦ U (q t), hU.comp hq hm, fun t ht ↦ he (q t) (hm ht)⟩,
        fun t ht ↦ hu.differentiable (hm ht), ih hu.derivative⟩

section
/-! Continuous BUC representatives of the first two spatial derivatives. -/
theorem exists_derivative_hessian {s : Set ℝ} {u : ℝ → ℝ^2 → E} (hreg : SpatialRegularity .buc 2 s u) :
    ∃ G : ℝ → BUC (ℝ^2) (ℝ^2 →L[ℝ] E),
    ∃ H : ℝ → BUC (ℝ^2) (ℝ^2 →L[ℝ] ℝ^2 →L[ℝ] E),
      ContinuousOn G s ∧ ContinuousOn H s ∧
      (∀ t ∈ s, ∀ x, HasFDerivAt (u t) (G t x) x) ∧
      (∀ t ∈ s, ∀ x, HasFDerivAt (G t) (H t x) x) ∧
      ∀ t ∈ s, ∀ x, H t x = fderiv ℝ (fderiv ℝ (u t)) x := by
  obtain ⟨G, hG, heG⟩ := hreg.derivative.zero
  obtain ⟨H, hH, heH⟩ := hreg.derivative.derivative.zero
  refine ⟨G, H, hG, hH, ?_, ?_, heH⟩
  · intro t ht x
    rw [heG t ht x]
    exact (hreg.differentiable ht x).hasFDerivAt
  · intro t ht x
    have he : (G t : ℝ^2 → ℝ^2 →L[ℝ] E) = fderiv ℝ (u t) := funext (heG t ht)
    rw [he, heH t ht x]
    exact (hreg.derivative.differentiable ht x).hasFDerivAt

/-! BUC regularity is local in its parameter, allowing positive-time restarts. -/

theorem zero_of_locally (hloc : ∀ t ∈ s, ∃ V ∈ 𝓝 t, SpatialRegularity .buc 0 (s ∩ V) u) :
    SpatialRegularity .buc 0 s u := by
  have hex (t : ℝ) (ht : t ∈ s) : ∃ U : BUC (ℝ^2) E, ∀ x, U x = u t x := by
    obtain ⟨V, hV, W, _, heW⟩ := hloc t ht
    exact ⟨W t, heW t ⟨ht, mem_of_mem_nhds hV⟩⟩
  choose! U he using hex
  refine ⟨U, ?_, he⟩
  intro t ht
  obtain ⟨V, hV, W, hW, heW⟩ := hloc t ht
  have heq : EqOn U W (s ∩ V) := by
    intro r hr
    apply BUC.ext
    intro x
    exact (he r hr.1 x).trans (heW r hr x).symm
  exact (continuousWithinAt_inter hV).mp ((hW.congr heq) t ⟨ht, mem_of_mem_nhds hV⟩)

theorem of_locally (hloc : ∀ t ∈ s, ∃ V ∈ 𝓝 t, SpatialRegularity .buc k (s ∩ V) u) :
    SpatialRegularity .buc k s u := by
  induction k generalizing E with
  | zero => exact zero_of_locally hloc
  | succ k ih =>
      refine ⟨zero_of_locally ?_, ?_, ih ?_⟩
      · intro t ht
        obtain ⟨V, hV, hU⟩ := hloc t ht
        exact ⟨V, hV, hU.zero⟩
      · intro t ht
        obtain ⟨V, hV, hU⟩ := hloc t ht
        exact hU.differentiable ⟨ht, mem_of_mem_nhds hV⟩
      · intro t ht
        obtain ⟨V, hV, hU⟩ := hloc t ht
        exact ⟨V, hV, hU.derivative⟩

theorem continuousOn_eval (hu : SpatialRegularity .buc k s u) :
    ContinuousOn (fun p : ℝ × ℝ^2 ↦ u p.1 p.2) (s ×ˢ univ) := by
  obtain ⟨U, hU, he⟩ := hu.zero
  apply (BUC.continuousOn_eval_path hU).congr
  intro p hp
  exact (he p.1 hp.1 p.2).symm
end

section
theorem zero_function (k : ℕ) (s : Set ℝ) :
    SpatialRegularity .buc k s (fun (_ : ℝ) (_ : ℝ^2) ↦ (0 : E)) := by
  induction k generalizing E with
  | zero => exact ⟨fun _ ↦ 0, continuous_const.continuousOn, fun _ _ _ ↦ rfl⟩
  | succ k ih =>
      refine ⟨⟨fun _ ↦ 0, continuous_const.continuousOn, fun _ _ _ ↦ rfl⟩,
        fun _ _ ↦ differentiable_const _, ?_⟩
      apply (ih (E := ℝ^2 →L[ℝ] E)).congr
      intro t _ x
      simp

theorem finset_sum {ι : Type*} (I : Finset ι) {U : ι → ℝ → ℝ^2 → E}
    (hU : ∀ i ∈ I, SpatialRegularity .buc k s (U i)) :
    SpatialRegularity .buc k s (fun t x ↦ ∑ i ∈ I, U i t x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero_function (E := E) k s
  | @insert a I ha ih =>
      have hsum := (hU a (Finset.mem_insert_self _ _)).add
        (ih (fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)))
      simpa only [Finset.sum_insert ha] using hsum

variable {A ι : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [Fintype ι]

theorem of_clm_apply_basis (b : OrthonormalBasis ι ℝ A) (w : ℝ → ℝ^2 → A →L[ℝ] F)
    (hw : ∀ i, SpatialRegularity .buc k s (fun t x ↦ w t x (b i))) : SpatialRegularity .buc k s w := by
  let B (i : ι) : F →L[ℝ] A →L[ℝ] F := StrongDual.smulRightL ℝ A F (innerSL ℝ (b i))
  have hsum : SpatialRegularity .buc k s (fun t x ↦ ∑ i, B i (w t x (b i))) :=
    finset_sum Finset.univ (fun i _ ↦ (hw i).postcomp (B i))
  apply hsum.congr
  intro t _ x
  ext v
  rw [sum_apply]
  change w t x v = ∑ i, inner ℝ (b i) v • w t x (b i)
  simp_rw [← map_smul]
  rw [← map_sum, b.sum_repr']

theorem of_fderiv_apply_basis (b : OrthonormalBasis ι ℝ (ℝ^2))
    (hu : SpatialRegularity .buc 0 s u) (hd : ∀ t ∈ s, Differentiable ℝ (u t))
    (hv : ∀ i, SpatialRegularity .buc k s (fun t x ↦ fderiv ℝ (u t) x (b i))) :
    SpatialRegularity .buc (k + 1) s u := ⟨hu, hd, of_clm_apply_basis b (fun t ↦ fderiv ℝ (u t)) hv⟩
end

end SpatialRegularity
end SpiralWave
