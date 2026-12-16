/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Calculus.TaylorEstimates

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function InnerProductSpace MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Convolution Laplacian NNReal Topology

/-! Joint continuity of a uniformly bounded family of linear operators. -/
theorem continuous_apply_of_uniform_bound
    {A E F : Type*} [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : A → E →L[ℝ] F) (M : ℝ) (hbound : ∀ t u, ‖S t u‖ ≤ M * ‖u‖)
    (hstrong : ∀ u, Continuous (fun t ↦ S t u)) : Continuous (fun p : A × E ↦ S p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hsmall : Tendsto (fun q : A × E ↦ S q.1 (q.2 - p.2)) (𝓝 p) (𝓝 0) := by
    apply squeeze_zero_norm (fun q : A × E ↦ hbound q.1 (q.2 - p.2))
    have hc : Continuous (fun q : A × E ↦ M * ‖q.2 - p.2‖) := by fun_prop
    simpa only [ContinuousAt, sub_self, norm_zero, mul_zero] using hc.continuousAt (x := p)
  have hfixed : Tendsto (fun q : A × E ↦ S q.1 p.2) (𝓝 p) (𝓝 (S p.1 p.2)) :=
    ((hstrong p.2).comp continuous_fst).continuousAt
  have hh := hsmall.add hfixed
  simpa only [ContinuousAt, map_sub, sub_add_cancel, zero_add] using hh

open Metric in
/-- Compactness follows from a bounded equicontinuous family on one compact
window if distances there control distances between the outputs. -/
theorem isCompact_closure_of_window {α K E Y : Type*} [MetricSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [ProperSpace E] [MetricSpace Y] [CompleteSpace Y]
    {D : Set α} {B : α → Y} (f : α → K →ᵇ E) (M L : ℝ)
    (hb : ∀ u ∈ D, ∀ x, ‖f u x‖ ≤ M)
    (hl : ∀ u ∈ D, ∀ x y, dist (f u x) (f u y) ≤ L * dist x y)
    (hd : ∀ u v, dist (B u) (B v) ≤ dist (f u) (f v)) :
    IsCompact (closure (B '' D)) := by
  have hc : IsCompact (closure (f '' D)) := by
    apply BoundedContinuousFunction.arzela_ascoli (closedBall (0 : E) M) (isCompact_closedBall _ _)
    · rintro _ x ⟨u, hu, rfl⟩
      simpa only [mem_closedBall, dist_zero_right] using hb u hu x
    · apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ ↦ L * r)
        (by simpa using (continuous_id.const_mul L).tendsto (0 : ℝ))
      rintro x y ⟨_, u, hu, rfl⟩
      exact hl u hu x y
  suffices TotallyBounded (B '' D) from this.closure.isCompact_of_isClosed isClosed_closure
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  obtain ⟨s, hs, hfin, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded (hc.totallyBounded.subset subset_closure) ε hε
  obtain ⟨t, _, ht, rfl⟩ := hfin.exists_subset_finite_image_eq hs
  refine ⟨B '' t, ht.image _, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, hdist⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem f hu))
  exact mem_iUnion₂.mpr ⟨B v, mem_image_of_mem B hv, (hd u v).trans_lt (mem_ball.mp hdist)⟩

/-! The Banach space of bounded uniformly continuous functions. -/

section
variable (α E : Type*) [UniformSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniformly continuous functions form a real submodule of bounded continuous
functions, with the inherited supremum norm. -/
def bucSubmodule : Submodule ℝ (α →ᵇ E) where
  carrier := {u | UniformContinuous u}
  zero_mem' := uniformContinuous_const
  add_mem' := fun hu hv ↦ hu.add hv
  smul_mem' := fun c _ hu ↦ hu.const_smul c

abbrev BUC : Type _ := ↥(bucSubmodule α E)

namespace BUC
variable {α E}

instance : CoeFun (BUC α E) (fun _ ↦ α → E) := ⟨fun u ↦ u.val⟩

@[ext] theorem ext {u v : BUC α E} (h : ∀ x, u x = v x) : u = v := by
  apply Subtype.ext
  exact BoundedContinuousFunction.ext h

theorem uniformContinuous (u : BUC α E) : UniformContinuous u := u.property

theorem continuous (u : BUC α E) : Continuous u := u.uniformContinuous.continuous

theorem continuous_eval : Continuous (fun p : BUC α E × α ↦ p.1 p.2) := by
  have hc : Continuous (fun p : BUC α E × α ↦ p.1.val) := continuous_subtypeVal.comp continuous_fst
  exact hc.eval continuous_snd

theorem continuousOn_eval_path {T : Type*} [TopologicalSpace T]
    {v : T → BUC α E} {s : Set T} (hv : ContinuousOn v s) :
    ContinuousOn (fun p : T × α ↦ v p.1 p.2) (s ×ˢ Set.univ) := by
  have hm : Set.MapsTo (Prod.fst : T × α → T) (s ×ˢ Set.univ) s := fun _ hp ↦ hp.1
  have hp : ContinuousOn (fun p : T × α ↦ (v p.1, p.2)) (s ×ˢ Set.univ) :=
    (hv.comp continuous_fst.continuousOn hm).prodMk continuous_snd.continuousOn
  exact continuous_eval.comp_continuousOn hp

@[simp] theorem zero_apply (x : α) : (0 : BUC α E) x = 0 := rfl

@[simp] theorem add_apply (u v : BUC α E) (x : α) : (u + v) x = u x + v x := rfl

@[simp] theorem sub_apply (u v : BUC α E) (x : α) : (u - v) x = u x - v x := rfl

@[simp] theorem smul_apply (c : ℝ) (u : BUC α E) (x : α) : (c • u) x = c • u x := rfl

theorem norm_apply_le (u : BUC α E) (x : α) : ‖u x‖ ≤ ‖u‖ := u.val.norm_coe_le_norm x

theorem norm_le {u : BUC α E} {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ ∀ x, ‖u x‖ ≤ C := BoundedContinuousFunction.norm_le hC

theorem dist_apply_le (u v : BUC α E) (x : α) : dist (u x) (v x) ≤ dist u v :=
  BoundedContinuousFunction.dist_coe_le_dist x

/-- Bundle a uniformly continuous function with a global norm bound. -/
def ofBounded (u : α → E) (hu : UniformContinuous u) (hb : ∃ C, ∀ x, ‖u x‖ ≤ C) : BUC α E :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup u hu.continuous hb.choose hb.choose_spec, hu⟩

def ofCompact {g : α → E} (hc : Continuous g) (hs : HasCompactSupport g) : BUC α E :=
  ofBounded g (hs.uniformContinuous_of_continuous hc) (hs.exists_bound_of_continuous hc)

@[simp] theorem ofCompact_apply {g : α → E} (hc : Continuous g) (hs : HasCompactSupport g)
    (x : α) : ofCompact hc hs x = g x := rfl

theorem isClosed : IsClosed (bucSubmodule α E : Set (α →ᵇ E)) := by
  apply isClosed_of_closure_subset
  intro u hu
  have : (𝓝[(bucSubmodule α E : Set (α →ᵇ E))] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hu
  have hlim : Tendsto (id : (α →ᵇ E) → (α →ᵇ E))
      (𝓝[(bucSubmodule α E : Set (α →ᵇ E))] u) (𝓝 u) := nhdsWithin_le_nhds
  exact (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim).uniformContinuous
    (Filter.Eventually.frequently self_mem_nhdsWithin)

instance [CompleteSpace E] : CompleteSpace (BUC α E) :=
  (isClosed (α := α) (E := E)).isComplete.completeSpace_coe

/-- Pointwise evaluation is continuous linear with operator norm at most one. -/
def evaluation (x : α) : BUC α E →L[ℝ] E :=
  ({ toFun := fun u ↦ u x
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : BUC α E →ₗ[ℝ] E).mkContinuous 1
    (fun u ↦ by simpa using u.norm_apply_le x)

@[simp] theorem evaluation_apply (x : α) (u : BUC α E) : evaluation x u = u x := rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A globally Lipschitz reaction acts pointwise on BUC. -/
def compLipschitz (g : E → F) {C : ℝ≥0} (hg : LipschitzWith C g) (u : BUC α E) : BUC α F :=
  ⟨BoundedContinuousFunction.comp g hg u.val, hg.uniformContinuous.comp u.uniformContinuous⟩

@[simp] theorem compLipschitz_apply (g : E → F) {C : ℝ≥0} (hg : LipschitzWith C g)
    (u : BUC α E) (x : α) : compLipschitz g hg u x = g (u x) := rfl

theorem lipschitz_compLipschitz (g : E → F) {C : ℝ≥0} (hg : LipschitzWith C g) :
    LipschitzWith C (compLipschitz (α := α) g hg) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  exact (BoundedContinuousFunction.lipschitz_comp hg).dist_le_mul u.val v.val

variable {β : Type*} [UniformSpace β]

/-- Pullback along a uniformly continuous map is a bounded linear operator on
BUC with operator norm at most one. -/
def precomp (g : β → α) (hg : UniformContinuous g) : BUC α E →L[ℝ] BUC β E :=
  ({ toFun := fun u ↦ ⟨u.val.compContinuous ⟨g, hg.continuous⟩,
        u.uniformContinuous.comp hg⟩
     map_add' := fun _ _ ↦ by ext x; rfl
     map_smul' := fun _ _ ↦ by ext x; rfl } : BUC α E →ₗ[ℝ] BUC β E).mkContinuous 1
    (fun u ↦ (norm_le (by positivity)).mpr fun x ↦ by simpa using u.norm_apply_le (g x))

theorem norm_precomp_le (g : β → α) (hg : UniformContinuous g) (u : BUC α E) :
    ‖precomp g hg u‖ ≤ ‖u‖ := (norm_le (norm_nonneg _)).mpr fun x ↦ u.norm_apply_le (g x)
end BUC
end

namespace BUC
/-! Continuous state-space maps act continuously on BUC when closed balls
in the state space are compact. No global bound on their derivatives is needed. -/

section
variable {α E F : Type*} [UniformSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [ProperSpace E]
def compContinuous (g : E → F) (hg : Continuous g) (u : BUC α E) : BUC α F :=
  have hu (x : α) : u x ∈ Metric.closedBall (0 : E) ‖u‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using u.norm_apply_le x
  have hk := isCompact_closedBall (0 : E) ‖u‖
  ofBounded (fun x ↦ g (u x))
    (uniformContinuousOn_univ.mp ((hk.uniformContinuousOn_of_continuous hg.continuousOn).comp
      u.uniformContinuous.uniformContinuousOn (fun x _ ↦ hu x))) (by
        obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
        exact ⟨M, fun x ↦ hM _ (hu x)⟩)

@[simp] theorem compContinuous_apply (g : E → F) (hg : Continuous g)
    (u : BUC α E) (x : α) : compContinuous g hg u x = g (u x) := rfl

theorem continuous_compContinuous (g : E → F) (hg : Continuous g) :
    Continuous (compContinuous (α := α) g hg) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := uniform_at_compact (isCompact_closedBall (0 : E) ‖u‖)
    hg (half_pos hε)
  refine ⟨δ, hδ, fun v hv ↦ ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (norm_le (half_pos hε).le).mpr
  intro x
  rw [sub_apply, compContinuous_apply, compContinuous_apply, ← dist_eq_norm]
  exact (hclose _ _ (by simpa using u.norm_apply_le x) ((dist_apply_le v u x).trans_lt hv)).le
end

/-! Compact families in BUC and the joint continuity required on time slabs. -/

variable {α E : Type*} [PseudoMetricSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compact subsets of BUC have a common spatial modulus of continuity. -/
theorem compact_uniform_modulus {K : Set (BUC α E)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ K, ∀ x y : α, dist x y < δ → dist (u x) (u y) < ε := by
  obtain ⟨s, _, hs, hcover⟩ := hK.finite_cover_balls (e := ε / 3) (by positivity)
  have hc : ∀ᶠ p in uniformity α, ∀ v ∈ s, dist (v p.1) (v p.2) < ε / 3 :=
    hs.eventually_all.mpr fun v _ ↦
      v.uniformContinuous (Metric.dist_mem_uniformity (show 0 < ε / 3 by positivity))
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp hc
  refine ⟨δ, hδ, fun u hu x y hxy ↦ ?_⟩
  obtain ⟨v, hvs, huv⟩ := mem_iUnion₂.mp (hcover hu)
  have huv' : dist u v < ε / 3 := huv
  have hv : dist (v x) (v y) < ε / 3 := hd hxy v hvs
  have hleft := dist_apply_le u v x
  have hright := dist_apply_le v u y
  rw [dist_comm v u] at hright
  have htri := dist_triangle4 (u x) (v x) (v y) (u y)
  linarith

/-- Norm continuity into BUC gives joint uniform continuity on each compact time slab. -/
theorem uniformContinuousOn_slab {u : ℝ → BUC α E} {T : ℝ} (hu : ContinuousOn u (Icc 0 T)) :
    UniformContinuousOn (fun p : ℝ × α ↦ u p.1 p.2) (Icc 0 T ×ˢ univ) := by
  have hK := isCompact_Icc.image_of_continuousOn hu
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  obtain ⟨δx, hδx, hx⟩ := compact_uniform_modulus hK (ε := ε / 2) (by positivity)
  obtain ⟨δt, hδt, ht⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hu) (ε / 2) (by positivity)
  refine ⟨min δx δt, lt_min hδx hδt, fun p hp q hq hpq ↦ ?_⟩
  rw [Prod.dist_eq] at hpq
  have hspace := hx (u p.1) (mem_image_of_mem u hp.1) p.2 q.2
    ((le_max_right _ _).trans_lt (hpq.trans_le (min_le_left _ _)))
  have htime := ht p.1 hp.1 q.1 hq.1
    ((le_max_left _ _).trans_lt (hpq.trans_le (min_le_right _ _)))
  have heval := dist_apply_le (u p.1) (u q.1) q.2
  have htri := dist_triangle (u p.1 p.2) (u p.1 q.2) (u q.1 q.2)
  linarith

theorem isBounded_slab {u : ℝ → BUC α E} {T : ℝ} (hu : ContinuousOn u (Icc 0 T)) :
    Bornology.IsBounded ((fun p : ℝ × α ↦ u p.1 p.2) '' (Icc 0 T ×ˢ univ)) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hu).isBounded.exists_norm_le
  exact isBounded_iff_forall_norm_le.mpr ⟨B, forall_mem_image.mpr fun p hp ↦
    (norm_apply_le _ _).trans (hB _ (mem_image_of_mem u hp.1))⟩

section
variable {X P : Type*} [UniformSpace X] [NormedAddCommGroup P] [NormedSpace ℝ P]

local instance : NormedAddCommGroup (P →L[ℝ] BUC X E) := ContinuousLinearMap.toNormedAddCommGroup

/-- Continuous candidate derivatives in the supremum norm upgrade pointwise
parameter differentiation to Fréchet differentiation in BUC. -/
theorem hasFDerivAt_of_eval {u : P → BUC X E}
    {T : P → P →L[ℝ] BUC X E} (hT : Continuous T)
    (hd : ∀ p x, HasFDerivAt (fun q ↦ u q x) ((evaluation x).comp (T p)) p) (p : P) :
    HasFDerivAt u (T p) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, ht⟩ := Metric.continuousAt_iff.mp (hT.continuousAt (x := p)) ε hε
  filter_upwards [Metric.ball_mem_nhds p hδ] with q hq
  apply (norm_le (mul_nonneg hε.le (norm_nonneg (q - p)))).mpr
  intro x
  refine (convex_ball p δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun y _ ↦ (hd y x).hasFDerivWithinAt) (φ := (evaluation x).comp (T p))
    (fun y hy ↦ ?_) (Metric.mem_ball_self hδ) hq
  apply ContinuousLinearMap.opNorm_le_bound _ hε.le
  intro v
  have hh := ht hy
  rw [dist_eq_norm] at hh
  exact (((T y - T p) v).norm_apply_le x).trans
    (((T y - T p).le_opNorm v).trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg v)))

end

/-! Bounded linear maps act pointwise on BUC. -/

section
variable {α E F : Type*} [UniformSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise application of a bounded linear map. -/
def postcomp (L : E →L[ℝ] F) : BUC α E →L[ℝ] BUC α F :=
  ({ toFun := compLipschitz L L.lipschitzWith
     map_add' := fun u v ↦ by ext x; exact L.map_add _ _
     map_smul' := fun c u ↦ by ext x; exact L.map_smul c _ } :
      BUC α E →ₗ[ℝ] BUC α F).mkContinuous ‖L‖ (fun u ↦ by
        apply (norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        intro x
        exact (L.le_opNorm (u x)).trans
          (mul_le_mul_of_nonneg_left (u.norm_apply_le x) (norm_nonneg _)))

@[simp] theorem postcomp_apply (L : E →L[ℝ] F) (u : BUC α E) (x : α) :
    postcomp L u x = L (u x) := rfl

theorem norm_postcomp_le (L : E →L[ℝ] F) (u : BUC α E) : ‖postcomp L u‖ ≤ ‖L‖ * ‖u‖ := by
  apply (norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro x
  exact (L.le_opNorm (u x)).trans
    (mul_le_mul_of_nonneg_left (u.norm_apply_le x) (norm_nonneg _))

end

/-! A finite orthonormal basis reconstructs BUC fields of linear maps from their values. -/

section
variable {α E F ι : Type*} [UniformSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

def ofBasisApply (b : OrthonormalBasis ι ℝ E) (u : ι → BUC α F) : BUC α (E →L[ℝ] F) :=
  ∑ i, postcomp (StrongDual.smulRightL ℝ E F (innerSL ℝ (b i))) (u i)

theorem ofBasisApply_apply (b : OrthonormalBasis ι ℝ E) (u : ι → BUC α F) (x : α) (v : E) :
    ofBasisApply b u x v = ∑ i, inner ℝ (b i) v • u i x := by
  change (evaluation x (∑ i, postcomp
    (StrongDual.smulRightL ℝ E F (innerSL ℝ (b i))) (u i))) v = _
  rw [map_sum, sum_apply]
  rfl

theorem ofBasisApply_eq (b : OrthonormalBasis ι ℝ E) (u : ι → BUC α F)
    (w : α → E →L[ℝ] F) (hw : ∀ i x, u i x = w x (b i)) (x : α) : ofBasisApply b u x = w x := by
  ext v
  rw [ofBasisApply_apply]
  simp_rw [hw, ← map_smul]
  rw [← map_sum, b.sum_repr']
end

/-! Translations are isometries on BUC and act continuously in the shift. -/

section
variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E] [NormedSpace ℝ E]

def translate (a : V) : BUC V E →L[ℝ] BUC V E :=
  precomp (fun x ↦ x + a) (uniformContinuous_id.add uniformContinuous_const)

@[simp] theorem translate_apply (a : V) (u : BUC V E) (x : V) : translate a u x = u (x + a) := rfl

@[simp] theorem translate_zero (u : BUC V E) : translate (0 : V) u = u := by
  ext x
  simp

theorem translate_add (a b : V) (u : BUC V E) :
    translate a (translate b u) = translate (a + b) u := by
  ext x
  simp [add_assoc]

@[simp] theorem norm_translate (a : V) (u : BUC V E) : ‖translate a u‖ = ‖u‖ := by
  apply le_antisymm
  · exact norm_precomp_le _ _ _
  · apply (norm_le (norm_nonneg _)).mpr
    intro x
    simpa using (translate a u).norm_apply_le (x - a)

/-- Translation is continuous in the supremum norm precisely on the BUC space
used for the evolution; no compact support assumption is needed. -/
theorem uniformContinuous_translate
    (u : BUC V E) : UniformContinuous (fun a : V ↦ translate a u) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := Metric.uniformContinuous_iff.mp u.uniformContinuous
    (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun {a b} hab ↦ ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (norm_le (by positivity : 0 ≤ ε / 2)).mpr
  intro x
  rw [sub_apply, translate_apply, translate_apply, ← dist_eq_norm]
  apply (hh ?_).le
  simpa only [dist_eq_norm, add_sub_add_left_eq_sub] using hab

theorem continuous_translate (u : BUC V E) : Continuous (fun a : V ↦ translate a u) :=
  u.uniformContinuous_translate.continuous
end

/-! Bounded uniformly continuous operator fields act on BUC, and translations act jointly continuously. -/

section
variable {X E F : Type*} [UniformSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance operatorFieldNormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance operatorFieldNormedSpace : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace

theorem uniformContinuous_action (A : BUC X (E →L[ℝ] F)) (u : BUC X E) :
    UniformContinuous (fun x ↦ A x (u x)) := by
  rw [UniformContinuous, Metric.uniformity_basis_dist.tendsto_right_iff]
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := exists_pos_mul_lt hε (‖A‖ + ‖u‖)
  filter_upwards [A.uniformContinuous (Metric.dist_mem_uniformity hδ),
    u.uniformContinuous (Metric.dist_mem_uniformity hδ)] with p hA hu
  rw [add_mul] at he
  refine (dist_triangle _ (A p.1 (u p.2)) _).trans_lt ((add_le_add ?_ ?_).trans_lt he)
  · exact ((A p.1).dist_le_opNorm _ _).trans
      (mul_le_mul (A.norm_apply_le _) hu.le dist_nonneg (norm_nonneg _))
  · rw [dist_eq_norm, ← _root_.sub_apply, mul_comm]
    exact ((A p.1 - A p.2).le_opNorm _).trans
      (mul_le_mul (by rw [← dist_eq_norm]; exact hA.le) (u.norm_apply_le _) (norm_nonneg _) hδ.le)

theorem norm_action_apply_le (A : BUC X (E →L[ℝ] F)) (u : BUC X E) (x : X) :
    ‖A x (u x)‖ ≤ ‖A‖ * ‖u‖ :=
  ((A x).le_opNorm _).trans (mul_le_mul (A.norm_apply_le x) (u.norm_apply_le x)
    (norm_nonneg _) (norm_nonneg _))

def actionL : BUC X (E →L[ℝ] F) →L[ℝ] BUC X E →L[ℝ] BUC X F :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun u ↦ ofBounded (fun x ↦ A x (u x)) (uniformContinuous_action A u)
            ⟨‖A‖ * ‖u‖, norm_action_apply_le A u⟩
          map_add' := fun u v ↦ by ext x; exact (A x).map_add _ _
          map_smul' := fun c u ↦ by ext x; exact (A x).map_smul c _ }
      map_add' := fun A B ↦ by ext u x; rfl
      map_smul' := fun c A ↦ by ext u x; rfl } 1 (fun A u ↦ by
    rw [one_mul]
    exact (norm_le (by positivity)).mpr (norm_action_apply_le A u))

theorem norm_action_le (A : BUC X (E →L[ℝ] F)) (u : BUC X E) : ‖actionL A u‖ ≤ ‖A‖ * ‖u‖ :=
  (norm_le (by positivity)).mpr (norm_action_apply_le A u)

variable {V : Type*} [NormedAddCommGroup V]

theorem continuous_translate_joint : Continuous (fun p : V × BUC V E ↦ translate p.1 p.2) := by
  refine continuous_apply_of_uniform_bound (translate (V := V) (E := E)) 1 ?_ continuous_translate
  intro t u
  rw [norm_translate, one_mul]

variable {T : Type*} [TopologicalSpace T]

theorem continuous_translate_comp {b : T → V} {u : T → BUC V E}
    (hb : Continuous b) (hu : Continuous u) :
    Continuous (fun t ↦ translate (b t) (u t)) := continuous_translate_joint.comp (hb.prodMk hu)
end

/-! The trace of a BUC Hessian is a BUC Laplacian. -/
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def hessianTrace : (ℝ^2 →L[ℝ] ℝ^2 →L[ℝ] E) →L[ℝ] E :=
  ∑ i : Fin 2, (ContinuousLinearMap.apply ℝ E (EuclideanSpace.basisFun (Fin 2) ℝ i)).comp
    (ContinuousLinearMap.apply ℝ (ℝ^2 →L[ℝ] E) (EuclideanSpace.basisFun (Fin 2) ℝ i))

theorem hessianTrace_apply (A : ℝ^2 →L[ℝ] ℝ^2 →L[ℝ] E) :
    hessianTrace A = ∑ i : Fin 2, A (EuclideanSpace.basisFun (Fin 2) ℝ i)
      (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  simp only [hessianTrace, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

theorem hessianTrace_fderiv (u : ℝ^2 → E) (x : ℝ^2) :
    hessianTrace (fderiv ℝ (fderiv ℝ u) x) = Δ u x := by
  rw [hessianTrace_apply,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
end BUC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem hasDerivAt_of_continuous_rightDerivative_on_Ioi {u v : ℝ → E} {b : ℝ}
    (hu : Continuous u) (hv : ContinuousOn v (Ioi b))
    (hd : ∀ s > b, HasDerivWithinAt u (v s) (Ici s) s)
    {t : ℝ} (ht : b < t) : HasDerivAt u (v t) t := by
  let a := (b + t) / 2
  have ha : b < a := by dsimp only [a]; linarith
  have hat : a < t := by dsimp only [a]; linarith
  let w (s : ℝ) := v (max s a)
  have hw : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have hs : b < max s a := ha.trans_le (le_max_right s a)
    exact ((hv (max s a) hs).continuousAt (Ioi_mem_nhds hs)).comp
      (f := fun r : ℝ ↦ max r a) (x := s)
      (continuous_id.max continuous_const).continuousAt
  have hp0 : HasDerivAt (fun s : ℝ ↦ ∫ r in t..s, w r) (w t) t :=
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable t t)
      (hw.stronglyMeasurableAtFilter volume (𝓝 t)) hw.continuousAt
  have hwt : w t = v t := by simp only [w, max_eq_left hat.le]
  rw [← hwt]
  apply (hp0.const_add (u t)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hat] with s hs
  have hder (r : ℝ) (hr : r ∈ Ioo (min t s) (max t s)) : HasDerivWithinAt u (w r) (Ioi r) r := by
    have har : a < r := (lt_min hat hs).trans hr.1
    simpa only [w, max_eq_left har.le] using
      (hd r (ha.trans har)).mono Ioi_subset_Ici_self
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right hu.continuousOn hder
    (hw.intervalIntegrable (μ := volume) t s)]
  abel

theorem hasDerivAt_of_continuous_rightDerivative {u v : ℝ → E}
    (hu : Continuous u) (hv : ContinuousOn v (Ioi 0))
    (hd : ∀ s > 0, HasDerivWithinAt u (v s) (Ici s) s)
    {t : ℝ} (ht : 0 < t) : HasDerivAt u (v t) t :=
  hasDerivAt_of_continuous_rightDerivative_on_Ioi hu hv hd ht
end SpiralWave
