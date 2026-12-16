/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.FunctionSpaces.BUC
public import SpiralWave.General.Calculus.TaylorEstimates

@[expose] public noncomputable section

namespace SpiralWave
open Function Set
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Laplacian

/-! The Banach space of continuous periodic functions, with the supremum norm. -/

section
variable (𝕜 : Type*) [NormedField 𝕜] (P : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def periodicSubmodule : Submodule 𝕜 (ℝ →ᵇ E) where
  carrier := {u | Periodic u P}
  zero_mem' := fun _ ↦ rfl
  add_mem' := fun hu hv t ↦ congrArg₂ (· + ·) (hu t) (hv t)
  smul_mem' := fun c _ hu t ↦ congrArg (c • ·) (hu t)

abbrev PeriodicMap : Type _ := ↥(periodicSubmodule 𝕜 P E)

namespace PeriodicMap
variable {𝕜 P E}

instance : CoeFun (PeriodicMap 𝕜 P E) (fun _ ↦ ℝ → E) := ⟨fun u ↦ u.val⟩

@[ext] theorem ext {u v : PeriodicMap 𝕜 P E} (h : ∀ t, u t = v t) : u = v := by
  apply Subtype.ext
  exact BoundedContinuousFunction.ext h

theorem continuous (u : PeriodicMap 𝕜 P E) : Continuous u := u.val.continuous

theorem periodic (u : PeriodicMap 𝕜 P E) : Periodic u P := u.property

theorem uniformContinuous (hP : 0 < P) (u : PeriodicMap 𝕜 P E) :
    UniformContinuous (u : ℝ → E) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := uniform_at_compact (isCompact_Icc : IsCompact (Icc 0 P))
    u.continuous hε
  refine ⟨δ, hδ, fun {a b} hab ↦ ?_⟩
  have hp : Periodic (fun t ↦ dist (u (t + (a - b))) (u t)) P := by
    intro t
    dsimp only
    rw [add_right_comm, u.periodic, u.periodic]
  obtain ⟨t, ht, he⟩ := hp.exists_mem_Ico hP b 0
  rw [zero_add] at ht
  rw [show b + (a - b) = a by ring] at he
  rw [he]
  exact hclose _ _ ⟨ht.1, ht.2.le⟩ (by simpa [Real.dist_eq] using hab)

/-- A periodic profile evaluated along a uniformly continuous phase. -/
def pullback [NormedSpace ℝ E] {X : Type*} [UniformSpace X]
    (hP : 0 < P) (u : PeriodicMap 𝕜 P E) {φ : X → ℝ} (hφ : UniformContinuous φ) : BUC X E :=
  ⟨u.val.compContinuous ⟨φ, hφ.continuous⟩, (u.uniformContinuous hP).comp hφ⟩

@[simp] theorem add_apply (u v : PeriodicMap 𝕜 P E) (t : ℝ) : (u + v) t = u t + v t := rfl

@[simp] theorem sub_apply (u v : PeriodicMap 𝕜 P E) (t : ℝ) : (u - v) t = u t - v t := rfl

@[simp] theorem smul_apply (c : 𝕜) (u : PeriodicMap 𝕜 P E) (t : ℝ) : (c • u) t = c • u t := rfl

theorem norm_apply_le (u : PeriodicMap 𝕜 P E) (t : ℝ) : ‖u t‖ ≤ ‖u‖ := u.val.norm_coe_le_norm t

theorem norm_le {u : PeriodicMap 𝕜 P E} {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ ∀ t, ‖u t‖ ≤ C := BoundedContinuousFunction.norm_le hC

theorem isClosed : IsClosed (periodicSubmodule 𝕜 P E : Set (ℝ →ᵇ E)) := by
  have he : (periodicSubmodule 𝕜 P E : Set (ℝ →ᵇ E)) = ⋂ t : ℝ, {u : ℝ →ᵇ E | u (t + P) = u t} := by
    ext u
    simp only [mem_iInter, mem_ofPred_eq]
    rfl
  rw [he]
  apply isClosed_iInter
  intro t
  exact isClosed_eq (BoundedContinuousFunction.lipschitz_eval_const (t + P)).continuous
    (BoundedContinuousFunction.lipschitz_eval_const t).continuous

instance [CompleteSpace E] : CompleteSpace (PeriodicMap 𝕜 P E) :=
  (isClosed (𝕜 := 𝕜) (P := P) (E := E)).isComplete.completeSpace_coe

def ofContinuous (hP : P ≠ 0) (u : ℝ → E) (hu : Continuous u) (hp : Periodic u P) :
    PeriodicMap 𝕜 P E :=
  let hb := (hp.isBounded_of_continuous hP hu).exists_norm_le
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup u hu hb.choose
    (fun t ↦ hb.choose_spec _ (mem_range_self t)), hp⟩

def evaluation (t : ℝ) : PeriodicMap 𝕜 P E →L[𝕜] E :=
  ({ toFun := fun u ↦ u t
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : PeriodicMap 𝕜 P E →ₗ[𝕜] E).mkContinuous 1
    (fun u ↦ by simpa using u.norm_apply_le t)

@[simp] theorem evaluation_apply (t : ℝ) (u : PeriodicMap 𝕜 P E) : evaluation t u = u t := rfl
end PeriodicMap
end

/-! Joint continuity of a periodic function and its evaluation point. -/

namespace PeriodicMap
variable {𝕜 : Type*} [RCLike 𝕜] {P : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem continuous_evaluation : Continuous (fun p : PeriodicMap 𝕜 P E × ℝ ↦ p.1 p.2) :=
  (continuous_eval : Continuous (fun p : BoundedContinuousFunction ℝ E × ℝ ↦ p.1 p.2)).comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
end PeriodicMap

/-! Best uniform phase fit on an arbitrary window. -/
variable {E X : Type*} [NormedAddCommGroup E] {w : ℝ → E} {P : ℝ}

/-- The error of the best phase fit to a prescribed function on a window. -/
def phaseFitError (w : ℝ → E) (g : X → E) (φ : X → ℝ) (S : Set X) : ℝ :=
  sInf {d : ℝ | 0 ≤ d ∧ ∃ α : ℝ, ∀ x ∈ S, ‖g x - w (φ x + α)‖ ≤ d}

variable {g : X → E} {φ : X → ℝ} {S : Set X}

theorem phaseFitError_le {B : ℝ} (hB : 0 ≤ B) (α : ℝ) (hb : ∀ x ∈ S, ‖g x - w (φ x + α)‖ ≤ B) :
    phaseFitError w g φ S ≤ B :=
  csInf_le (show BddBelow {d : ℝ | 0 ≤ d ∧ ∃ a : ℝ, ∀ x ∈ S, ‖g x - w (φ x + a)‖ ≤ d}
    from ⟨0, fun _ h ↦ h.1⟩) ⟨hB, α, hb⟩

theorem exists_best_phase (hP : 0 < P) (hw : Continuous w) (hp : Function.Periodic w P)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x ∈ S, ‖g x - w (φ x)‖ ≤ B) :
    0 ≤ phaseFitError w g φ S ∧ ∃ β : ℝ, |β| ≤ P ∧
      ∀ x ∈ S, ‖g x - w (φ x + β)‖ ≤ phaseFitError w g φ S := by
  let D := {d : ℝ | 0 ≤ d ∧ ∃ α : ℝ, ∀ x ∈ S, ‖g x - w (φ x + α)‖ ≤ d}
  let F : Set (ℝ × Icc 0 P) := ⋂ x ∈ S, {p | ‖g x - w (φ x + p.2)‖ ≤ p.1}
  have hc : IsClosed F := by
    refine isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le (continuous_const.sub (hw.comp
      (continuous_const.add (continuous_subtypeVal.comp continuous_snd)))).norm continuous_fst
  have fit : D ⊆ Prod.fst '' F := by
    intro d hd
    obtain ⟨_, a, ha⟩ := hd
    have hper : Periodic (fun b x ↦ w (φ x + b)) P :=
      fun b ↦ funext fun x ↦ by dsimp only; rw [← add_assoc, hp]
    obtain ⟨b, hb', heq⟩ := hper.exists_mem_Ico hP a 0
    rw [zero_add] at hb'
    refine ⟨(d, ⟨b, hb'.1, hb'.2.le⟩), mem_iInter₂.mpr (fun x hx ↦ ?_), rfl⟩
    change ‖g x - w (φ x + b)‖ ≤ d
    rw [← show w (φ x + a) = w (φ x + b) from congrFun heq x]
    exact ha x hx
  have hn : D.Nonempty := ⟨B, hB, 0, fun x hx ↦ by simpa using hb x hx⟩
  have hl : 0 ∈ lowerBounds D := fun _ h ↦ h.1
  have hm := csInf_mem_closure hn ⟨0, hl⟩
  obtain ⟨⟨d, b⟩, hf, he⟩ := closure_minimal fit (isClosedMap_fst_of_compactSpace _ hc) hm
  refine ⟨le_csInf hn hl, b, (abs_of_nonneg b.property.1).trans_le b.property.2, ?_⟩
  change d = phaseFitError w g φ S at he
  rw [← he]
  exact mem_iInter₂.mp hf

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

namespace PeriodicMap
variable {P : ℝ}

def conjugate (u : PeriodicMap ℂ P (ComplexState H)) : PeriodicMap ℂ P (ComplexState H) :=
  ⟨u.val.comp vectorConj vectorConj.lipschitzWith, fun t ↦ congrArg vectorConj (u.periodic t)⟩

@[simp] theorem conjugate_apply (u : PeriodicMap ℂ P (ComplexState H)) (t : ℝ) :
    u.conjugate t = vectorConj (u t) := rfl

@[simp] theorem conjugate_add (u v : PeriodicMap ℂ P (ComplexState H)) :
    (u + v).conjugate = u.conjugate + v.conjugate := by
  apply PeriodicMap.ext
  intro t
  simp

@[simp] theorem conjugate_smul (c : ℂ) (u : PeriodicMap ℂ P (ComplexState H)) :
    (c • u).conjugate = conj c • u.conjugate := by
  apply PeriodicMap.ext
  intro t
  simp [vectorConj_smul]

@[simp] theorem conjugate_sub (u v : PeriodicMap ℂ P (ComplexState H)) :
    (u - v).conjugate = u.conjugate - v.conjugate :=
  PeriodicMap.ext fun t ↦ vectorConj.map_sub (u t) (v t)

end PeriodicMap
end SpiralWave
