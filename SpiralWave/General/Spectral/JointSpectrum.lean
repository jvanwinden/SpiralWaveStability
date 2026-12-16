/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.FunctionSpaces.ComplexWeightedSpace

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function Metric Set
open scoped NNReal Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

def ApproxMode (T : X →L[ℂ] X) (z : ℂ) (u : ℕ → X) : Prop :=
  Tendsto (fun j ↦ ‖T (u j) - z • u j‖) atTop (𝓝 0)

/-- At a point of maximum modulus the resolvent cannot stay bounded.
We express this directly as a statement about unit vectors. -/
theorem exists_peripheral_approximation (A : X →L[ℂ] X) (hne : (spectrum ℂ A).Nonempty) :
    ∃ z ∈ spectrum ℂ A, (∀ w ∈ spectrum ℂ A, ‖w‖ ≤ ‖z‖) ∧
      ∃ u : ℕ → X, (∀ j, ‖u j‖ = 1) ∧ ApproxMode A z u := by
  obtain ⟨z, hz, hmax⟩ :=
    (spectrum.isCompact ℂ A).exists_isMaxOn hne continuous_norm.continuousOn
  refine ⟨z, hz, fun w hw ↦ hmax hw, ?_⟩
  suffices h : ∀ ε > (0 : ℝ), ∃ x : X, ‖x‖ = 1 ∧ ‖A x - z • x‖ < ε by
    obtain ⟨ε, _, hε, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    choose u hu hv using fun j ↦ h (ε j) (hε j)
    exact ⟨u, hu, squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ (hv j).le) hlim⟩
  intro ε hε
  have hf : z ∈ frontier (closedBall (0 : ℂ) ‖z‖) := by
    rw [frontier_closedBall', mem_sphere, dist_zero_right]
  rw [frontier_eq_closure_inter_closure] at hf
  obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.mp hf.2
    (ε / 4) (by positivity)
  rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hw
  rw [dist_comm, dist_eq_norm] at hwz
  obtain ⟨u, hu⟩ := spectrum.notMem_iff.mp
    (show w ∉ spectrum ℂ A from fun hw' ↦ hw.not_ge (hmax hw'))
  let B : X →L[ℂ] X := ↑u⁻¹
  have he (y : X) : w • B y - A (B y) = y := by
    change ((algebraMap ℂ (X →L[ℂ] X) w - A) * B) y = y
    rw [← hu, show (u : X →L[ℂ] X) * B = 1 from u.val_inv]
    rfl
  by_contra! h
  have hl (x : X) : ε * ‖x‖ ≤ ‖A x - z • x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have hn := norm_pos_iff.mpr hx
    have hh := h _ (norm_smul_inv_norm (𝕜 := ℂ) hx)
    rw [map_smul, smul_comm z, ← smul_sub, norm_smul, norm_inv,
      RCLike.norm_ofReal, abs_of_pos hn, inv_mul_eq_div] at hh
    exact (le_div_iff₀ hn).mp hh
  have hs : ‖(w - z) • B‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    have ht := hl (B y)
    rw [show A (B y) - z • B y = (w - z) • B y - y by
      conv_rhs => rhs; rw [← he y]
      rw [sub_smul]
      abel] at ht
    have hb := ht.trans (norm_sub_le _ _)
    rw [smul_apply, norm_smul]
    rw [norm_smul] at hb
    nlinarith [mul_le_mul_of_nonneg_right hwz.le (norm_nonneg (B y))]
  have hi := (isUnit_one_sub_of_norm_lt_one (hs.trans_lt (by norm_num))).mul u.isUnit
  rw [sub_mul, one_mul, smul_mul_assoc, show B * (u : X →L[ℂ] X) = 1 from u.inv_val,
    hu, ← Algebra.algebraMap_eq_smul_one, map_sub] at hi
  exact spectrum.mem_iff.mp hz (by convert hi using 1; abel)

/-- Apply the peripheral spectrum argument to a closed invariant subspace. -/
theorem exists_approxMode_in (T : X →L[ℂ] X) (Y : Submodule ℂ X)
    (hc : IsClosed (Y : Set X)) (hne : ∃ x ∈ Y, x ≠ 0)
    (hT : ∀ x ∈ Y, T x ∈ Y) :
    ∃ (z : ℂ) (u : ℕ → X), (∀ j, ‖u j‖ = 1) ∧ (∀ j, u j ∈ Y) ∧ ApproxMode T z u := by
  obtain ⟨x, hx, hx0⟩ := hne
  let : Nontrivial Y := ⟨⟨⟨x, hx⟩, 0, fun he ↦ hx0 (congrArg Subtype.val he)⟩⟩
  let : CompleteSpace Y := hc.completeSpace_coe
  obtain ⟨z, _, _, u, hu, h⟩ := exists_peripheral_approximation (T.restrict hT) (spectrum.nonempty _)
  exact ⟨z, fun j ↦ u j, hu, fun j ↦ (u j).property, h⟩

omit [CompleteSpace X] in
theorem ApproxMode.of_eq {T : X →L[ℂ] X} {z : ℂ} {u : ℕ → X}
    (hu : ∀ j, T (u j) = z • u j) : ApproxMode T z u := by
  simpa only [ApproxMode, hu, sub_self, norm_zero] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))

/-- A peripheral mode can be chosen to be an eigenvector of both symmetries.
The compactness hypothesis only concerns approximate modes of the original operator. -/
theorem spectrum_lt_one_of_joint_modes (A B C : X →L[ℂ] X)
    (hAB : ∀ x, A (B x) = B (A x)) (hAC : ∀ x, A (C x) = C (A x))
    (hBC : ∀ x, B (C x) = C (B x))
    (hlim : ∀ z : ℂ, 1 ≤ ‖z‖ → ∀ u : ℕ → X, (∀ j, ‖u j‖ = 1) → ApproxMode A z u →
      ∃ x ≠ 0, A x = z • x ∧ (∀ b, ApproxMode B b u → B x = b • x) ∧
        ∀ c, ApproxMode C c u → C x = c • x)
    (hstable : ∀ z b c : ℂ, 1 ≤ ‖z‖ → ∀ x, A x = z • x → B x = b • x → C x = c • x → x = 0) :
    ∀ z ∈ spectrum ℂ A, ‖z‖ < 1 := by
  intro w hw
  by_contra! h
  obtain ⟨z, _, hmax, u, hu, ha⟩ := exists_peripheral_approximation A ⟨w, hw⟩
  have hz := h.trans (hmax w hw)
  obtain ⟨x, hx, he, _⟩ := hlim z hz u hu ha
  let Y := (A - z • (1 : X →L[ℂ] X)).ker
  have hY (x) : x ∈ Y ↔ A x = z • x := sub_eq_zero
  have hYc : IsClosed (Y : Set X) := ContinuousLinearMap.isClosed_ker _
  obtain ⟨b, v, hv, hyv, hb⟩ := exists_approxMode_in B Y hYc ⟨x, (hY x).mpr he, hx⟩
    (fun y hy ↦ (hY _).mpr (by rw [hAB, (hY y).mp hy, map_smul]))
  obtain ⟨y, hy, hey, hby, _⟩ := hlim z hz v hv
    (.of_eq fun j ↦ (hY _).mp (hyv j))
  let Z := (B - b • (1 : X →L[ℂ] X)).ker
  have hZ (x) : x ∈ Z ↔ B x = b • x := sub_eq_zero
  have hZc : IsClosed (Z : Set X) := ContinuousLinearMap.isClosed_ker _
  obtain ⟨c, v, hv, hmem, hc⟩ := exists_approxMode_in C (Y ⊓ Z) (hYc.inter hZc)
    ⟨y, ⟨(hY _).mpr hey, (hZ _).mpr (hby b hb)⟩, hy⟩ (fun u hu ↦
      ⟨(hY _).mpr (by rw [hAC, (hY u).mp hu.1, map_smul]),
       (hZ _).mpr (by rw [hBC, (hZ u).mp hu.2, map_smul])⟩)
  obtain ⟨v₀, hv₀, he₀, hb₀, hc₀⟩ := hlim z hz v hv
    (.of_eq fun j ↦ (hY _).mp (hmem j).1)
  exact hv₀ (hstable z b c hz v₀ he₀ (hb₀ b (.of_eq fun j ↦ (hZ _).mp (hmem j).2)) (hc₀ c hc))

namespace BUC
variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E]

/-- Translations on complex-valued data, with complex linearity. -/
def shift (a : V) : BUC V E →L[ℂ] BUC V E where
  toFun := translate a
  map_add' := map_add _
  map_smul' := fun _ _ ↦ rfl
  cont := (translate a).continuous

@[simp] theorem shift_apply (a : V) (u : BUC V E) (x : V) :
    shift a u x = u (x + a) := rfl

theorem shift_comm (a b : V) (u : BUC V E) :
    shift a (shift b u) = shift b (shift a u) := by
  change translate a (translate b u) = translate b (translate a u)
  rw [translate_add, translate_add, add_comm]

/-- Convergence on each compact set, for sequences with a common global bound. -/
def LocalLimit (u : ℕ → BUC V E) (v : BUC V E) : Prop :=
  (∃ M, ∀ j, ‖u j‖ ≤ M) ∧ ∀ K, IsCompact K →
    TendstoUniformlyOn (fun j x ↦ u j x) v atTop K

def PreservesLocalLimits (A : BUC V E →L[ℂ] BUC V E) : Prop :=
  ∀ u v, LocalLimit u v → ∀ x, Tendsto (fun j ↦ A (u j) x) atTop (𝓝 (A v x))

omit [NormedSpace ℂ E] in
theorem LocalLimit.pointwise {u : ℕ → BUC V E} {v : BUC V E} (h : LocalLimit u v) (x : V) :
    Tendsto (fun j ↦ u j x) atTop (𝓝 (v x)) :=
  (h.2 {x} isCompact_singleton).tendsto_at rfl

theorem PreservesLocalLimits.shift (a : V) : PreservesLocalLimits (BUC.shift (E := E) a) :=
  fun _ _ h x ↦ h.pointwise (x + a)

theorem LocalLimit.mode {u : ℕ → BUC V E} {v : BUC V E} {A : BUC V E →L[ℂ] BUC V E}
    {z : ℂ} {φ : ℕ → ℕ} (h : LocalLimit (u ∘ φ) v) (hφ : StrictMono φ)
    (hc : PreservesLocalLimits A) (ha : ApproxMode A z u) : A v = z • v := by
  ext x
  have he := (hc _ _ h x).sub ((tendsto_const_nhds (x := z)).smul (h.pointwise x))
  have hz : Tendsto (fun j ↦ ‖A (u (φ j)) x - z • u (φ j) x‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ (A (u (φ j)) - z • u (φ j)).norm_apply_le x) (ha.comp hφ.tendsto_atTop)
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique he.norm hz))

variable [ProperSpace E] [ProperSpace V]

omit [NormedSpace ℂ E] in
/-- Arzelà–Ascoli on the whole space with the compact-open topology. -/
theorem localLimit_subseq {u : ℕ → BUC V E} {L : ℝ≥0} {M : ℝ}
    (hb : ∀ j, ‖u j‖ ≤ M) (hl : ∀ j, LipschitzWith L (u j)) :
    ∃ (v : BUC V E) (φ : ℕ → ℕ), StrictMono φ ∧ LocalLimit (u ∘ φ) v := by
  let S : Set C(V, E) := {f | LipschitzWith L f ∧ ∀ x, f x ∈ closedBall 0 M}
  have hs : IsCompact S := by
    apply ArzelaAscoli.isCompact_of_equicontinuous
    · have he : ContinuousMap.toFun '' S =
          {f : V → E | LipschitzWith L f} ∩ {f | ∀ x, f x ∈ closedBall 0 M} := by
        ext f
        exact ⟨by rintro ⟨g, hg, rfl⟩; exact hg,
          fun h ↦ ⟨⟨f, h.1.continuous⟩, h, rfl⟩⟩
      rw [he]
      exact (isCompact_pi_infinite fun _ ↦ isCompact_closedBall _ _).inter_left
        (isClosed_setOfPred_lipschitzWith L)
    · apply Metric.equicontinuous_of_continuity_modulus (fun r ↦ L * r)
        (by simpa only [id_eq, mul_zero] using (continuous_id.const_mul (L : ℝ)).tendsto (0 : ℝ))
      exact fun x y f ↦ f.property.1.dist_le_mul x y
  let U : ℕ → C(V, E) := fun j ↦ ⟨u j, (u j).continuous⟩
  have hu (j) : U j ∈ S := by
    refine ⟨hl j, fun x ↦ ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact ((u j).norm_apply_le x).trans (hb j)
  obtain ⟨v, hv, φ, hφ, hlim⟩ := hs.tendsto_subseq hu
  have hvb (x) : ‖v x‖ ≤ M := by
    simpa only [mem_closedBall, dist_zero_right] using hv.2 x
  exact ⟨ofBounded v hv.1.uniformContinuous ⟨M, hvb⟩, φ, hφ, ⟨M, fun j ↦ hb (φ j)⟩,
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim⟩

/-- A localized, smoothing operator commuting with a cocompact family of translations
has a spectral gap if no joint mode with two fixed translations can be unstable. -/
theorem spectrum_lt_one_of_periodic (A : BUC V E →L[ℂ] BUC V E)
    {D : Set V} {K : Set V} (hK : IsCompact K)
    (hcover : ∀ x, ∃ d ∈ D, ∃ y ∈ K, y + d = x)
    (hcomm : ∀ d ∈ D, ∀ u, A (shift d u) = shift d (A u))
    (hc : PreservesLocalLimits A) {L : ℝ≥0}
    (hl : ∀ u, ‖u‖ = 1 → LipschitzWith L (A u))
    {a b : V} (ha : a ∈ D) (hb : b ∈ D)
    (hstable : ∀ z l r : ℂ, 1 ≤ ‖z‖ → ∀ u, A u = z • u →
      shift a u = l • u → shift b u = r • u → u = 0) :
    ∀ z ∈ spectrum ℂ A, ‖z‖ < 1 := by
  apply spectrum_lt_one_of_joint_modes A (shift a) (shift b) (hcomm _ ha)
    (hcomm _ hb) (shift_comm _ _) _ hstable
  intro z hz u hu hres
  have pick (j : ℕ) : ∃ d ∈ D, ∃ y ∈ K, 1 / 2 < ‖shift d (u j) y‖ := by
    have hex : ¬ ‖u j‖ ≤ 1 / 2 := by rw [hu]; norm_num
    rw [norm_le (by norm_num)] at hex
    push Not at hex
    obtain ⟨x, hx⟩ := hex
    obtain ⟨d, hd, y, hy, rfl⟩ := hcover x
    exact ⟨d, hd, y, hy, hx⟩
  choose d hd y hy hlarge using pick
  let v (j) := shift (d j) (u j)
  have hv (j) : ‖v j‖ = 1 := (norm_translate _ _).trans (hu j)
  -- Smooth before taking the local limit. Commutation transports all three
  -- approximate eigenvalue equations to the smoothed sequence.
  have hw (j) : ‖A (v j)‖ ≤ ‖A‖ := (A.le_opNorm _).trans_eq (by rw [hv, mul_one])
  obtain ⟨f, φ, hφ, hf⟩ := localLimit_subseq hw (fun j ↦ hl _ (hv j))
  have mode (T : BUC V E →L[ℂ] BUC V E)
      (ht : ∀ j, T (v j) = shift (d j) (T (u j))) (hA : ∀ x, T (A x) = A (T x))
      (hc' : PreservesLocalLimits T) (c : ℂ) (h : ApproxMode T c u) : T f = c • f := by
    apply hf.mode hφ hc'
    have htend := h.const_mul ‖A‖
    rw [mul_zero] at htend
    apply squeeze_zero (fun _ ↦ norm_nonneg _) _ htend
    intro j
    rw [hA, ← map_smul, ← map_sub, ht, ← map_smul, ← map_sub]
    apply (A.le_opNorm _).trans_eq
    rw [show ‖shift (d j) _‖ = _ from norm_translate _ _]
  have hne : f ≠ 0 := by
    rintro rfl
    obtain ⟨j, hj, hj'⟩ := ((Metric.tendstoUniformlyOn_iff.mp (hf.2 K hK)
      (1 / 4) (by norm_num)).and
      ((hres.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
    let x := y (φ j)
    have h₀ := hj x (hy _)
    rw [zero_apply, dist_zero_left] at h₀
    have he := (shift (d (φ j)) (A (u (φ j)) - z • u (φ j))).norm_apply_le x
    rw [show ‖shift _ _‖ = _ from norm_translate _ _, map_sub, map_smul, ← hcomm _ (hd _),
      sub_apply, complex_smul_apply, norm_sub_rev] at he
    have hsmall := (norm_le_norm_sub_add _ _).trans_lt (add_lt_add (he.trans_lt hj') h₀)
    rw [norm_smul] at hsmall
    exact (hlarge (φ j)).not_ge ((le_mul_of_one_le_left (norm_nonneg _) hz).trans
      (hsmall.le.trans (by norm_num)))
  exact ⟨f, hne, mode A (fun j ↦ hcomm _ (hd j) _) (fun _ ↦ rfl) hc z hres,
    mode _ (fun j ↦ shift_comm _ _ _) (fun x ↦ (hcomm _ ha x).symm) (.shift a),
    mode _ (fun j ↦ shift_comm _ _ _) (fun x ↦ (hcomm _ hb x).symm) (.shift b)⟩
end BUC
end SpiralWave
