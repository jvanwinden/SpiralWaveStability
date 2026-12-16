/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Spectral.SpectralGap
public import SpiralWave.General.Calculus.TaylorEstimates

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function MeasureTheory
open scoped ContDiff Topology

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-! A normalized cokernel functional for identity plus compact operators with a simple kernel. -/
omit [CompleteSpace X] in
theorem isCompactOperator_smulRight (ν : X →L[𝕜] 𝕜) (r : X) : IsCompactOperator (ν.smulRight r) :=
  (isCompactOperator_of_locallyCompactSpace_dom ν).clm_comp
    ((ContinuousLinearMap.id 𝕜 𝕜).smulRight r)

/-! Invertibility of a simple-kernel operator augmented by a normalization equation. -/
def borderedMap (A : X →L[𝕜] X) (H : X →L[𝕜] 𝕜) (r : X) : (X × 𝕜) →L[𝕜] (X × 𝕜) :=
  ((A.comp (ContinuousLinearMap.fst 𝕜 X 𝕜)) -
    (ContinuousLinearMap.snd 𝕜 X 𝕜).smulRight r).prod
    (H.comp (ContinuousLinearMap.fst 𝕜 X 𝕜))

theorem bijective_borderedMap (T : X →L[𝕜] X) (hT : IsCompactOperator T)
    (H : X →L[𝕜] 𝕜) (q r : X) (hH : H q = 1)
    (hker : ∀ x, (1 + T : X →L[𝕜] X) x = 0 → ∃ c : 𝕜, x = c • q)
    (hrange : ∀ x (c : 𝕜), (1 + T : X →L[𝕜] X) x = c • r → c = 0) :
    Bijective (borderedMap (1 + T) H r) := by
  let A : X →L[𝕜] X := 1 + T
  let F := ContinuousLinearMap.fst 𝕜 X 𝕜
  let S := ContinuousLinearMap.snd 𝕜 X 𝕜
  -- The scalar row and column both have finite rank.
  let C := (ContinuousLinearMap.inl 𝕜 X 𝕜).comp (T.comp F) -
    S.smulRight (r, 1) + (H.comp F).smulRight (0, 1)
  have hc : IsCompactOperator C :=
    (((hT.comp_clm F).clm_comp (ContinuousLinearMap.inl 𝕜 X 𝕜)).sub
      (isCompactOperator_smulRight S (r, 1))).add (isCompactOperator_smulRight _ _)
  have he : borderedMap A H r = 1 + C := by
    apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext
    · change x.1 + T x.1 - x.2 • r = x.1 + (T x.1 - x.2 • r + H x.1 • (0 : X))
      rw [smul_zero, add_zero, add_sub_assoc]
    · change H x.1 = x.2 + ((0 : 𝕜) - x.2 * 1 + H x.1 * 1)
      ring
  suffices Injective (borderedMap A H r) by
    rw [he] at this ⊢
    exact bijective_one_add_of_compact_injective C hc this
  have hzero (x : X × 𝕜) (hx : borderedMap A H r x = 0) : x = 0 := by
    have hfirst : A x.1 = x.2 • r := sub_eq_zero.mp (congrArg Prod.fst hx)
    have hsecond : H x.1 = 0 := congrArg Prod.snd hx
    have hx2 := hrange x.1 x.2 hfirst
    have hxA : A x.1 = 0 := by rw [hfirst, hx2, zero_smul]
    obtain ⟨c, hc⟩ := hker x.1 hxA
    have hc0 : c = 0 := by
      have he := congrArg H hc
      simpa only [hsecond, map_smul, hH, smul_eq_mul, mul_one] using he.symm
    apply Prod.ext
    · rw [hc, hc0, zero_smul]
      rfl
    · exact hx2
  intro x y hxy
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hxy, sub_self]

/-- The two components of a single bordered solve give the generalized inverse
and the normalized functional that vanishes on the range. -/
theorem exists_cokernel_and_generalized_inverse (T : X →L[𝕜] X) (hT : IsCompactOperator T)
    (q r : X) (hq0 : q ≠ 0) (hker : ∀ x, (1 + T : X →L[𝕜] X) x = 0 → ∃ c : 𝕜, x = c • q)
    (hrange : ∀ x (c : 𝕜), (1 + T : X →L[𝕜] X) x = c • r → c = 0) :
    ∃ φ : X →L[𝕜] 𝕜, ∃ G : X →L[𝕜] X,
      φ r = 1 ∧ (∀ x, φ ((1 + T : X →L[𝕜] X) x) = 0) ∧
      ∀ x, (1 + T : X →L[𝕜] X) (G x) = x - φ x • r := by
  obtain ⟨H, hH⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hq0
  have hb := bijective_borderedMap T hT H q r hH hker hrange
  let e := ContinuousLinearEquiv.ofBijective (borderedMap (1 + T) H r)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  let J := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl 𝕜 X 𝕜)
  let G := (ContinuousLinearMap.fst 𝕜 X 𝕜).comp J
  let φ := -((ContinuousLinearMap.snd 𝕜 X 𝕜).comp J)
  let A : X →L[𝕜] X := 1 + T
  have solve (x : X) : A (G x) = x - φ x • r := by
    have hh : A (G x) - (J x).2 • r = x := congrArg Prod.fst (e.apply_symm_apply (x, 0))
    rw [show φ x = -(J x).2 from rfl, neg_smul, sub_neg_eq_add, ← sub_eq_iff_eq_add]
    exact hh
  refine ⟨φ, G, ?_, fun x ↦ ?_, solve⟩
  · apply sub_eq_zero.mp
    apply hrange (-G r)
    rw [map_neg, solve, sub_smul, one_smul, neg_sub]
  · apply hrange (x - G (A x))
    rw [map_sub, solve, sub_sub_cancel]

/-! An analytic normalized eigenpair for a polynomial family of bounded operators. -/
def eigenBranchEquation (A J C M : X →L[𝕜] X) (H : X →L[𝕜] 𝕜) (z : (𝕜 × 𝕜) × (X × 𝕜)) : X × 𝕜 :=
  (A z.2.1 + z.1.1 • J z.2.1 - (z.1.1 ^ 2 + z.1.2 ^ 2) • C z.2.1 - z.2.2 • M z.2.1,
    H z.2.1)

omit [CompleteSpace X] in
theorem contDiff_eigenBranchEquation (A J C M : X →L[𝕜] X) (H : X →L[𝕜] 𝕜) :
    ContDiff 𝕜 ω (eigenBranchEquation A J C M H) := by
  unfold eigenBranchEquation
  fun_prop

omit [CompleteSpace X] in
theorem hasFDerivAt_eigenBranchEquation_unknown (A J C M : X →L[𝕜] X) (H : X →L[𝕜] 𝕜) (q : X) :
    HasFDerivAt (fun x : X × 𝕜 ↦ eigenBranchEquation A J C M H (0, x))
      (borderedMap A H (M q)) (q, 0) := by
  let F := ContinuousLinearMap.fst 𝕜 X 𝕜
  let S := ContinuousLinearMap.snd 𝕜 X 𝕜
  have hd := ((A.hasFDerivAt.comp (q, 0) F.hasFDerivAt).sub
    (S.hasFDerivAt.smul (M.hasFDerivAt.comp (q, 0) F.hasFDerivAt))).prodMk
    (H.hasFDerivAt.comp (q, 0) F.hasFDerivAt)
  simpa only [eigenBranchEquation, Prod.fst_zero, Prod.snd_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero, zero_smul, sub_zero, F, S, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Function.comp_def, zero_add, borderedMap] using! hd

theorem exists_analytic_eigenBranch (A J C M : X →L[𝕜] X) (H : X →L[𝕜] 𝕜) (q : X)
    (hq : A q = 0) (hH : H q = 1) (hi : (borderedMap A H (M q)).IsInvertible) :
    ∃ ψ : 𝕜 × 𝕜 → X × 𝕜, AnalyticAt 𝕜 ψ 0 ∧ ψ 0 = (q, 0) ∧
      ∀ᶠ z in 𝓝 (0 : 𝕜 × 𝕜), eigenBranchEquation A J C M H (z, ψ z) = (0, 1) := by
  let F := eigenBranchEquation A J C M H
  have hF : ContDiffAt 𝕜 ω F ((0 : 𝕜 × 𝕜), (q, (0 : 𝕜))) :=
    (contDiff_eigenBranchEquation A J C M H).contDiffAt
  have hpart : (fderiv 𝕜 F ((0 : 𝕜 × 𝕜), (q, (0 : 𝕜)))).comp
      (ContinuousLinearMap.inr 𝕜 (𝕜 × 𝕜) (X × 𝕜)) = borderedMap A H (M q) := by
    have hd := (hF.hasStrictFDerivAt_fderiv (by simp)).hasFDerivAt.comp (q, (0 : 𝕜))
      (ContinuousLinearMap.inr 𝕜 (𝕜 × 𝕜) (X × 𝕜)).hasFDerivAt
    exact hd.unique (hasFDerivAt_eigenBranchEquation_unknown A J C M H q)
  have hi' : ((fderiv 𝕜 F ((0 : 𝕜 × 𝕜), (q, (0 : 𝕜)))).comp
      (ContinuousLinearMap.inr 𝕜 (𝕜 × 𝕜) (X × 𝕜))).IsInvertible := by
    rw [hpart]
    exact hi
  have hbase : F ((0 : 𝕜 × 𝕜), (q, (0 : 𝕜))) = (0, 1) := by
    simp only [F, eigenBranchEquation, Prod.fst_zero, Prod.snd_zero, hq, hH,
      zero_pow (by decide : 2 ≠ 0), zero_smul, add_zero, sub_zero]
  refine ⟨hF.implicitFunction (by simp) hi',
    (hF.contDiffAt_implicitFunction (by simp) hi').analyticAt,
    hF.implicitFunction_apply_self (by simp) hi', ?_⟩
  simpa only [hbase] using hF.eventually_apply_implicitFunction (by simp) hi'

section
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-! Differentiating a normalized eigenpair along a line. -/
theorem eigenBranch_first_variation (A J C M : X →L[𝕜] X) {u : 𝕜 → X} {μ : 𝕜 → 𝕜}
    {q du : X} {dμ : 𝕜} (hu : HasDerivAt u du 0) (hμ : HasDerivAt μ dμ 0)
    (hu0 : u 0 = q) (hμ0 : μ 0 = 0)
    (he : ∀ᶠ t in 𝓝 (0 : 𝕜), A (u t) + t • J (u t) - t ^ 2 • C (u t) - μ t • M (u t) = 0) :
    A du + J q - dμ • M q = 0 := by
  have hA := A.hasFDerivAt.comp_hasDerivAt 0 hu
  have hJ := J.hasFDerivAt.comp_hasDerivAt 0 hu
  have hC := C.hasFDerivAt.comp_hasDerivAt 0 hu
  have hM := M.hasFDerivAt.comp_hasDerivAt 0 hu
  have hd := ((hA.add ((hasDerivAt_id (0 : 𝕜)).smul hJ)).sub
    (((hasDerivAt_id (0 : 𝕜)).pow 2).smul hC)).sub (hμ.smul hM)
  have he' : (fun t ↦ A (u t) + t • J (u t) - t ^ 2 • C (u t) - μ t • M (u t)) =ᶠ[𝓝 0]
      (fun _ ↦ (0 : X)) := he
  have hz : deriv (fun t ↦ A (u t) + t • J (u t) - t ^ 2 • C (u t) - μ t • M (u t)) 0 = 0 := by
    rw [he'.deriv_eq, deriv_const]
  have hh := hd.deriv.symm.trans hz
  simpa only [Function.comp_def, Pi.pow_apply, hu0, hμ0, id_eq, zero_smul, one_smul, add_zero, zero_add,
    zero_pow (by decide : 2 ≠ 0), Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, sub_zero] using hh
end

theorem eigenBranch_second_variation (A J C M : X →L[𝕜] X)
    {u : 𝕜 → X} {μ : 𝕜 → 𝕜} (hu : AnalyticAt 𝕜 u 0) (hμ : AnalyticAt 𝕜 μ 0)
    (hμ0 : μ 0 = 0)
    (he : ∀ᶠ t in 𝓝 (0 : 𝕜),
      A (u t) + t • J (u t) - t ^ 2 • C (u t) - μ t • M (u t) = 0) :
    A (deriv (deriv u) 0) + (2 : 𝕜) • J (deriv u 0) =
      (2 : 𝕜) • C (u 0) + (2 * deriv μ 0) • M (deriv u 0) +
        deriv (deriv μ) 0 • M (u 0) := by
  have hA : AnalyticAt 𝕜 (fun t ↦ A (u t)) 0 := (A.analyticAt _).comp hu
  have hJ : AnalyticAt 𝕜 (fun t ↦ J (u t)) 0 := (J.analyticAt _).comp hu
  have hC : AnalyticAt 𝕜 (fun t ↦ C (u t)) 0 := (C.analyticAt _).comp hu
  have hM : AnalyticAt 𝕜 (fun t ↦ M (u t)) 0 := (M.analyticAt _).comp hu
  have hid : AnalyticAt 𝕜 (fun t : 𝕜 ↦ t) 0 := by fun_prop
  have hpow : AnalyticAt 𝕜 (fun t : 𝕜 ↦ t ^ 2) 0 := by fun_prop
  have heq : (fun t ↦ A (u t) + t • J (u t)) =ᶠ[𝓝 0]
      fun t ↦ t ^ 2 • C (u t) + μ t • M (u t) := by
    filter_upwards [he] with t ht
    exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp ht)).trans (add_comm _ _)
  have hh := heq.deriv.deriv_eq
  rw [analytic_second_deriv_add (f := fun t ↦ A (u t)) (g := fun t ↦ t • J (u t)) hA (hid.smul hJ),
    analytic_second_deriv_clm hu A, analytic_second_deriv_smul hid hJ,
    analytic_second_deriv_add (f := fun t ↦ t ^ 2 • C (u t))
      (g := fun t ↦ μ t • M (u t)) (hpow.smul hC) (hμ.smul hM),
    analytic_second_deriv_sq_smul hC, analytic_second_deriv_smul hμ hM] at hh
  have hj : deriv (fun t ↦ J (u t)) 0 = J (deriv u 0) :=
    (J.hasFDerivAt.comp_hasDerivAt 0 hu.differentiableAt.hasDerivAt).deriv
  have hm : deriv (fun t ↦ M (u t)) 0 = M (deriv u 0) :=
    (M.hasFDerivAt.comp_hasDerivAt 0 hu.differentiableAt.hasDerivAt).deriv
  simpa only [deriv_id'', deriv_const, hμ0, zero_smul, zero_add, add_zero, mul_one,
    hj, hm, add_assoc] using hh
end SpiralWave
