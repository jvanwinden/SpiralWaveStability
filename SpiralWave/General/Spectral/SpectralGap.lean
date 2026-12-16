/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Foundations.Complexification

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function Set
open scoped Topology

section
open Polynomial

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-! Injectivity of operator polynomials from injectivity at their complex roots. -/
theorem injective_aeval_prod_linear (A : X →L[ℂ] X) (s : Multiset ℂ)
    (hi : ∀ z ∈ s, Injective (A - z • 1 : X →L[ℂ] X)) :
    Injective (aeval A ((s.map (fun z ↦ Polynomial.X - C z)).prod)) := by
  induction s using Multiset.induction_on with
  | empty => simpa using (Function.injective_id : Injective (id : X → X))
  | @cons z s ih =>
    have hz := hi z (Multiset.mem_cons_self z s)
    have hs := ih (fun w hw ↦ hi w (Multiset.mem_cons_of_mem hw))
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub,
      aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    intro x y he
    exact hs (hz he)

/-- Factor the scalar polynomial before evaluating it in the noncommutative
operator algebra. No finite-dimensionality of the underlying space is needed. -/
theorem injective_aeval_of_injective_roots (A : X →L[ℂ] X) (p : ℂ[X])
    (hp : p.Monic) (hi : ∀ z ∈ p.roots, Injective (A - z • 1 : X →L[ℂ] X)) :
    Injective (aeval A p) := by
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp]
  exact injective_aeval_prod_linear A p.roots hi

theorem injective_pow_sub_of_no_eigenvalue_on_circle (A : X →L[ℂ] X) {z : ℂ} {j : ℕ} (hj : 0 < j)
    (he : ∀ w : ℂ, ‖w‖ = ‖z‖ → ∀ u : X, A u = w • u → u = 0) :
    Injective (A ^ j - z ^ j • 1 : X →L[ℂ] X) := by
  have hm : (Polynomial.X ^ j - C (z ^ j)).Monic := monic_X_pow_sub_C _ (Nat.ne_of_gt hj)
  have hi := injective_aeval_of_injective_roots A _ hm (fun w hw ↦ ?_)
  · simpa only [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, _root_.smul_pow, one_pow] using hi
  have hwroot := (mem_roots hm.ne_zero).mp hw
  have hp : w ^ j = z ^ j := by simpa only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hwroot
  have hn : ‖w‖ ^ j = ‖z‖ ^ j := by simpa only [norm_pow] using congrArg norm hp
  have hwz : ‖w‖ = ‖z‖ := (pow_left_inj₀ (norm_nonneg w) (norm_nonneg z) (Nat.ne_of_gt hj)).mp hn
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  exact he w hwz u (sub_eq_zero.mp hu)
end

/-! A form of the compact Fredholm alternative suited to regularized differential equations. -/
theorem bijective_one_add_of_compact_injective {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (T : X →L[𝕜] X) (hT : IsCompactOperator T) (hi : Injective (1 + T : X →L[𝕜] X)) :
    Bijective (1 + T : X →L[𝕜] X) := by
  have hn : ¬ Module.End.HasEigenvalue T.toLinearMap (-1 : 𝕜) := by
    rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, neg_smul, one_smul,
      sub_neg_eq_add, add_comm, not_ne_iff]
    exact LinearMap.ker_eq_bot.mpr hi
  have hr := (hT.hasEigenvalue_or_mem_resolventSet (neg_ne_zero.mpr (one_ne_zero : (1 : 𝕜) ≠ 0))).resolve_left hn
  rw [spectrum.mem_resolventSet_iff] at hr
  have hu : IsUnit (-(1 + T : X →L[𝕜] X)) := by
    simpa only [Algebra.algebraMap_eq_smul_one, neg_smul, one_smul, neg_add,
      sub_eq_add_neg] using hr
  exact ContinuousLinearMap.isUnit_iff_bijective.mp ((IsUnit.neg_iff _).mp hu)

theorem isUnit_sub_of_compact_injective {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (B Q : X →L[𝕜] X) (hB : IsUnit B)
    (hQ : IsCompactOperator Q) (hi : Injective (B - Q : X →L[𝕜] X)) : IsUnit (B - Q) := by
  obtain ⟨b, rfl⟩ := hB
  let T : X →L[𝕜] X := -(↑b⁻¹ * Q)
  have hT : IsCompactOperator T := by
    change IsCompactOperator ((-(↑b⁻¹ : X →L[𝕜] X)) ∘ Q)
    exact hQ.clm_comp (-(↑b⁻¹ : X →L[𝕜] X))
  have hfactor : (b : X →L[𝕜] X) * (1 + T) = ↑b - Q := by
    dsimp only [T]
    rw [mul_add, mul_one, mul_neg, ← mul_assoc, Units.mul_inv, one_mul]
    exact (sub_eq_add_neg _ _).symm
  have hinj : Injective (1 + T : X →L[𝕜] X) := by
    intro x y he
    apply hi
    rw [← hfactor]
    exact congrArg (fun v : X ↦ (b : X →L[𝕜] X) v) he
  rw [← hfactor]
  exact b.isUnit.mul (ContinuousLinearMap.isUnit_iff_bijective.mpr
    (bijective_one_add_of_compact_injective T hT hinj))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-! A commuting neutral projection from a compact approximation of a power and no Jordan chains. -/
omit [CompleteSpace X] in
theorem exists_compact_projection_onto_finiteDimensional (S : Submodule ℂ X)
    [FiniteDimensional ℂ S] :
    ∃ R : X →L[ℂ] X, IsCompactOperator R ∧ (∀ x, R x ∈ S) ∧ (∀ x ∈ S, R x = x) := by
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  let R := S.subtypeL.comp p
  refine ⟨R, ?_, fun x ↦ (p x).property, fun x hx ↦ ?_⟩
  · have hc : IsCompactOperator p := isCompactOperator_of_locallyCompactSpace_dom p
    exact hc.clm_comp S.subtypeL
  · exact congrArg Subtype.val (hp ⟨x, hx⟩)

omit [CompleteSpace X] in
theorem exists_neutral_projection_of_isUnit (A R : X →L[ℂ] X)
    (hR : IsCompactOperator R) (hAR : ∀ x, A (R x) = R x)
    (hfix : ∀ x, A x = x → R x = x) (hB : IsUnit (1 - A + R)) :
    ∃ P : X →L[ℂ] X, IsCompactOperator P ∧ P * P = P ∧ A * P = P ∧ P * A = P ∧
      ∀ x, A x = x → P x = x := by
  let G : X →L[ℂ] X := ↑hB.unit⁻¹
  have hGB : G * (1 - A + R) = 1 := hB.unit.inv_mul
  have hAR' : A * R = R := ContinuousLinearMap.ext hAR
  have hRR : R * R = R := ContinuousLinearMap.ext fun x ↦ hfix _ (hAR x)
  have hBR : (1 - A + R) * R = R := by
    rw [add_mul, sub_mul, one_mul, hAR', sub_self, zero_add, hRR]
  -- The inverse preserves the fixed space, so the corrected projection does too.
  let P := R * G
  have hPB : P * (1 - A + R) = R := by rw [show P = R * G from rfl, mul_assoc, hGB, mul_one]
  have hPR : P * R = R := by
    calc
      _ = P * ((1 - A + R) * R) := by rw [hBR]
      _ = R := by rw [← mul_assoc, hPB, hRR]
  have hPA : P * A = P := by
    rw [mul_add, hPR, mul_sub, mul_one, add_eq_right, sub_eq_zero] at hPB
    exact hPB.symm
  have hAP : A * P = P := by unfold P; rw [← mul_assoc, hAR']
  refine ⟨P, hR.comp_clm G, ?_, hAP, hPA, fun x hx ↦ ?_⟩
  · exact (mul_assoc P R G).symm.trans (congrArg (· * G) hPR)
  · have he : P (R x) = R x := DFunLike.congr_fun hPR x
    rwa [hfix x hx] at he

theorem norm_lt_one_of_mem_spectrum_of_compact_power (A : X →L[ℂ] X)
    {j : ℕ} (hj : 0 < j) (Q : X →L[ℂ] X) (hQ : IsCompactOperator Q)
    (hsmall : ‖A ^ j - Q‖ < 1)
    (he : ∀ w : ℂ, 1 ≤ ‖w‖ → ∀ u : X, A u = w • u → u = 0)
    {z : ℂ} (hz : z ∈ spectrum ℂ A) : ‖z‖ < 1 := by
  by_contra! hzge
  have hn : ‖A ^ j - Q‖ < ‖z ^ j‖ := by
    rw [norm_pow]
    exact hsmall.trans_le (one_le_pow₀ hzge)
  have hunit : IsUnit (z ^ j • (1 : X →L[ℂ] X) - (A ^ j - Q)) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      spectrum.mem_resolventSet_iff.mp (mem_resolventSet_of_norm_lt hn)
  have hinj := injective_pow_sub_of_no_eigenvalue_on_circle A hj
    (fun w hw u hu ↦ he w (hw.symm ▸ hzge) u hu)
  have hi : Injective ((z ^ j • (1 : X →L[ℂ] X) - (A ^ j - Q)) - Q) := by
    have heq : z ^ j • (1 : X →L[ℂ] X) - (A ^ j - Q) - Q = -(A ^ j - z ^ j • 1) := by abel
    rw [heq]
    intro u v huv
    exact hinj (neg_injective huv)
  have hu := isUnit_sub_of_compact_injective _ Q hunit hQ hi
  have heq : z ^ j • (1 : X →L[ℂ] X) - (A ^ j - Q) - Q = z ^ j • 1 - A ^ j := by abel
  rw [heq] at hu
  have hres : z ^ j ∈ resolventSet ℂ (A ^ j) := by
    simpa only [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] using hu
  exact spectrum.pow_mem_pow A j hz hres

theorem exists_norm_pow_decay_of_spectrum_lt_one (A : X →L[ℂ] X)
    (hs : ∀ z ∈ spectrum ℂ A, ‖z‖ < 1) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ j : ℕ, ‖A ^ j‖ ≤ C * r ^ j := by
  have hsr : spectralRadius ℂ A < 1 := by
    apply spectralRadius_lt_of_forall_lt
    intro z hz
    rcases mem_quasispectrum_iff.mp hz with rfl | hz
    · simp
    · simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (hs z hz)
  have hg : gelfandRadius A < 1 := by
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hsr
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (by simpa using hsr)
  obtain ⟨r, hr, hr1⟩ := exists_between (max_lt (gelfandRadius_nonneg A |>.trans_lt hg) hg)
  have hr0 : 0 < r := (le_max_left _ _).trans_lt hr
  have hgr : gelfandRadius A < r := (le_max_right _ _).trans_lt hr
  obtain ⟨C, hC, hb⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hgr
  exact ⟨C, hC, r, ⟨hr0, hr1⟩, hb⟩

theorem exists_neutral_projection_and_power_decay (A : X →L[ℂ] X)
    [FiniteDimensional ℂ (LinearMap.ker (A - 1).toLinearMap)]
    {j : ℕ} (hj : 0 < j) (Q : X →L[ℂ] X) (hQ : IsCompactOperator Q)
    (hsmall : ‖A ^ j - Q‖ < 1)
    (he : ∀ w : ℂ, 1 ≤ ‖w‖ → ∀ u : X, A u = w • u → u ≠ 0 → w = 1)
    (hJordan : ∀ u v : X, A u = u → A v = v + u → u = 0) :
    ∃ P : X →L[ℂ] X, IsCompactOperator P ∧ P * P = P ∧ A * P = P ∧ P * A = P ∧
      (∀ x, A x = x → P x = x) ∧
      ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖A ^ k * (1 - P)‖ ≤ C * r ^ k := by
  obtain ⟨R, hR, hRmem, hfix⟩ :=
    exists_compact_projection_onto_finiteDimensional (LinearMap.ker (A - 1).toLinearMap)
  have hAR (x : X) : A (R x) = R x := sub_eq_zero.mp (hRmem x)
  have hRfix (x : X) (hx : A x = x) : R x = x :=
    hfix x (by change A x - x = 0; exact sub_eq_zero.mpr hx)
  -- Subtract any projection onto the fixed space. Applying A - 1 to an
  -- eigenvector removes this correction, leaving only a possible Jordan chain.
  let B := A - R
  have heB (w : ℂ) (hw : 1 ≤ ‖w‖) (u : X) (hu : B u = w • u) : u = 0 := by
    change A u - R u = w • u at hu
    have hv : A (A u - u) = w • (A u - u) := by
      rw [smul_sub, ← hu, ← map_smul A, ← hu, map_sub A, map_sub A, hAR]
      abel
    have hAu : A u = u := by
      by_contra hn
      rw [he w hw _ hv (sub_ne_zero.mpr hn), one_smul] at hv
      exact hn (sub_eq_zero.mp (hJordan _ u hv (by abel)))
    rw [hRfix _ hAu, hAu, sub_self] at hu
    exact (smul_eq_zero.mp hu.symm).resolve_left (by rintro rfl; norm_num at hw)
  have hc (k : ℕ) : IsCompactOperator (A ^ k - B ^ k) := by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, sub_self]
      exact isCompactOperator_zero
    | succ k ih =>
      rw [pow_succ, pow_succ B, show A ^ k * A - B ^ k * B =
        (A ^ k - B ^ k) * A + B ^ k * R by unfold B; rw [sub_mul, mul_sub]; abel]
      exact (ih.comp_clm A).add (hR.clm_comp _)
  have hs : ∀ z ∈ spectrum ℂ B, ‖z‖ < 1 :=
    fun _ hz ↦ norm_lt_one_of_mem_spectrum_of_compact_power B hj
      (Q - (A ^ j - B ^ j)) (hQ.sub (hc j)) (by
        rwa [show B ^ j - (Q - (A ^ j - B ^ j)) = A ^ j - Q by abel]) heB hz
  have hi : IsUnit (1 - A + R) := by
    rw [show 1 - A + R = algebraMap ℂ (X →L[ℂ] X) 1 - B by rw [map_one]; unfold B; abel]
    apply spectrum.mem_resolventSet_iff.mp
    by_contra hn
    exact (hs 1 hn).ne norm_one
  obtain ⟨P, hP, hPP, hAP, hPA, hfix⟩ := exists_neutral_projection_of_isUnit A R hR hAR hRfix hi
  have hPR : P * R = R := ContinuousLinearMap.ext fun x ↦ hfix _ (hAR x)
  have hAB : A * (1 - P) = (1 - P) * B := by
    unfold B
    rw [mul_sub, sub_mul, mul_one, one_mul, mul_sub, hAP, hPA, hPR]
    abel
  obtain ⟨C, hC, r, hr, hb⟩ := exists_norm_pow_decay_of_spectrum_lt_one B hs
  refine ⟨P, hP, hPP, hAP, hPA, hfix, (1 + ‖1 - P‖) * C, by positivity, r, hr, fun k ↦ ?_⟩
  have hk : A ^ k * (1 - P) = (1 - P) * B ^ k :=
    ((show SemiconjBy (1 - P) B A from hAB.symm).pow_right k).symm
  rw [hk, mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (hb k) (norm_nonneg _) (by positivity))

/-! Pull back a neutral projection and its decay estimate along an intertwining embedding. -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
variable [NormedSpace ℂ F]
variable (i : E →L[ℂ] F) (A : E →L[ℂ] E) (B : F →L[ℂ] F)

theorem exists_embedded_neutral_projection
    [FiniteDimensional ℂ (LinearMap.ker (B - 1).toLinearMap)]
    (hi : Function.Injective i) (hAB : ∀ x, B (i x) = i (A x))
    (hrange : ∀ y, B y = y → ∃ x, i x = y)
    (Q : F →L[ℂ] F) (hBQ : B * Q = Q) (hQB : Q * B = Q)
    (hfix : ∀ y, B y = y → Q y = y) :
    ∃ P : E →L[ℂ] E, A * P = P ∧ P * A = P ∧
      (∀ x, A x = x → P x = x) ∧ (∀ x, i (P x) = Q (i x)) ∧
      ∃ M ≥ (0 : ℝ), ∀ x, ‖P x‖ ≤ M * ‖i x‖ := by
  let S := LinearMap.ker (B - 1).toLinearMap
  obtain ⟨L, hL⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let R : S →L[ℂ] E := LinearMap.toContinuousLinearMap (L.comp S.subtype)
  have hR (y : S) : i (R y) = y.val := by
    obtain ⟨x, hx⟩ := hrange y.val (sub_eq_zero.mp y.property)
    change i (L y.val) = y.val
    rw [← hx]
    exact congrArg i (LinearMap.congr_fun hL x)
  let Q' := Q.codRestrict S fun y ↦ sub_eq_zero.mpr (DFunLike.congr_fun hBQ y)
  let P := R.comp (Q'.comp i)
  have he (x : E) : i (P x) = Q (i x) := hR (Q' (i x))
  refine ⟨P, ContinuousLinearMap.ext fun x ↦ hi ?_, ContinuousLinearMap.ext fun x ↦ hi ?_,
    fun x hx ↦ hi ?_, he, ‖R‖ * ‖Q'‖, by positivity, fun x ↦ ?_⟩
  · change i (A (P x)) = i (P x)
    rw [← hAB, he]
    exact DFunLike.congr_fun hBQ (i x)
  · change i (P (A x)) = i (P x)
    rw [he, he, ← hAB]
    exact DFunLike.congr_fun hQB (i x)
  · rw [he, hfix _ ((hAB x).trans (congrArg i hx))]
  · rw [mul_assoc]
    exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Q'.le_opNorm _) (norm_nonneg R))

theorem norm_embedded_complement_pow_le (hAB : ∀ x, B (i x) = i (A x))
    (P : E →L[ℂ] E) (Q : F →L[ℂ] F) (he : ∀ x, i (P x) = Q (i x)) (j : ℕ) (x : E) :
    ‖i ((A ^ j * (1 - P)) x)‖ ≤ ‖B ^ j * (1 - Q)‖ * ‖i x‖ := by
  have hpow (k : ℕ) (y : E) : i ((A ^ k) y) = (B ^ k) (i y) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ' B, mul_apply_eq_comp, mul_apply_eq_comp, ← hAB, ih]
  apply le_trans _ ((B ^ j * (1 - Q)).le_opNorm (i x))
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hpow]
  change ‖(B ^ j) (i (x - P x))‖ ≤ ‖(B ^ j) (i x - Q (i x))‖
  rw [map_sub, he]
end SpiralWave
