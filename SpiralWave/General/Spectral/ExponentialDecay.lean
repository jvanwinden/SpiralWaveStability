/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Spectral.SpectralGap

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function Module NormedSpace Set
open scoped Topology

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]

private theorem exp_eigenvector {A : X →L[ℂ] X} {v : X} {z : ℂ}
    (hv : End.HasEigenvector A.toLinearMap z v) : exp A v = Complex.exp z • v := by
  let L := ContinuousLinearMap.apply ℂ X v
  rw [Complex.exp_eq_exp_ℂ]
  apply ((exp_series_hasSum_exp' (𝕂 := ℂ) A).map L L.continuous).unique
  convert! (exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v using 1
  funext n
  change L (_ • A ^ n) = _
  rw [map_smul, smul_assoc]
  congr 1
  change (A ^ n).toLinearMap v = _
  rw [ContinuousLinearMap.toLinearMap_pow, hv.pow_apply]

/-- Every eigenspace of the exponential is invariant under its generator,
so it contains a common eigenvector. -/
private theorem exp_spectrum_lt (A : X →L[ℂ] X) (hs : ∀ z ∈ spectrum ℂ A, z.re < 0)
    (μ : ℂ) (hμ : μ ∈ spectrum ℂ (exp A)) : ‖μ‖ < 1 := by
  let V := End.eigenspace (exp A).toLinearMap μ
  rw [ContinuousLinearMap.spectrum_eq, ← End.hasEigenvalue_iff_mem_spectrum] at hμ
  let : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hμ
  have hi (x : X) (hx : x ∈ V) : A.toLinearMap x ∈ V := by
    have he : exp A x = μ • x := End.mem_eigenspace_iff.mp hx
    apply End.mem_eigenspace_iff.mpr
    change exp A (A x) = μ • A x
    have hc : exp A (A x) = A (exp A x) :=
      DFunLike.congr_fun (Commute.refl A).exp_left.eq x
    rw [hc, he, map_smul]
  obtain ⟨z, hz⟩ := End.exists_eigenvalue (A.toLinearMap.restrict hi)
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hv' : End.HasEigenvector A.toLinearMap z (v : X) :=
    ⟨End.mem_eigenspace_iff.mpr (congrArg Subtype.val hv.apply_eq_smul),
      fun h ↦ hv.2 (Subtype.ext h)⟩
  have hm : exp A (v : X) = μ • (v : X) := End.mem_eigenspace_iff.mp v.property
  have he := smul_left_injective ℂ hv'.2 (hm.symm.trans (exp_eigenvector hv'))
  rw [he, Complex.norm_exp, Real.exp_lt_one_iff]
  apply hs
  rw [ContinuousLinearMap.spectrum_eq]
  exact (End.hasEigenvalue_of_hasEigenvector hv').mem_spectrum

theorem exists_exp_decay (A : X →L[ℂ] X) (hs : ∀ z ∈ spectrum ℂ A, z.re < 0) :
    ∃ a > 0, ∃ M > 0, ∀ t ≥ 0, ‖exp (t • A)‖ ≤ M * Real.exp (-a * t) := by
  let := NormedAlgebra.restrictScalars ℚ ℂ (X →L[ℂ] X)
  obtain ⟨C, hC, r, hr, hb⟩ :=
    exists_norm_pow_decay_of_spectrum_lt_one (exp A) (exp_spectrum_lt A hs)
  have hc : Continuous (fun t : ℝ ↦ exp (t • A)) :=
    exp_continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hl := Real.log_neg hr.1 hr.2
  refine ⟨-Real.log r, neg_pos.mpr hl, (|B| + 1) * C * Real.exp (-Real.log r),
    by positivity, fun t ht ↦ ?_⟩
  let n := ⌊t⌋₊
  have hn : (n : ℝ) ≤ t := Nat.floor_le ht
  have hn' : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have he : exp (t • A) = exp ((t - n) • A) * exp A ^ n := by
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← exp_add_of_commute
      (((Commute.refl A).smul_left _).smul_right _), ← add_smul, sub_add_cancel]
  rw [he, neg_neg, mul_assoc ((|B| + 1) * C), ← Real.exp_add, mul_assoc]
  refine (norm_mul_le _ _).trans (mul_le_mul
    ((hB (t - n) ⟨by linarith, by linarith⟩).trans (by linarith [le_abs_self B]))
    ((hb n).trans ?_) (norm_nonneg _) (by positivity))
  apply mul_le_mul_of_nonneg_left _ hC.le
  conv_lhs => rw [← Real.exp_log hr.1, ← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr (by nlinarith)
end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem exists_real_exp_decay (A : H →L[ℝ] H)
    (hs : ∀ z ∈ spectrum ℂ (complexify A), z.re < 0) :
    ∃ a > 0, ∃ M > 0, ∀ t ≥ 0, ‖exp (t • A)‖ ≤ M * Real.exp (-a * t) := by
  let L : (H →L[ℝ] H) →+* (ComplexState H →L[ℂ] ComplexState H) :=
    { complexify.toLinearMap.toAddMonoidHom with
      map_one' := complex_clm_ext fun _ ↦ rfl
      map_mul' := fun _ _ ↦ complex_clm_ext fun _ ↦ rfl }
  let := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)
  let := NormedAlgebra.restrictScalars ℚ ℂ (ComplexState H →L[ℂ] ComplexState H)
  obtain ⟨a, ha, M, hM, hb⟩ := exists_exp_decay _ hs
  refine ⟨a, ha, M, hM, fun t ht ↦ ?_⟩
  have he : complexify (exp (t • A)) = exp (t • complexify A) := by
    rw [← map_smul]
    exact map_exp L complexify.continuous _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hh := (complexify (exp (t • A))).le_opNorm (realToComplex x)
  rw [complexify_realToComplex, norm_realToComplex, norm_realToComplex, he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg _))

end SpiralWave
