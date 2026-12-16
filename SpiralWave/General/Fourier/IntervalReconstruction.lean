/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Foundations.Complexification

@[expose] public noncomputable section

namespace SpiralWave
open Complex Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform Topology

/-! Frequencies of a positive period and their complex exponential identities. -/
def periodFrequency (T : ℝ) (j : ℤ) : ℝ := 2 * Real.pi * j / T

/-- A nonzero frequency shift by an integer multiple of `K` leaves the open central band. -/
theorem half_le_abs_add_int_mul {K ξ : ℝ} (hξ : |ξ| ≤ |K| / 2) {n : ℤ} (hn : n ≠ 0) :
    |K| / 2 ≤ |ξ + n * K| := by
  have hn' : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have h : |K| ≤ |ξ + n * K| + |ξ| := by
    calc
      |K| ≤ |(n : ℝ) * K| := by rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) hn'
      _ = |(ξ + n * K) - ξ| := by rw [add_sub_cancel_left]
      _ ≤ _ := abs_sub _ _
  linarith

theorem exp_periodFrequency {T : ℝ} (hT : 0 < T) (j : ℤ) :
    Complex.exp (Complex.I * (periodFrequency T j : ℂ) * (T : ℂ)) = 1 := by
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have he : Complex.I * (periodFrequency T j : ℂ) * (T : ℂ) = (j : ℂ) * (2 * Real.pi * Complex.I) := by
    unfold periodFrequency
    push_cast
    field_simp
  rw [he]
  exact Complex.exp_int_mul_two_pi_mul_I j

theorem exp_add_periodFrequency {T : ℝ} (hT : 0 < T) (μ : ℂ) (j : ℤ) :
    Complex.exp ((μ + Complex.I * (periodFrequency T j : ℂ)) * (T : ℂ)) =
      Complex.exp (μ * (T : ℂ)) := by
  rw [add_mul, Complex.exp_add, exp_periodFrequency hT j, mul_one]

theorem fourier_neg_eq_exp_periodFrequency (T t : ℝ) (j : ℤ) :
    AddCircle.fourier (-j) (t : AddCircle T) =
      Complex.exp (-Complex.I * (periodFrequency T j : ℂ) * (t : ℂ)) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  unfold periodFrequency
  push_cast
  ring

theorem exists_nonnegative_floquetExponent {T : ℝ} (hT : 0 < T) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ∃ μ : ℂ, 0 ≤ μ.re ∧ Complex.exp (μ * (T : ℂ)) = z := by
  have hz0 : z ≠ 0 := by intro he; norm_num [he] at hz
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  refine ⟨Complex.log z / (T : ℂ), ?_, ?_⟩
  · simpa only [Complex.div_ofReal_re, Complex.log_re] using
      div_nonneg (Real.log_nonneg hz) hT.le
  · rw [div_mul_cancel₀ _ hTc, Complex.exp_log hz0]

/-! Uniqueness from Fourier coefficients on a compact real interval. -/
theorem integral_norm_sq_pos {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Ioc a b) (hne : f t ≠ 0) :
    0 < ∫ s in a..b, ‖f s‖ ^ 2 :=
  intervalIntegral.integral_pos hab (hf.norm.pow 2) (fun _ _ ↦ sq_nonneg _)
    ⟨t, Ioc_subset_Icc_self ht, sq_pos_of_pos (norm_pos_iff.mpr hne)⟩

theorem eq_zero_on_Ioc_of_fourierCoeffOn_eq_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (hz : ∀ j : ℤ, AddCircle.fourierCoeffOn hab f j = 0) :
    ∀ t ∈ Ioc a b, f t = 0 := by
  have hL2 : MemLp f 2 (volume.restrict (Ioc a b)) :=
    (memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self)).mpr
      (((hf.norm.pow 2).intervalIntegrable_of_Icc hab.le).1)
  have hparseval := AddCircle.tsum_sq_fourierCoeffOn hab hL2
  simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), tsum_zero, smul_eq_mul] at hparseval
  have hint : ∫ t in a..b, ‖f t‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hparseval.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hab.ne'))
  exact fun _ ht ↦ by_contra fun hne ↦ (integral_norm_sq_pos hab hf ht hne).ne' hint

theorem fourierCoeffOn_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    {a b : ℝ} (hab : a < b) (L : E →L[ℂ] F) {f : ℝ → E} (hf : ContinuousOn f (Icc a b))
    (j : ℤ) : AddCircle.fourierCoeffOn hab (fun t ↦ L (f t)) j =
      L (AddCircle.fourierCoeffOn hab f j) := by
  have hw : Continuous (fun t : ℝ ↦ AddCircle.fourier (-j) (t : AddCircle (b - a))) :=
    (AddCircle.fourier (-j)).continuous.comp continuous_quot_mk
  have hi := (hw.continuousOn.smul hf).intervalIntegrable_of_Icc (μ := volume) hab.le
  change IntervalIntegrable (fun t ↦ AddCircle.fourier (-j) (t : AddCircle (b - a)) • f t)
    volume a b at hi
  simp only [AddCircle.fourierCoeffOn_eq_integral]
  simp only [← Complex.coe_smul, map_smul]
  congr 1
  have he := L.intervalIntegral_comp_comm hi
  simpa only [map_smul] using he

theorem vector_eq_zero_on_Ioc_of_fourierCoeffOn_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b))
    (hz : ∀ j : ℤ, AddCircle.fourierCoeffOn hab f j = 0) : ∀ t ∈ Ioc a b, f t = 0 := by
  intro t ht
  by_contra h
  obtain ⟨L, hL⟩ := SeparatingDual.exists_eq_one (R := ℂ) h
  have hz' (j : ℤ) : AddCircle.fourierCoeffOn hab (fun t ↦ L (f t)) j = 0 := by
    rw [fourierCoeffOn_clm hab L hf, hz j, map_zero]
  exact one_ne_zero (hL.symm.trans (eq_zero_on_Ioc_of_fourierCoeffOn_eq_zero hab
    (L.continuous.comp_continuousOn hf) hz' t ht))

/-- Test the Fourier coefficients on any finite set of spatial points.
Uniqueness in the quotient by the sampled subspace gives an exact fit
there. The full subspace is closed for pointwise convergence. -/
theorem mem_of_fourierCoeffOn_mem {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (S : Submodule ℂ (X → E)) [FiniteDimensional ℂ S]
    {a b : ℝ} (hab : a < b) {u : ℝ → X → E}
    (hu : ∀ x, ContinuousOn (fun t ↦ u t x) (Icc a b))
    (hc : ∀ j, (fun x ↦ AddCircle.fourierCoeffOn hab (fun t ↦ u t x) j) ∈ S)
    {t : ℝ} (ht : t ∈ Ioc a b) : u t ∈ S := by
  classical
  have fit (s : Finset X) : ∃ v ∈ S, ∀ x ∈ s, v x = u t x := by
    let R : (X → E) →ₗ[ℂ] (s → E) := LinearMap.pi fun x ↦ LinearMap.proj x.val
    have : IsClosed (S.map R : Set (s → E)) := (S.map R).isClosed_of_finiteDimensional
    let Q := (S.map R).mkQ.toContinuousLinearMap
    have hr : ContinuousOn (fun t ↦ R (u t)) (Icc a b) := continuousOn_pi.mpr fun x ↦ hu x.val
    have hz (j : ℤ) : AddCircle.fourierCoeffOn hab (fun t ↦ Q (R (u t))) j = 0 := by
      rw [fourierCoeffOn_clm hab Q hr]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨_, hc j, ?_⟩
      funext x
      exact fourierCoeffOn_clm hab (ContinuousLinearMap.proj x) hr j
    have hh := vector_eq_zero_on_Ioc_of_fourierCoeffOn_eq_zero hab
      (Q.continuous.comp_continuousOn hr) hz t ht
    obtain ⟨v, hv, he⟩ := (Submodule.Quotient.mk_eq_zero (S.map R)).mp hh
    exact ⟨v, hv, fun x hx ↦ congrFun he ⟨x, hx⟩⟩
  choose v hv he using fit
  refine S.isClosed_of_finiteDimensional.mem_of_tendsto (f := v) (b := atTop) ?_ (Eventually.of_forall hv)
  apply tendsto_pi_nhds.mpr
  intro x
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop {x}).mono
    fun s hs ↦ (he s x (hs (Finset.mem_singleton_self x))).symm)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Average against a Floquet exponential over the unit time interval. -/
def modeAverage (f : ℝ → X) (μ : ℂ) : X :=
  ∫ t : ℝ in 0..1, exp (-μ * t) • f t

theorem modeAverage_map {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (L : X →L[ℂ] Y) {f : ℝ → X} (hf : Continuous f) (μ : ℂ) :
    L (modeAverage f μ) = modeAverage (fun t ↦ L (f t)) μ := by
  have hc : Continuous (fun t : ℝ ↦ exp (-μ * t) • f t) := by fun_prop
  unfold modeAverage
  rw [← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  simp only [map_smul]

omit [CompleteSpace X] in
theorem modeAverage_smul (c μ : ℂ) (f : ℝ → X) :
    modeAverage (fun t ↦ c • f t) μ = c • modeAverage f μ := by
  unfold modeAverage
  rw [← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun t _ ↦ smul_comm _ _ _

theorem exists_modeAverage_ne_zero {f : ℝ → X} (hf : Continuous f) (hne : f 1 ≠ 0)
    (μ : ℂ) : ∃ ν : ℂ, exp ν = exp μ ∧ ν.re = μ.re ∧ modeAverage f ν ≠ 0 := by
  let g (t : ℝ) := exp (-μ * t) • f t
  have hg : Continuous g := by unfold g; fun_prop
  by_contra! h
  have hz (j : ℤ) : AddCircle.fourierCoeffOn zero_lt_one g j = 0 := by
    let ν := μ + I * (periodFrequency 1 j : ℂ)
    have hν : exp ν = exp μ := by
      simpa only [ofReal_one, mul_one] using exp_add_periodFrequency zero_lt_one μ j
    have hm := h ν hν (by simp [ν])
    rw [AddCircle.fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul]
    refine Eq.trans ?_ hm
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [fourier_neg_eq_exp_periodFrequency]
    unfold g
    rw [smul_smul, ← exp_add]
    congr 2
    unfold ν
    ring_nf
  have h1 := vector_eq_zero_on_Ioc_of_fourierCoeffOn_eq_zero zero_lt_one hg.continuousOn hz 1
    (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩)
  exact hne ((smul_eq_zero.mp h1).resolve_left (exp_ne_zero _))

/-- The integral of an orbit with constant increment over one time unit. -/
theorem integral_orbit_shift {f : ℝ → X} (hf : Continuous f) {b : X}
    (h : ∀ t, 0 ≤ t → f (t + 1) = f t + b) {s : ℝ} (hs : 0 ≤ s) :
    (∫ t in (0 : ℝ)..1, f (s + t)) = (∫ t in (0 : ℝ)..1, f t) + s • b := by
  have hi := hf.intervalIntegrable (μ := volume)
  have hb : (∫ t in (1 : ℝ)..s + 1, f t) = (∫ t in (0 : ℝ)..s, f t) + s • b := by
    conv_lhs => arg 2; rw [← zero_add (1 : ℝ)]
    rw [← intervalIntegral.integral_comp_add_right]
    rw [intervalIntegral.integral_congr (g := fun t ↦ f t + b)
      (fun t ht ↦ h t (by rw [uIcc_of_le hs] at ht; exact ht.1)),
      intervalIntegral.integral_add (hi _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero]
  rw [intervalIntegral.integral_comp_add_left, add_zero]
  apply add_left_cancel (a := ∫ t in (0 : ℝ)..s, f t)
  rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi _ _), hb, add_left_comm]

theorem modeAverage_orbit {P : ℝ → X →L[ℂ] X} {u : X}
    (hc : Continuous (fun t ↦ P t u))
    (hP : ∀ s t, 0 ≤ s → 0 ≤ t → P s (P t u) = P (s + t) u)
    {μ : ℂ} (hu : P 1 u = exp μ • u) {s : ℝ} (hs : 0 ≤ s) :
    P s (modeAverage (fun t ↦ P t u) μ) =
      exp (μ * s) • modeAverage (fun t ↦ P t u) μ := by
  let f (t : ℝ) := exp (-μ * t) • P t u
  have hf : Continuous f := by unfold f; fun_prop
  have h (t : ℝ) (ht : 0 ≤ t) : f (t + 1) = f t + 0 := by
    unfold f
    rw [add_zero, ← hP _ _ ht zero_le_one, hu, map_smul, smul_smul, ← exp_add]
    push_cast
    ring_nf
  have he := integral_orbit_shift hf h hs
  rw [smul_zero, add_zero] at he
  rw [modeAverage_map _ hc]
  change _ = _ • ∫ t : ℝ in 0..1, f t
  rw [← he, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  unfold f
  dsimp only
  rw [hP _ _ hs ht.1, smul_smul, ← exp_add, ofReal_add]
  congr 2
  ring
end SpiralWave
