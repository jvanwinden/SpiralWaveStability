/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Fourier.PeriodicSynthesis

@[expose] public noncomputable section

namespace SpiralWave
open BUC Complex Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform Topology

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F]

/-- It suffices to check a complex Taylor expansion on lines before
restricting the symbol to real frequencies. -/
theorem vanishesTo_three_of_lines {f : E → F} (hf : AnalyticAt ℂ f 0)
    (h0 : f 0 = 0) (h1 : ∀ v, deriv (fun t : ℂ ↦ f (t • v)) 0 = 0)
    (h2 : ∀ v, deriv (deriv (fun t : ℂ ↦ f (t • v))) 0 = 0)
    (L : ℝ^2 →L[ℝ] E) {u : ℝ^2 → F} (he : u =ᶠ[𝓝 0] f ∘ L) : VanishesTo 3 u := by
  have ha : AnalyticAt ℝ (f ∘ L) 0 := by
    apply AnalyticAt.comp _ (L.analyticAt 0)
    rw [map_zero]
    exact hf.restrictScalars
  have hd : fderiv ℝ (f ∘ L) 0 = 0 := by
    have hh : fderiv ℂ f 0 = 0 := by
      exact ContinuousLinearMap.ext fun v ↦ (analytic_hasDerivAt_line hf v).deriv.symm.trans (h1 v)
    have h := hf.differentiableAt.hasFDerivAt.restrictScalars ℝ
    rw [hh, ← map_zero L] at h
    exact (h.comp 0 L.hasFDerivAt).fderiv
  let D := fderiv ℝ (fderiv ℝ (f ∘ L)) 0
  have diag (x : ℝ^2) : D x x = 0 := by
    unfold D
    rw [← analytic_second_deriv_line ha x]
    simpa only [Function.comp_def, map_smul, Complex.coe_smul] using
      (second_real_line (analytic_complex_line hf (L x))).trans (h2 _)
  have hs : IsSymmSndFDerivAt ℝ (f ∘ L) 0 :=
    (ha.contDiffAt (n := (2 : ℕ∞ω))).isSymmSndFDerivAt (by simp)
  have hD : D = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    have hh := diag (x + y)
    have hy : D y x = D x y := hs y x
    simp only [map_add, _root_.add_apply, diag, hy, zero_add, add_zero, ← two_smul ℝ] at hh
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  refine VanishesTo.succ.mpr ⟨he.self_of_nhds.trans (by simp [h0]), VanishesTo.succ.mpr
    ⟨he.fderiv_eq.trans hd, VanishesTo.succ.mpr ⟨?_, VanishesTo.zero _⟩⟩⟩
  exact he.fderiv.fderiv_eq.trans hD
end

abbrev Window (R : ℝ) := ↥(Metric.closedBall (0 : ℝ^2) R)

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : ℝ}

def windowProduct (R : ℝ) : C(Window R, ℂ) →L[ℂ] E →L[ℂ] C(Window R, E) :=
  LinearMap.mkContinuous₂
    { toFun := fun g ↦
        { toFun := fun u ↦ ⟨fun x ↦ g x • u, g.continuous.smul continuous_const⟩
          map_add' := fun u v ↦ ContinuousMap.ext fun x ↦ smul_add (g x) u v
          map_smul' := fun c u ↦ ContinuousMap.ext fun x ↦ smul_comm (g x) c u }
      map_add' := fun g h ↦ LinearMap.ext fun u ↦ ContinuousMap.ext fun x ↦ add_smul (g x) (h x) u
      map_smul' := fun c g ↦ LinearMap.ext fun u ↦ ContinuousMap.ext fun x ↦ mul_smul c (g x) u }
    1 fun g u ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ by
      change ‖g x • u‖ ≤ _
      rw [one_mul, norm_smul]
      exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg _)

def windowFrequency (R : ℝ) : (ℂ × ℂ) →L[ℂ] C(Window R, ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z ↦ ⟨fun x ↦ I * (z.1 * (x.val 0) + z.2 * (x.val 1)), by fun_prop⟩
    map_add' := fun z w ↦ ContinuousMap.ext fun x ↦ by simp; ring
    map_smul' := fun c z ↦ ContinuousMap.ext fun x ↦ by simp; ring }

def windowWave (R : ℝ) (z : ℂ × ℂ) : E →L[ℂ] C(Window R, E) :=
  windowProduct R (NormedSpace.exp (windowFrequency R z))

theorem windowWave_apply (z : ℂ × ℂ) (v : E) (x : Window R) :
    windowWave R z v x = exp (I * (z.1 * x.val 0 + z.2 * x.val 1)) • v := by
  change NormedSpace.exp (windowFrequency R z) x • v = _
  rw [Complex.exp_eq_exp_ℂ]
  exact congrArg (· • v) (NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
    (ContinuousMap.evalCLM ℂ (M := ℂ) x).continuous (windowFrequency R z))

theorem windowWave_frequency (z : ℝ^2) (v : E) (x : Window R) :
    windowWave R (frequency z) v x = carrier (radians z) x • v := by
  rw [windowWave_apply, frequency_apply, carrier_apply]
  push_cast
  rfl

theorem analytic_windowWave (R : ℝ) (z : ℂ × ℂ) :
    AnalyticAt ℂ (windowWave (E := E) R) z := by
  have he : AnalyticAt ℂ (fun w ↦ NormedSpace.exp (windowFrequency R w)) z :=
    (NormedSpace.exp_analytic _).comp ((windowFrequency R).analyticAt z)
  have hc : AnalyticAt ℂ (windowProduct (E := E) R) (NormedSpace.exp (windowFrequency R z)) := by
    exact ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := C(Window R, ℂ))
      (F := E →L[ℂ] C(Window R, E)) (windowProduct (E := E) R) _
  exact hc.comp (f := fun w ↦ NormedSpace.exp (windowFrequency R w)) (x := z) he

variable {φ : ℝ^2 → ℂ} {B : ℝ^2 → E} {d : ℝ} {k : ℕ}

def windowAmplitude (R : ℝ) (B : ℝ^2 → E) (z : ℝ^2) := windowWave R (frequency z) (B z)

theorem DiffusiveSymbol.window [CompleteSpace E] (h : DiffusiveSymbol φ B d 0) (R : ℝ) :
    DiffusiveSymbol φ (windowAmplitude R B) d 0 := by
  have hs : tsupport (windowAmplitude R B) ⊆ tsupport B :=
    closure_mono fun z hz hh ↦ hz (by simp [windowAmplitude, hh])
  refine ⟨h.positive, h.smooth, h.stationary, ?_, h.compact.of_isClosed_subset
    (isClosed_tsupport _) hs, fun z hz ↦ h.decay _ (hs hz), VanishesTo.zero _⟩
  have hc : ContDiff ℝ ∞ (fun z ↦ windowWave (E := E) R (frequency z)) :=
    contDiff_iff_contDiffAt.mpr fun z ↦
      ((analytic_windowWave R (frequency z)).contDiffAt.restrict_scalars ℝ).comp
        z frequency.contDiff.contDiffAt
  exact ((ContinuousLinearMap.restrictScalarsL ℂ E C(Window R, E) ℝ ℝ).contDiff.comp hc).clm_apply
    h.regular

variable [CompleteSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def phaseConvolution (φ : ℝ^2 → ℂ) (B : ℝ^2 → E) (b : ℝ^2) (t : ℝ)
    (u : BUC (ℝ^2) ℂ) (x : ℝ^2) :=
  ∫ y, u (x - y) • 𝓕⁻ (transported φ B b t) y

namespace DiffusiveSymbol
variable (h : DiffusiveSymbol φ B d k) (b : ℝ^2)
include h

omit [CompleteSpace E] in
theorem convolution_bound (m : ℕ) :
    ∃ C > 0, ∀ t ≥ 0, ∀ δ ∈ Icc 0 (diffusionScale t)⁻¹, ∀ u : BUC (ℝ^2) ℂ, ∀ x r, 0 ≤ r →
      (∀ y, ‖u y‖ ≤ r * (1 + δ * dist y (x - t • b)) ^ m) →
      ‖phaseConvolution φ B b t u x‖ ≤ C / diffusionScale t ^ k * r := by
  obtain ⟨C, hC, hc⟩ := h.transported_bound b m
  refine ⟨C, hC, fun t ht δ hδ u x r hr hu ↦ ?_⟩
  obtain ⟨hi, hh⟩ := hc t ht δ hδ
  apply le_trans _ (mul_le_mul_of_nonneg_right hh hr)
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const _)
  filter_upwards with y
  rw [norm_smul, mul_right_comm _ _ r]
  have he := hu (x - y)
  rw [dist_sub_left, dist_eq_norm, mul_comm r] at he
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

theorem convolution_map (L : E →L[ℂ] F) {A : ℝ^2 → F} (v : ℝ^2)
    (he : ∀ z, L (B z) = carrier (radians z) v • A z)
    {t : ℝ} (ht : 0 ≤ t) (u : BUC (ℝ^2) ℂ) (x) :
    L (phaseConvolution φ B b t u x) = phaseConvolution φ A b t u (x + v) := by
  let H := 𝓕⁻ (transported φ B b t)
  have hc : Continuous H := continuous_inverseFourier (h.integrable_transported b t)
  have hi : Integrable (fun y ↦ u (x - y) • H y) := by
    refine ((h.integrable_inverse b ht).norm.mul_const ‖u‖).mono'
      ((u.continuous.comp (continuous_const.sub continuous_id)).smul hc).aestronglyMeasurable ?_
    filter_upwards with y
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (u.norm_apply_le _) (norm_nonneg _)
  unfold phaseConvolution
  rw [← L.integral_comp_comm hi]
  conv_rhs => rw [← integral_add_right_eq_self _ v]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_smul, add_sub_add_right_eq_sub]
  congr 1
  have hi' : Integrable (fun z ↦ carrier (radians z) y • transported φ B b t z) := by
    have hc' : Continuous (fun z ↦ carrier (radians z) y) := by unfold carrier radians; fun_prop
    apply (h.integrable_transported b t).norm.mono'
      (hc'.smul (h.continuous_transported b t)).aestronglyMeasurable
    filter_upwards with z
    change ‖carrier (radians z) y • transported φ B b t z‖ ≤ _
    rw [norm_smul, norm_carrier, one_mul]
  unfold H
  rw [inverseFourier_formula, ← L.integral_comp_comm hi', inverseFourier_formula]
  apply integral_congr_ae
  filter_upwards with z
  simp only [map_smul, transported, damped, he, carrier_add, smul_smul]
  congr 1
  ring
end DiffusiveSymbol

def VanishesModulo (S : Submodule ℂ E) (k : ℕ) (B : ℝ^2 → E) : Prop :=
  ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F), (∀ v ∈ S, T v = 0) → VanishesTo k (T ∘ B)

theorem DiffusiveSymbol.approximate (h : DiffusiveSymbol φ B d 0) (b : ℝ^2)
    (S : Submodule ℂ E) (hs₀ : IsClosed (S : Set E)) (hj : VanishesModulo S k B)
    (m : ℕ) : ∃ C > 0, ∀ t ≥ 0, ∀ δ ∈ Icc 0 (diffusionScale t)⁻¹,
      ∀ u : BUC (ℝ^2) ℂ, ∀ x r, 0 ≤ r → (∀ y, ‖u y‖ ≤ r * (1 + δ * dist y (x - t • b)) ^ m) →
      ∃ v ∈ S, ‖phaseConvolution φ B b t u x - v‖ ≤ C / diffusionScale t ^ k * r := by
  have hs : tsupport (S.mkQL ∘ B) ⊆ tsupport B :=
    closure_mono fun z hz hh ↦ hz (by simp [hh])
  have hq : DiffusiveSymbol φ (S.mkQL ∘ B) d k :=
    ⟨h.positive, h.smooth, h.stationary, (S.mkQL.restrictScalars ℝ).contDiff.comp h.regular,
      h.compact.of_isClosed_subset (isClosed_tsupport _) hs, fun z hz ↦ h.decay _ (hs hz),
      hj _ S.mkQL (fun _ hv ↦ (Submodule.Quotient.mk_eq_zero S).mpr hv)⟩
  obtain ⟨C, hC, hc⟩ := hq.convolution_bound b m
  refine ⟨2 * C, by positivity, fun t ht δ hδ u x r hr hu ↦ ?_⟩
  rcases hr.eq_or_lt with rfl | hr
  · have hz : u = 0 := BUC.ext fun y ↦ by simpa using hu y
    exact ⟨0, S.zero_mem, by simp [hz, phaseConvolution]⟩
  let v := phaseConvolution φ B b t u x
  have he : S.mkQL v = phaseConvolution φ (S.mkQL ∘ B) b t u x := by
    simpa only [add_zero] using h.convolution_map b S.mkQL (A := S.mkQL ∘ B) 0
      (fun z ↦ by simp [carrier]) ht u x
  have hv : ‖S.mkQL v‖ ≤ C / diffusionScale t ^ k * r := he ▸ hc t ht δ hδ u x r hr.le hu
  have h₀ := one_le_diffusionScale ht
  obtain ⟨w, hw, hw'⟩ := Submodule.Quotient.norm_mk_lt (S.mkQL v)
    (by positivity : 0 < C / diffusionScale t ^ k * r)
  refine ⟨v - w, (Submodule.Quotient.eq S).mp hw.symm, ?_⟩
  change ‖v - (v - w)‖ ≤ _
  rw [sub_sub_cancel, mul_div_assoc, mul_assoc]
  linarith

theorem DiffusiveSymbol.output_eq {V : ℝ^2 → Cell E} (h : DiffusiveSymbol φ V d 0)
    (K : ℝ) (b : ℝ^2) {t : ℝ} (ht : 0 ≤ t) (u : BUC (ℝ^2) ℂ) (x) :
    h.output K b ht u x = phaseConvolution φ V b t u x (K * x 0) := by
  let e := PeriodicMap.evaluation (𝕜 := ℂ) (E := E) (P := 2 * Real.pi) (K * x 0)
  have hi : Integrable (fun z ↦ u (x - z) • 𝓕⁻ (transported φ V b t) z) := by
    have hc := continuous_inverseFourier (h.integrable_transported b t)
    refine ((h.integrable_inverse b ht).norm.mul_const ‖u‖).mono'
      ((u.continuous.comp (continuous_const.sub continuous_id)).smul hc).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (u.norm_apply_le _) (norm_nonneg _)
  change _ = e _
  rw [output, synthesis_apply, phaseConvolution, ← e.integral_comp_comm hi]
  simp only [map_smul]
  rfl
end SpiralWave
