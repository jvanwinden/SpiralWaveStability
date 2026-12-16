/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Fourier.DiffusiveKernel
public import SpiralWave.General.Fourier.TestWaves

@[expose] public noncomputable section

namespace SpiralWave
open BUC Complex Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform RealInnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev Cell (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  PeriodicMap ℂ (2 * Real.pi) E

def liftCell (K : ℝ) : Cell E →L[ℂ] BUC (ℝ^2) E :=
  ({ toFun := fun v ↦ v.pullback Real.two_pi_pos
       (K • EuclideanSpace.proj 0 : ℝ^2 →L[ℝ] ℝ).uniformContinuous
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : Cell E →ₗ[ℂ] BUC (ℝ^2) E).mkContinuous 1
    fun v ↦ (BUC.norm_le (by positivity)).mpr fun x ↦ by
      rw [one_mul]
      exact v.norm_apply_le _

def cellSection (K : ℝ) (H : ℝ^2 → Cell E) (u : BUC (ℝ^2) ℂ) (z : ℝ^2) : BUC (ℝ^2) E :=
  actionL (postcomp (ContinuousLinearMap.lsmul ℝ (E := E) ℂ)
    (shift (-z) u)) (liftCell K (H z))

theorem cellSection_apply (K : ℝ) (H : ℝ^2 → Cell E) (u : BUC (ℝ^2) ℂ) (z x : ℝ^2) :
    cellSection K H u z x = u (x - z) • H z (K * x 0) := by
  rw [sub_eq_add_neg]
  rfl

theorem norm_cellSection (K : ℝ) (H : ℝ^2 → Cell E) (u : BUC (ℝ^2) ℂ) (z : ℝ^2) :
    ‖cellSection K H u z‖ ≤ ‖H z‖ * ‖u‖ := by
  apply (BUC.norm_le (by positivity)).mpr
  intro x
  rw [cellSection_apply, norm_smul, mul_comm]
  exact mul_le_mul ((H z).norm_apply_le _) (u.norm_apply_le _) (norm_nonneg _) (norm_nonneg _)

theorem integrable_cellSection (K : ℝ) {H : ℝ^2 → Cell E} (hc : Continuous H)
    (hi : Integrable H) (u : BUC (ℝ^2) ℂ) : Integrable (cellSection K H u) := by
  have hh : Continuous (cellSection K H u) := by
    have ht := (postcomp (ContinuousLinearMap.lsmul ℝ (E := E) ℂ)).continuous.comp
      ((continuous_translate u).comp continuous_neg)
    exact (actionL.continuous.comp ht).clm_apply ((liftCell K).continuous.comp hc)
  exact (hi.norm.mul_const ‖u‖).mono' hh.aestronglyMeasurable
    (Eventually.of_forall (norm_cellSection K H u))

variable [CompleteSpace E]

def synthesis (K : ℝ) {H : ℝ^2 → Cell E} (hc : Continuous H) (hi : Integrable H) :
    BUC (ℝ^2) ℂ →L[ℂ] BUC (ℝ^2) E :=
  ({ toFun := fun u ↦ ∫ z, cellSection K H u z
     map_add' := fun u v ↦ by
       rw [← integral_add (integrable_cellSection K hc hi u) (integrable_cellSection K hc hi v)]
       apply integral_congr_ae
       filter_upwards with z
       apply BUC.ext
       intro x
       simp only [cellSection_apply, BUC.add_apply, add_smul]
     map_smul' := fun c u ↦ by
       rw [RingHom.id_apply, ← integral_smul]
       apply integral_congr_ae
       filter_upwards with z
       apply BUC.ext
       intro x
       simp only [cellSection_apply, complex_smul_apply, smul_eq_mul, mul_smul] } :
     BUC (ℝ^2) ℂ →ₗ[ℂ] BUC (ℝ^2) E).mkContinuous (∫ z, ‖H z‖) fun u ↦ by
       rw [← integral_mul_const]
       exact norm_integral_le_of_norm_le (hi.norm.mul_const ‖u‖)
         (Eventually.of_forall (norm_cellSection K H u))

theorem synthesis_apply (K : ℝ) {H : ℝ^2 → Cell E} (hc : Continuous H) (hi : Integrable H)
    (u : BUC (ℝ^2) ℂ) (x : ℝ^2) :
    synthesis K hc hi u x = ∫ z, u (x - z) • H z (K * x 0) := by
  have he := (BUC.evaluation x).integral_comp_comm (integrable_cellSection K hc hi u)
  simp only [evaluation_apply, cellSection_apply] at he
  exact he.symm

theorem synthesis_moment (K : ℝ) {H : ℝ^2 → Cell E} (hc : Continuous H) (hi : Integrable H)
    {m : ℕ} {δ : ℝ} {c : ℝ^2} {C : ℝ}
    (hw : Integrable (fun z ↦ (1 + δ * ‖z - c‖) ^ m * ‖H z‖))
    (hb : (∫ z, (1 + δ * ‖z - c‖) ^ m * ‖H z‖) ≤ C) :
    Moment (synthesis K hc hi) m δ c C := by
  intro x u r hr hu
  rw [synthesis_apply, mul_comm C]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb hr)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hw.const_mul _)
  filter_upwards with z
  rw [norm_smul, ← mul_assoc]
  have hh := hu (x - z)
  rw [dist_sub_left, dist_eq_norm] at hh
  exact mul_le_mul hh ((H z).norm_apply_le _) (norm_nonneg _) ((norm_nonneg _).trans hh)

theorem synthesis_shift (K : ℝ) {H : ℝ^2 → Cell E} (hc : Continuous H) (hi : Integrable H)
    {d : ℝ^2} (j : ℤ) (hd : K * d 0 = j • (2 * Real.pi)) (u) :
    synthesis K hc hi (shift d u) = shift d (synthesis K hc hi u) := by
  apply BUC.ext
  intro x
  rw [shift_apply, synthesis_apply, synthesis_apply]
  apply integral_congr_ae
  filter_upwards with z
  rw [shift_apply, PiLp.add_apply, mul_add, hd, (H z).periodic.zsmul j _, sub_add_eq_add_sub]

def cycles (p : ℝ^2) := (2 * Real.pi)⁻¹ • p

def radians (p : ℝ^2) := (2 * Real.pi) • p

@[simp] theorem radians_cycles (p : ℝ^2) : radians (cycles p) = p :=
  smul_inv_smul₀ Real.two_pi_pos.ne' _

omit [CompleteSpace E] in
theorem inverseFourier_formula (B : ℝ^2 → E) (x : ℝ^2) :
    𝓕⁻ B x = ∫ z, carrier (radians z) x • B z := by
  rw [Real.fourierInv_eq]
  simp only [Circle.smul_def, Real.fourierChar_apply, carrier, radians, real_inner_smul_left,
    mul_comm I]

theorem synthesis_character (K : ℝ) {B : ℝ^2 → Cell E} (hc : Continuous B) (hi : Integrable B)
    (hinv : Integrable (𝓕⁻ B)) {p : ℝ^2} {c : ℂ} {u : BUC (ℝ^2) ℂ}
    (hu : ∀ x, u x = carrier p x * c) (x : ℝ^2) :
    synthesis K (continuous_inverseFourier hi) hinv u x =
      (carrier p x * c) • B (cycles p) (K * x 0) := by
  have hf : Integrable (𝓕 B) := by
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using hinv.comp_neg
  have he := (PeriodicMap.evaluation (𝕜 := ℂ) (P := 2 * Real.pi) (E := E) (K * x 0)).integral_comp_comm
    ((Real.fourierIntegral_convergent_iff (cycles p)).mpr hinv)
  rw [← Real.fourier_eq, hc.fourier_fourierInv_eq hi hf] at he
  rw [synthesis_apply, ← PeriodicMap.evaluation_apply, ← he, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [hu, sub_eq_add_neg, carrier_add, Circle.smul_def, Real.fourierChar_apply, map_smul,
    PeriodicMap.evaluation_apply, smul_smul, cycles, real_inner_smul_right]
  rw [mul_neg, mul_inv_cancel_left₀ Real.two_pi_pos.ne', carrier, carrier, inner_neg_right,
    real_inner_comm p z, mul_comm I (↑(-_ : ℝ)), mul_right_comm]

def frequency : ℝ^2 →L[ℝ] ℂ × ℂ :=
  (2 * Real.pi) • ((ofRealCLM.comp (EuclideanSpace.proj 0)).prod
    (ofRealCLM.comp (EuclideanSpace.proj 1)))

theorem frequency_apply (z : ℝ^2) : frequency z = (↑(radians z 0), ↑(radians z 1)) := by
  simp [frequency, radians, Complex.real_smul]

theorem radians_sq (z : ℝ^2) :
    radians z 0 ^ 2 + radians z 1 ^ 2 = (2 * Real.pi) ^ 2 * ‖z‖ ^ 2 := by
  simp [radians, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow, mul_add]
end

def diffusionScale (t : ℝ) := √(1 + t)

theorem one_le_diffusionScale {t : ℝ} (ht : 0 ≤ t) : 1 ≤ diffusionScale t :=
  Real.one_le_sqrt.mpr (by linarith)

theorem diffusionScale_sq {t : ℝ} (ht : 0 ≤ t) : diffusionScale t ^ 2 = 1 + t :=
  Real.sq_sqrt (by linarith)

@[simp] theorem diffusionScale_zero : diffusionScale 0 = 1 := by simp [diffusionScale]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {φ : ℝ^2 → ℂ} {B : ℝ^2 → E} {d : ℝ} {k : ℕ}

/-- Starting the kernel one time unit into the flow keeps the estimates uniform down to t = 0. -/
def transported (φ : ℝ^2 → ℂ) (B : ℝ^2 → E) (b : ℝ^2) (t : ℝ) (z : ℝ^2) :=
  carrier (radians z) (-(t • b)) • damped φ B (diffusionScale t) z

namespace DiffusiveSymbol
variable (h : DiffusiveSymbol φ B d k) (b : ℝ^2)

theorem inverse_transported (t : ℝ) (x : ℝ^2) :
    𝓕⁻ (transported φ B b t) x = 𝓕⁻ (damped φ B (diffusionScale t)) (x - t • b) := by
  simp only [inverseFourier_formula, sub_eq_add_neg, carrier_add, transported, smul_smul]

include h

theorem continuous_transported (t : ℝ) : Continuous (transported φ B b t) := by
  refine Continuous.smul ?_ (h.contDiff _).continuous
  unfold carrier radians
  fun_prop

theorem integrable_transported (t : ℝ) : Integrable (transported φ B b t) :=
  (h.continuous_transported b t).integrable_of_hasCompactSupport h.compact.smul_left.smul_left

theorem transported_bound (m : ℕ) :
    ∃ C > 0, ∀ t ≥ 0, ∀ δ ∈ Icc 0 (diffusionScale t)⁻¹,
      let f := fun x ↦ (1 + δ * ‖x - t • b‖) ^ m * ‖𝓕⁻ (transported φ B b t) x‖
      Integrable f ∧ (∫ x, f x) ≤ C / diffusionScale t ^ k := by
  obtain ⟨C, hC, hc⟩ := h.integral_bound m
  refine ⟨C, hC, fun t ht δ hδ ↦ ?_⟩
  have hh := hc _ (one_le_diffusionScale ht) δ hδ
  simp only [inverse_transported]
  exact ⟨hh.1.comp_sub_right _, (integral_sub_right_eq_self _ _).trans_le hh.2⟩

theorem integrable_inverse {t : ℝ} (ht : 0 ≤ t) : Integrable (𝓕⁻ (transported φ B b t)) := by
  obtain ⟨_, _, hc⟩ := h.transported_bound b 0
  have hq := one_le_diffusionScale ht
  apply (integrable_norm_iff (continuous_inverseFourier
    (h.integrable_transported b t)).aestronglyMeasurable).mp
  simpa using (hc t ht 0 ⟨le_rfl, by positivity⟩).1
end DiffusiveSymbol

variable [CompleteSpace E] {V : ℝ^2 → Cell E}

def DiffusiveSymbol.output (h : DiffusiveSymbol φ V d k) (K : ℝ) (b : ℝ^2) {t : ℝ}
    (ht : 0 ≤ t) := synthesis K (continuous_inverseFourier (h.integrable_transported b t))
      (h.integrable_inverse b ht)

theorem DiffusiveSymbol.output_moment (h : DiffusiveSymbol φ V d k) (K : ℝ) (b : ℝ^2) (m : ℕ) :
    ∃ C > 0, ∀ t, ∀ ht : 0 ≤ t, ∀ δ ∈ Icc 0 (diffusionScale t)⁻¹,
      Moment (h.output K b ht) m δ (t • b) (C / diffusionScale t ^ k) := by
  obtain ⟨C, hC, hc⟩ := h.transported_bound b m
  exact ⟨C, hC, fun t ht δ hδ ↦ synthesis_moment K _ _ (hc t ht δ hδ).1 (hc t ht δ hδ).2⟩

theorem DiffusiveSymbol.output_local (h : DiffusiveSymbol φ V d 0) (K : ℝ) (b : ℝ^2)
    {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : ∃ C > 0, Moment (h.output K b ht) m 1 0 C := by
  obtain ⟨C, hC, hc⟩ := h.output_moment K b m
  have hq := one_le_diffusionScale ht
  have hh := hc t ht _ ⟨inv_nonneg.mpr (zero_le_one.trans hq), le_rfl⟩
  rw [pow_zero, div_one] at hh
  have hw : Moment (h.output K b ht) m 1 (t • b) (C * diffusionScale t ^ m) := by
    intro x u r hr hu
    rw [mul_assoc]
    apply hh _ _ _ (by positivity)
    intro y
    apply (hu y).trans
    rw [mul_right_comm, ← mul_pow, mul_add, mul_one, mul_inv_cancel_left₀ (by positivity :
      diffusionScale t ≠ 0), one_mul]
    rw [mul_comm _ r]
    gcongr
  exact ⟨_, by positivity, hw.recenter 0⟩

omit [CompleteSpace E] in
theorem transported_eq {t : ℝ} (ht : 0 ≤ t) (b z : ℝ^2) :
    transported φ B b t z =
      exp ((φ z - I * ↑(⟪radians z, b⟫ : ℝ)) * t) • transported φ B b 0 z := by
  simp only [transported, damped, diffusionScale_sq ht, diffusionScale_zero, carrier,
    zero_smul, neg_zero, inner_zero_right, ofReal_zero, mul_zero, exp_zero,
    inner_neg_right, real_inner_smul_right, smul_smul, ← exp_add]
  push_cast
  ring_nf
  rw [← exp_add]
end SpiralWave
