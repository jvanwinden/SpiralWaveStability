/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.PDE.ClassicalBUCRegularity
public import SpiralWave.General.Dynamics.WeightedRelaxation

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-! Euclidean equivariance of the globally Lipschitz nonlinear BUC evolution. -/

namespace IsSmoothParabolic
variable {f : H → H} {D : H →ₗ[ℝ] H} (hp : IsSmoothParabolic f D)
variable {L : ℝ≥0} (hf : LipschitzWith L f)

theorem affinePullback_nonlinearEvolution (e : ℝ^2 ≃ₗᵢ[ℝ] ℝ^2) (b : ℝ^2) (t : ℝ)
    (u : BUC (ℝ^2) H) :
    BUC.affinePullback e b (hp.nonlinearEvolution hf t u) =
      hp.nonlinearEvolution hf t (BUC.affinePullback e b u) := by
  have hu := hp.nonlinearEvolution_mild hf u
  have hF := BUC.lipschitz_compLipschitz (α := ℝ^2) f hf
  have hm := hu.map (T := hp.diffusionSemigroup) (hF.continuous.comp hu.1)
    (BUC.affinePullback e b) (fun s _ z ↦ hp.affinePullback_diffusionHeat e b s z)
    (J := fun _ ↦ BUC.compLipschitz f hf) (fun _ ↦ rfl)
  exact congrFun (BoundedSemigroup.IsGlobalMild.eq_globalPath hp.diffusionSemigroup _ hF hm) t

theorem translated_nonlinearEvolution_solution (u : BUC (ℝ^2) H) (d : ℝ^2) :
    IsRDESolution f D (fun t x ↦ hp.nonlinearEvolution hf t u (x + d)) := by
  simpa only [← hp.affinePullback_nonlinearEvolution, BUC.affinePullback_apply] using!
    hp.nonlinearEvolution_isRDESolution hf (BUC.affinePullback (LinearIsometryEquiv.refl ℝ _) d u)

theorem nonlinearEvolution_nat_mul_fixed {T : ℝ} (hT : 0 ≤ T)
    {u : BUC (ℝ^2) H} (hu : hp.nonlinearEvolution hf T u = u) (j : ℕ) :
    hp.nonlinearEvolution hf (j * T) u = u := by
  rw [flow_nat_mul (hp.nonlinearEvolution hf) (hp.nonlinearEvolution_zero hf)
    (fun _ _ hs ht v ↦ hp.nonlinearEvolution_add hf v hs ht) hT, Function.iterate_fixed hu]

theorem nonlinearEvolution_norm_sub_le_of_le (u v : BUC (ℝ^2) H) {t T : ℝ} (ht : t ≤ T) :
    ‖hp.nonlinearEvolution hf t u - hp.nonlinearEvolution hf t v‖ ≤
      hp.diffusionSemigroup.growthBound L T * ‖u - v‖ :=
  hp.diffusionSemigroup.globalPath_norm_sub_le_of_le (BUC.compLipschitz f hf)
    (BUC.lipschitz_compLipschitz f hf) u v ht

end IsSmoothParabolic

namespace BoundedSemigroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (S : BoundedSemigroup E) (W : E →L[ℝ] E)

/-! Weighted estimates for differences of mild solutions and for their linearization errors. -/

variable {B ν M d T : ℝ} {F : E → E} {A : ℝ → E →L[ℝ] E} {u₀ v₀ : E} {u v z : ℝ → E}
theorem IsGlobalMild.norm_weighted_sub_le (hB : 0 ≤ B) (hν : 0 ≤ ν)
    (hS : ∀ t ≥ 0, ∀ x, ‖W (S.op t x)‖ ≤ B * Real.exp (ν * t) * ‖W x‖)
    (hF : Continuous F) (hM : 0 ≤ M) (hL : ∀ x y, ‖W (F x - F y)‖ ≤ M * ‖W (x - y)‖)
    (hu : S.IsGlobalMild F u₀ u) (hv : S.IsGlobalMild F v₀ v) {t : ℝ} (ht : 0 ≤ t) :
    ‖W (u t - v t)‖ ≤ B * ‖W (u₀ - v₀)‖ * Real.exp ((ν + B * M) * t) := by
  have he := S.mild_sub_eq (hF.comp hu.1) (hF.comp hv.1) hu.2.2 hv.2.2
  simpa only [mul_zero, add_zero, Pi.sub_apply, Function.comp_apply] using
    S.norm_weighted_mild_le W hB hν hS (hu.1.sub hv.1) ((hF.comp hu.1).sub (hF.comp hv.1))
      he hM (le_refl 0) (fun s _ ↦ by rw [add_zero]; exact hL _ _) (T := t) (t := t) ⟨ht, le_rfl⟩

theorem norm_weighted_linear_remainder_le (hB : 0 ≤ B) (hν : 0 ≤ ν)
    (hS : ∀ t ≥ 0, ∀ x, ‖W (S.op t x)‖ ≤ B * Real.exp (ν * t) * ‖W x‖)
    (hF : Continuous F) (hA : Continuous A) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hAb : ∀ s ∈ Icc 0 T, ∀ x, ‖W (A s x)‖ ≤ M * ‖W x‖)
    (hu : S.IsGlobalMild F u₀ u) (hv : S.IsGlobalMild F v₀ v)
    (hz : S.IsTimeDependentMild A (u₀ - v₀) z)
    (hdefect : ∀ s ∈ Icc 0 T, ‖W (F (u s) - F (v s) - A s (u s - v s))‖ ≤ d)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖W (u t - v t - z t)‖ ≤ T * (B * d) * Real.exp ((ν + B * M) * t) := by
  let G (s : ℝ) := F (u s) - F (v s)
  have hG : Continuous G := (hF.comp hu.1).sub (hF.comp hv.1)
  have huv := S.mild_sub_eq (hF.comp hu.1) (hF.comp hv.1) hu.2.2 hv.2.2
  have he := S.mild_sub_eq (u := u - v) hG (hA.clm_apply hz.1) huv hz.2.2
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) : ‖W (G s - A s (z s))‖ ≤ M * ‖W (u s - v s - z s)‖ + d := by
    have hid : G s - A s (z s) = A s (u s - v s - z s) + (G s - A s (u s - v s)) := by
      rw [map_sub (A s) (u s - v s)]
      abel
    rw [hid, map_add]
    exact (norm_add_le _ _).trans (add_le_add (hAb s hs _) (hdefect s hs))
  simpa only [sub_self, map_zero, norm_zero, mul_zero, zero_add, Pi.sub_apply] using
    S.norm_weighted_mild_le W hB hν hS ((hu.1.sub hv.1).sub hz.1) (hG.sub (hA.clm_apply hz.1))
      he hM hd hb ht
end BoundedSemigroup

namespace IsSmoothParabolic
variable {f : H → H} {D : H →ₗ[ℝ] H} (hp : IsSmoothParabolic f D)

/-! Quantitative weighted bounds for linear and nonlinear reaction-diffusion evolutions. -/

variable (a : BUC (ℝ^2) ℝ) {η : ℝ} (ha : ∀ x y, ‖a x‖ ≤ Real.exp (η * ‖y - x‖) * ‖a y‖)
include ha in
theorem norm_weighted_linear_evolution_le {A : ℝ → BUC (ℝ^2) (H →L[ℝ] H)}
    (hA : Continuous (fun t ↦ BUC.actionL (A t))) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ s ≥ 0, ‖BUC.actionL (A s)‖ ≤ M)
    {u₀ : BUC (ℝ^2) H} {u : ℝ → BUC (ℝ^2) H}
    (hu : hp.diffusionSemigroup.IsTimeDependentMild (fun s ↦ BUC.actionL (A s)) u₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖BUC.scalarAction a (u t)‖ ≤ (hp.heatBound : ℝ) * ‖BUC.scalarAction a u₀‖ *
      Real.exp ((2 * η ^ 2 * ↑hp.heatSpread + ↑hp.heatBound * M) * t) :=
  hu.norm_weighted_le hp.diffusionSemigroup (BUC.scalarAction a)
    (by positivity) (by positivity) (fun _ hs ↦ hp.norm_scalarAction_diffusionHeat_le a ha hs)
    hA hM (fun s hs ↦ BUC.norm_scalarAction_actionL_le a _ (hb s hs)) ht

/-- Lipschitz bound in a radial weight of exponent `η` up to time `T`. -/
def weightedGrowthBound (L : ℝ≥0) (T η : ℝ) : ℝ :=
  ↑hp.heatBound * Real.exp ((2 * η ^ 2 * ↑hp.heatSpread + ↑hp.heatBound * L) * T)

theorem weightedGrowthBound_nonneg (L : ℝ≥0) (T η : ℝ) : 0 ≤ hp.weightedGrowthBound L T η := by
  unfold weightedGrowthBound
  positivity

theorem norm_weighted_nonlinearEvolution_sub_le {L : ℝ≥0} (hf : LipschitzWith L f)
    (hη : 0 ≤ η) (c : ℝ^2) {T t : ℝ} (ht : t ∈ Icc 0 T) (u v : BUC (ℝ^2) H) :
    let W := BUC.scalarAction (E := H) (BUC.radialWeight hη c)
    ‖W (hp.nonlinearEvolution hf t u - hp.nonlinearEvolution hf t v)‖ ≤
      hp.weightedGrowthBound L T η * ‖W (u - v)‖ := by
  let a := BUC.radialWeight hη c
  apply ((hp.nonlinearEvolution_mild hf u).norm_weighted_sub_le hp.diffusionSemigroup
    (BUC.scalarAction a) hp.heatBound.coe_nonneg
    (by positivity : 0 ≤ 2 * η ^ 2 * ↑hp.heatSpread)
    (fun _ hs ↦ hp.norm_scalarAction_diffusionHeat_le a (BUC.radialWeight_ratio hη c) hs)
    (BUC.lipschitz_compLipschitz f hf).continuous L.coe_nonneg
    (BUC.norm_scalarAction_compLipschitz_sub_le a f hf) (hp.nonlinearEvolution_mild hf v) ht.1).trans
  rw [mul_right_comm, weightedGrowthBound]
  gcongr
  exact ht.2

/-- Smoothing a pair of periodic solutions over one period preserves the
size of their difference in the weighted norm, up to a fixed factor. -/
theorem exists_return_gradient_bound {T : ℝ} (hT : 0 < T) {L : ℝ≥0}
    (hf : LipschitzWith L f) :
    ∃ C ≥ 0, ∀ u v : BUC (ℝ^2) H, hp.nonlinearEvolution hf T u = u →
      hp.nonlinearEvolution hf T v = v → ∀ M : ℝ,
      (∀ s ∈ Icc 0 T, ‖BUC.scalarAction (BUC.radialWeight zero_le_one 0)
        (hp.nonlinearEvolution hf s u - hp.nonlinearEvolution hf s v)‖ ≤ M) →
      ∀ x : ℝ^2, ‖fderiv ℝ (u - v : BUC (ℝ^2) H) x‖ ≤ Real.exp ‖x‖ * (C * M) := by
  let W := BUC.radialWeight zero_le_one (0 : ℝ^2)
  obtain ⟨B, hB, hb⟩ := hp.exists_weighted_diffusionGradient_bound W
    (BUC.radialWeight_ratio zero_le_one 0) T
  refine ⟨B / Real.sqrt T + B * L * |∫ s in (0 : ℝ)..T, 1 / Real.sqrt (T - s)|,
    by positivity, fun u v hu hv M hm x ↦ ?_⟩
  have h₀ := hm 0 ⟨le_rfl, hT.le⟩
  simp only [hp.nonlinearEvolution_zero] at h₀
  have hM := (norm_nonneg _).trans h₀
  let F := fun w s ↦ BUC.compLipschitz f hf (hp.nonlinearEvolution hf s w)
  have hc (w) : Continuous (F w) :=
    (BUC.lipschitz_compLipschitz f hf).continuous.comp (hp.nonlinearEvolution_mild hf w).1
  have he := hp.diffusionSemigroup.mild_sub_eq (hc u) (hc v)
    (hp.nonlinearEvolution_mild hf u).2.2 (hp.nonlinearEvolution_mild hf v).2.2 T hT.le
  rw [hu, hv] at he
  let J := F u - F v
  have hJ : Continuous J := (hc u).sub (hc v)
  have hd : HasFDerivAt (u - v : BUC (ℝ^2) H)
      ((hp.diffusionGradient T (u - v) + hp.duhamelGradient J T) x) x := by
    nth_rw 1 [he]
    exact (hp.hasFDerivAt_diffusionHeat hT (u - v) x).add (hp.hasFDerivAt_duhamel hJ hT.le x)
  rw [hd.fderiv]
  apply (BUC.norm_apply_le_weighted zero_le_one 0 _ x).trans
  rw [dist_zero_right, one_mul, map_add, add_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (norm_add_le _ _).trans (add_le_add ((hb T ⟨hT, le_rfl⟩ _).trans
    (mul_le_mul_of_nonneg_left h₀ (by positivity))) ?_)
  rw [duhamelGradient, ← (BUC.scalarAction W).intervalIntegral_comp_comm
    (hp.intervalIntegrable_duhamelGradientIntegrand hJ hT.le)]
  refine (intervalIntegral.norm_integral_le_abs_of_norm_le ?_
    ((intervalIntegrable_inv_sqrt_sub hT.le).const_mul (B * (L * M)))).trans_eq ?_
  · filter_upwards [ae_mem_duhamelInterval hT.le] with s hs
    apply (hb _ ⟨sub_pos.mpr hs.2, sub_le_self _ hs.1.le⟩ (J s)).trans
    have hh := (BUC.norm_scalarAction_compLipschitz_sub_le W f hf _ _).trans
      (mul_le_mul_of_nonneg_left (hm s ⟨hs.1.le, hs.2.le⟩) L.coe_nonneg)
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ B / Real.sqrt (T - s))).trans_eq
      (by ring)
  · rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ B * (L * M))]
    ring

/-! Local linearization of the reaction-diffusion flow. The two factors may
carry different weights, including the uniform norm at exponent zero. -/
theorem exists_double_weighted_remainder_bound
    {L Q : ℝ≥0} (hL : LipschitzWith L f) (hD : LipschitzWith Q (fderiv ℝ f))
    {η ζ T M : ℝ} (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (hT : 0 ≤ T) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ (c : ℝ^2) (g u v : BUC (ℝ^2) H)
      (A : ℝ → BUC (ℝ^2) (H →L[ℝ] H)) (z : ℝ → BUC (ℝ^2) H),
      Continuous A → (∀ s ∈ Icc 0 T, ‖BUC.actionL (A s)‖ ≤ M) →
      (∀ s ∈ Icc 0 T, ∀ x, A s x = fderiv ℝ f (hp.nonlinearEvolution hL s g x)) →
      hp.diffusionSemigroup.IsTimeDependentMild (fun s ↦ BUC.actionL (A s)) (u - v) z →
      ∀ t ∈ Icc 0 T,
        ‖BUC.scalarAction (BUC.radialWeight (add_nonneg hη hζ) c)
          (hp.nonlinearEvolution hL t u - hp.nonlinearEvolution hL t v - z t)‖ ≤
          C * (‖BUC.scalarAction (BUC.radialWeight hη c) (v - g)‖ +
            ‖BUC.scalarAction (BUC.radialWeight hη c) (u - v)‖) *
              ‖BUC.scalarAction (BUC.radialWeight hζ c) (u - v)‖ := by
  let B : ℝ := ↑hp.heatBound
  let ν := 2 * (η + ζ) ^ 2 * ↑hp.heatSpread
  let J := hp.weightedGrowthBound L T
  have hB : 0 ≤ B := by unfold B; positivity
  have hν : 0 ≤ ν := by unfold ν; positivity
  have hJ := hp.weightedGrowthBound_nonneg L T
  have h₁ := hJ η
  have h₂ := hJ ζ
  refine ⟨T * B * Q * J η * J ζ * Real.exp ((ν + B * M) * T), by positivity,
    fun c g u v A z hA hb he hz t ht ↦ ?_⟩
  let W {r : ℝ} (hr : 0 ≤ r) : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H := BUC.scalarAction (BUC.radialWeight hr c)
  let a := BUC.radialWeight (add_nonneg hη hζ) c
  let F := hp.nonlinearEvolution hL
  let d := Q * J η * J ζ * (‖W hη (v - g)‖ + ‖W hη (u - v)‖) * ‖W hζ (u - v)‖
  have hd : 0 ≤ d := by unfold d; positivity
  have hdefect (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖BUC.scalarAction a (BUC.compLipschitz f hL (F s u) - BUC.compLipschitz f hL (F s v) -
        BUC.actionL (A s) (F s u - F s v))‖ ≤ d := by
    have hid : A s = BUC.compLipschitz (fderiv ℝ f) hD (F s g) := BUC.ext (he s hs)
    rw [hid]
    apply (BUC.norm_radialWeight_composition_sub_linear_le f _
      (fun x ↦ (hp.smooth.differentiable (by simp) x).hasFDerivAt)
      hL hD hη hζ c (F s u) (F s v) (F s g)).trans
    calc
      _ ≤ Q * (J η * ‖W hη (v - g)‖ + J η * ‖W hη (u - v)‖) * (J ζ * ‖W hζ (u - v)‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (add_le_add (hp.norm_weighted_nonlinearEvolution_sub_le hL hη c hs v g)
            (hp.norm_weighted_nonlinearEvolution_sub_le hL hη c hs u v)) Q.coe_nonneg)
          (hp.norm_weighted_nonlinearEvolution_sub_le hL hζ c hs u v) (norm_nonneg _) (by positivity)
      _ = d := by unfold d; ring
  apply (hp.diffusionSemigroup.norm_weighted_linear_remainder_le (BUC.scalarAction a) hB hν
    (fun _ hs ↦ hp.norm_scalarAction_diffusionHeat_le a
      (BUC.radialWeight_ratio (add_nonneg hη hζ) c) hs)
    (BUC.lipschitz_compLipschitz f hL).continuous (BUC.actionL.continuous.comp hA)
    hM hd (fun s hs ↦ BUC.norm_scalarAction_actionL_le a _ (hb s hs))
    (hp.nonlinearEvolution_mild hL u) (hp.nonlinearEvolution_mild hL v) hz hdefect ht).trans
  calc
    _ ≤ T * (B * d) * Real.exp ((ν + B * M) * T) := by gcongr; exact ht.2
    _ = _ := by unfold d W; ring

end IsSmoothParabolic
end SpiralWave
