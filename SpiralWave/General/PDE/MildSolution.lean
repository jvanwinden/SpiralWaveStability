/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Calculus.IntegralEstimates
public import SpiralWave.General.FunctionSpaces.PeriodicMap

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function MeasureTheory Set
open scoped NNReal Topology

/-! A uniformly bounded strongly continuous semigroup, with a continuous
extension to real times. The semigroup law is only imposed at nonnegative times.
-/

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

structure BoundedSemigroup where
  op : ℝ → E →L[ℝ] E
  bound : ℝ≥0
  norm_bound : ∀ t u, ‖op t u‖ ≤ bound * ‖u‖
  continuous : ∀ u, Continuous (fun t ↦ op t u)
  zero : ∀ u, op 0 u = u
  add : ∀ s ≥ 0, ∀ t ≥ 0, ∀ u, op (s + t) u = op s (op t u)

variable {E}

theorem BoundedSemigroup.jointContinuous (S : BoundedSemigroup E) :
    Continuous (fun p : ℝ × E ↦ S.op p.1 p.2) :=
  continuous_apply_of_uniform_bound S.op S.bound S.norm_bound S.continuous

namespace BoundedSemigroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
theorem integral_rescale_unit {t : ℝ} (g : ℝ → E) :
    t • ∫ s in Icc (0 : ℝ) 1, g (t * s) = ∫ s in (0 : ℝ)..t, g s := by
  by_cases ht : t = 0
  · simp [ht]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left g ht, smul_smul, mul_inv_cancel₀ ht, one_smul]
  simp

/-- Rescaling time expresses the Duhamel term as time times a continuous average.
At zero this average is the initial forcing. -/
theorem duhamel_average (S : BoundedSemigroup E) {J : ℝ → E} (hJ : Continuous J) :
    ∃ I : ℝ → E, Continuous I ∧ I 0 = J 0 ∧
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, S.op (t - s) (J s)) = fun t ↦ t • I t := by
  let I (t : ℝ) := ∫ r in Icc (0 : ℝ) 1, S.op (t * (1 - r)) (J (t * r))
  have hc : Continuous (fun p : ℝ × ℝ ↦ S.op (p.1 * (1 - p.2)) (J (p.1 * p.2))) :=
    S.jointContinuous.comp
      ((continuous_fst.mul (continuous_const.sub continuous_snd)).prodMk
        (hJ.comp (continuous_fst.mul continuous_snd)))
  have hI : Continuous I := continuous_parametric_integral_of_continuous hc isCompact_Icc
  refine ⟨I, hI, by simp [I, S.zero], funext fun t ↦ ?_⟩
  simpa only [I, mul_sub, mul_one] using
    (integral_rescale_unit (t := t) (fun s : ℝ ↦ S.op (t - s) (J s))).symm

theorem continuous_duhamel (S : BoundedSemigroup E) {J : ℝ → E} (hJ : Continuous J) :
    Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, S.op (t - s) (J s)) := by
  obtain ⟨I, hI, _, he⟩ := S.duhamel_average hJ
  rw [he]
  exact continuous_id.smul hI

theorem hasDerivAt_duhamel_zero (S : BoundedSemigroup E) {J : ℝ → E} (hJ : Continuous J) :
    HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, S.op (t - s) (J s)) (J 0) 0 := by
  obtain ⟨I, hI, hI0, hf⟩ := S.duhamel_average hJ
  rw [hf, hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto I (𝓝[≠] (0 : ℝ)) (𝓝 (J 0)) := by
    rw [← hI0]
    exact hI.continuousAt.mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  simp [zero_add, zero_smul, sub_zero, smul_smul, ht0]

omit [CompleteSpace E] in
theorem mild_sub_eq (S : BoundedSemigroup E) {u₀ v₀ : E} {u v : ℝ → E}
    {P Q : ℝ → E} (hP : Continuous P) (hQ : Continuous Q)
    (hu : ∀ t ≥ 0, u t = S.op t u₀ + ∫ s in (0 : ℝ)..t, S.op (t - s) (P s))
    (hv : ∀ t ≥ 0, v t = S.op t v₀ + ∫ s in (0 : ℝ)..t, S.op (t - s) (Q s)) :
    ∀ t ≥ 0, u t - v t = S.op t (u₀ - v₀) +
      ∫ s in (0 : ℝ)..t, S.op (t - s) (P s - Q s) := by
  intro t ht
  have hp : Continuous (fun s ↦ S.op (t - s) (P s)) :=
    S.jointContinuous.comp ((continuous_const.sub continuous_id).prodMk hP)
  have hq : Continuous (fun s ↦ S.op (t - s) (Q s)) :=
    S.jointContinuous.comp ((continuous_const.sub continuous_id).prodMk hQ)
  rw [hu t ht, hv t ht, add_sub_add_comm,
    ← intervalIntegral.integral_sub (hp.intervalIntegrable _ _) (hq.intervalIntegrable _ _)]
  simp only [map_sub]

section
/-! Gronwall estimates in a weighted norm for equations with an affine forcing bound. -/

variable (S : BoundedSemigroup E) (W : E →L[ℝ] E) {B ν M d T : ℝ}

/-- Discount the semigroup growth before applying Gronwall. This keeps the
exponent linear in time even when the norm of the weighted heat flow grows. -/
theorem norm_weighted_mild_le (hB : 0 ≤ B) (hν : 0 ≤ ν)
    (hS : ∀ t ≥ 0, ∀ x, ‖W (S.op t x)‖ ≤ B * Real.exp (ν * t) * ‖W x‖)
    {x : E} {u F : ℝ → E} (hu : Continuous u) (hF : Continuous F)
    (heq : ∀ t ≥ 0, u t = S.op t x + ∫ s in (0 : ℝ)..t, S.op (t - s) (F s))
    (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hbound : ∀ s ∈ Icc 0 T, ‖W (F s)‖ ≤ M * ‖W (u s)‖ + d)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖W (u t)‖ ≤ (B * ‖W x‖ + T * (B * d)) * Real.exp ((ν + B * M) * t) := by
  let r (s : ℝ) := Real.exp (-(ν * s)) * ‖W (u s)‖
  have hr : Continuous r := by unfold r; fun_prop
  have hpoint (q s : ℝ) (hs : s ∈ Icc 0 q) (hq : q ≤ T) :
      ‖W (S.op (q - s) (F s))‖ ≤ Real.exp (ν * q) * (B * d + B * M * r s) := by
    have hexp : Real.exp (ν * (q - s)) ≤ Real.exp (ν * q) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ hs.1) hν)
    calc
      _ ≤ B * Real.exp (ν * (q - s)) * (M * ‖W (u s)‖ + d) :=
        (hS _ (sub_nonneg.mpr hs.2) _).trans (mul_le_mul_of_nonneg_left
          (hbound s ⟨hs.1, hs.2.trans hq⟩) (by positivity))
      _ = Real.exp (ν * (q - s)) * (B * d) + Real.exp (ν * q) * (B * M * r s) := by
        dsimp only [r]
        rw [mul_sub, sub_eq_add_neg, Real.exp_add]
        ring
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hexp (mul_nonneg hB hd)) le_rfl
  have hb (q : ℝ) (hq : q ∈ Icc 0 T) :
      r q ≤ B * ‖W x‖ + T * (B * d) + B * M * ∫ s in (0 : ℝ)..q, r s := by
    have hi : IntervalIntegrable (fun s ↦ S.op (q - s) (F s)) volume 0 q :=
      (S.jointContinuous.comp ((continuous_const.sub continuous_id).prodMk hF)).intervalIntegrable _ _
    have hint : ‖∫ s in (0 : ℝ)..q, W (S.op (q - s) (F s))‖ ≤
        Real.exp (ν * q) * (T * (B * d) + B * M * ∫ s in (0 : ℝ)..q, r s) := by
      have hic : IntervalIntegrable (fun _ : ℝ ↦ B * d) volume 0 q :=
        continuous_const.intervalIntegrable _ _
      have hir := (hr.const_mul (B * M)).intervalIntegrable (μ := volume) 0 q
      calc
        _ ≤ ∫ s in (0 : ℝ)..q, Real.exp (ν * q) * (B * d + B * M * r s) :=
          intervalIntegral.norm_integral_le_of_norm_le hq.1
            (Filter.Eventually.of_forall fun s hs ↦ hpoint q s ⟨hs.1.le, hs.2⟩ hq.2)
            ((continuous_const.mul (continuous_const.add (hr.const_mul _))).intervalIntegrable _ _)
        _ = Real.exp (ν * q) * (q * (B * d) + B * M * ∫ s in (0 : ℝ)..q, r s) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hic hir,
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
          simp only [sub_zero, smul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hq.2 (mul_nonneg hB hd)) le_rfl)
          (Real.exp_pos _).le
    unfold r
    rw [heq q hq.1, map_add, ← W.intervalIntegral_comp_comm hi, Real.exp_neg, inv_mul_le_iff₀
      (Real.exp_pos _)]
    apply (norm_add_le _ _).trans
    apply (add_le_add (hS q hq.1 x) hint).trans_eq
    ring
  have hT := ht.1.trans ht.2
  have hh := integral_gronwall hr (by positivity) (mul_nonneg hB hM)
    (fun s _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hb t ht
  dsimp only [r] at hh
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hh
  rw [add_mul ν, Real.exp_add]
  exact hh.trans_eq (by ring)

theorem norm_mild_le {J u : ℝ → E} {u₀ : E} (hM : 0 ≤ M)
    (hu : Continuous u) (hJ : Continuous J)
    (eu : ∀ t ≥ 0, u t = S.op t u₀ + ∫ r in (0 : ℝ)..t, S.op (t - r) (J r))
    (hb : ∀ t ∈ Icc 0 T, ‖J t‖ ≤ M * ‖u t‖) (hT : 0 ≤ T) :
    ‖u T‖ ≤ S.bound * ‖u₀‖ * Real.exp ((S.bound : ℝ) * M * T) := by
  simpa only [ContinuousLinearMap.id_apply, mul_zero, add_zero, zero_add] using
    S.norm_weighted_mild_le (ContinuousLinearMap.id ℝ E) S.bound.coe_nonneg (le_refl 0)
      (fun t _ x ↦ by simpa using S.norm_bound t x) hu hJ eu hM (le_refl 0)
      (fun t ht ↦ by rw [add_zero]; exact hb t ht) (T := T) (t := T) ⟨hT, le_rfl⟩
end

/-! A single contraction on the whole half-line gives both autonomous
nonlinear trajectories and evolutions with time-dependent coefficients.
The unknown is the forcing multiplied by a decaying exponential. -/

variable (S : BoundedSemigroup E)
open scoped BoundedContinuousFunction

/-- A continuous mild solution for a time-dependent reaction, extended by
the initial value before time zero. -/
def IsMild (G : ℝ → E → E) (x : E) (u : ℝ → E) : Prop :=
  Continuous u ∧ (∀ t ≤ 0, u t = x) ∧
    ∀ t ≥ 0, u t = S.op t x + ∫ r in (0 : ℝ)..t, S.op (t - r) (G r (u r))

/-- A common Lipschitz bound up to time `T`, including the constant extension to negative time. -/
def growthBound (L T : ℝ) : ℝ := max 1 (S.bound * Real.exp ((S.bound : ℝ) * L * T))

omit [CompleteSpace E] in
theorem one_le_growthBound (L T : ℝ) : 1 ≤ S.growthBound L T := le_max_left _ _

section
variable {G : ℝ → E → E} {M : ℝ}
variable (hc : ∀ u : ℝ → E, Continuous u → Continuous (fun t ↦ G t (u t)))
variable (hM : 0 ≤ M) (hl : ∀ t x y, ‖G t x - G t y‖ ≤ M * ‖x - y‖)
include hc hM hl

/-- Grönwall controls differences for both autonomous and time-dependent reactions. -/
theorem IsMild.norm_sub_le {x y : E} {u v : ℝ → E} (hu : S.IsMild G x u) (hv : S.IsMild G y v)
    {t T : ℝ} (htT : t ≤ T) : ‖u t - v t‖ ≤ S.growthBound M T * ‖x - y‖ := by
  rcases le_total t 0 with ht | ht
  · rw [hu.2.1 t ht, hv.2.1 t ht]
    exact le_mul_of_one_le_left (norm_nonneg _) (S.one_le_growthBound M T)
  have hgu := hc u hu.1
  have hgv := hc v hv.1
  have hb := S.norm_mild_le hM (hu.1.sub hv.1) (hgu.sub hgv)
    (S.mild_sub_eq hgu hgv hu.2.2 hv.2.2) (fun s _ ↦ hl s _ _) ht
  rw [mul_right_comm] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_trans _ (le_max_right _ _)
  gcongr

theorem IsMild.unique {x : E} {u v : ℝ → E} (hu : S.IsMild G x u) (hv : S.IsMild G x v) :
    u = v := by
  funext t
  simpa [sub_eq_zero] using hu.norm_sub_le S hc hM hl hv (le_refl t)
end

theorem exists_mild (G : ℝ → E → E) (hc : ∀ u : ℝ → E, Continuous u → Continuous (fun t ↦ G t (u t)))
    {L M : ℝ} (hL : 0 ≤ L) (hl : ∀ t x y, ‖G t x - G t y‖ ≤ L * ‖x - y‖)
    (hb : ∀ t, ‖G t 0‖ ≤ M) (x : E) :
    ∃ u, S.IsMild G x u := by
  let a := 1 + (S.bound : ℝ) * L
  have ha : 0 < a := by unfold a; positivity
  let J (v : ℝ →ᵇ E) (t : ℝ) := Real.exp (a * t) • v t
  let U (v : ℝ →ᵇ E) (t : ℝ) := S.op t x + ∫ s in (0 : ℝ)..t, S.op (t - s) (J v s)
  let F (v : ℝ →ᵇ E) (t : ℝ) := Real.exp (-(a * t)) • G t (U v t)
  have hJ (v) : Continuous (J v) := (continuous_const.mul continuous_id).rexp.smul v.continuous
  have hU (v) : Continuous (U v) := (S.continuous x).add (S.continuous_duhamel (hJ v))
  have hi (v t) : IntervalIntegrable (fun s ↦ S.op (t - s) (J v s)) volume 0 t :=
    (S.jointContinuous.comp ((continuous_const.sub continuous_id).prodMk (hJ v))).intervalIntegrable _ _
  let k := (S.bound : ℝ) * L / a
  have hk : 0 ≤ k := by unfold k; positivity
  have hd (v w : ℝ →ᵇ E) (t : ℝ) (ht : 0 ≤ t) : ‖F v t - F w t‖ ≤ k * ‖v - w‖ := by
    have hu : ‖U v t - U w t‖ ≤ (S.bound : ℝ) * ‖v - w‖ * (a⁻¹ * Real.exp (a * t)) := by
      unfold U
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hi v t) (hi w t)]
      calc
        _ ≤ ∫ s in (0 : ℝ)..t, S.bound * ‖v - w‖ * Real.exp (a * s) := by
          apply intervalIntegral.norm_integral_le_of_norm_le ht
          · refine Eventually.of_forall fun s _ ↦ ?_
            unfold J
            rw [← map_sub, ← smul_sub]
            apply (S.norm_bound _ _).trans
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc (S.bound : ℝ), mul_comm ‖v - w‖]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((v - w).norm_coe_le_norm s) (Real.exp_pos _).le) S.bound.coe_nonneg
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
        _ ≤ _ := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.exp ha.ne',
            integral_exp, smul_eq_mul]
          gcongr
          exact sub_le_self _ (Real.exp_pos _).le
    unfold F
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply (mul_le_mul_of_nonneg_left ((hl _ _ _).trans
      (mul_le_mul_of_nonneg_left hu hL)) (Real.exp_pos _).le).trans_eq
    rw [Real.exp_neg]
    unfold k
    field_simp
  have hF (v) : Continuous (F v) :=
    (continuous_const.mul continuous_id).neg.rexp.smul (hc _ (hU v))
  have h0 (t : ℝ) (ht : 0 ≤ t) : ‖F 0 t‖ ≤ L * (S.bound * ‖x‖) + M := by
    have he : U 0 t = S.op t x := by simp [U, J]
    unfold F
    rw [he, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by simp [mul_nonneg ha.le ht]))).trans
    apply (norm_le_norm_sub_add _ (G t 0)).trans
    refine add_le_add ((hl _ _ _).trans ?_) (hb t)
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (S.norm_bound _ _) hL
  let T (v : ℝ →ᵇ E) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : ℝ ↦ F v (max t 0)) ((hF v).comp (continuous_id.max continuous_const))
    (k * ‖v - 0‖ + (L * (S.bound * ‖x‖) + M)) (fun t ↦
      (norm_le_norm_sub_add _ (F 0 (max t 0))).trans
        (add_le_add (hd v 0 _ (le_max_right _ _)) (h0 _ (le_max_right _ _))))
  have hT : ContractingWith ⟨k, hk⟩ T := by
    refine ⟨NNReal.coe_lt_coe.mp ((div_lt_iff₀ ha).mpr (by unfold a; simp)), LipschitzWith.of_dist_le_mul ?_⟩
    intro v w
    rw [dist_eq_norm, dist_eq_norm]
    exact (BoundedContinuousFunction.norm_le (mul_nonneg hk (norm_nonneg _))).mpr
      fun t ↦ hd v w _ (le_max_right _ _)
  let v := ContractingWith.fixedPoint T hT
  have hv : T v = v := hT.fixedPoint_isFixedPt
  refine ⟨fun t ↦ U v (max t 0), (hU v).comp (continuous_id.max continuous_const),
    fun t ht ↦ by simp [max_eq_right ht, U, S.zero], fun t ht ↦ ?_⟩
  dsimp only
  rw [max_eq_left ht]
  unfold U
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht] at hr
  have he : F v (max r 0) = v r := DFunLike.congr_fun hv r
  dsimp only
  unfold J
  rw [← he, max_eq_left hr.1]
  unfold F
  rw [Real.exp_neg, smul_inv_smul₀ (Real.exp_pos _).ne']

variable (F : E → E)

abbrev IsGlobalMild := S.IsMild (fun _ ↦ F)

variable {L : ℝ≥0} (hF : LipschitzWith L F)

include hF in
theorem exists_globalMild (u₀ : E) : ∃ u : ℝ → E, S.IsGlobalMild F u₀ u :=
  S.exists_mild (fun _ ↦ F) (fun _ hv ↦ hF.continuous.comp hv)
    L.coe_nonneg (fun _ ↦ hF.norm_sub_le) (fun _ ↦ le_refl ‖F 0‖) u₀

def globalPath (u₀ : E) := (S.exists_globalMild F hF u₀).choose

theorem globalPath_mild (u₀ : E) : S.IsGlobalMild F u₀ (S.globalPath F hF u₀) :=
  (S.exists_globalMild F hF u₀).choose_spec

theorem IsGlobalMild.eq_globalPath {u₀ : E} {u : ℝ → E} (hu : S.IsGlobalMild F u₀ u) :
    u = S.globalPath F hF u₀ :=
  hu.unique S (fun _ hv ↦ hF.continuous.comp hv) L.coe_nonneg (fun _ ↦ hF.norm_sub_le)
    (S.globalPath_mild F hF u₀)

/-! Restarting the mild equation and the autonomous evolution law. -/

/-- The Duhamel identity depends only on the forcing along the trajectory. -/
theorem restart_forcing {u₀ : E} {u J : ℝ → E} (hJ : Continuous J)
    (hu : ∀ t ≥ 0, u t = S.op t u₀ + ∫ r in (0 : ℝ)..t, S.op (t - r) (J r))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    u (s + t) = S.op t (u s) + ∫ r in (0 : ℝ)..t, S.op (t - r) (J (s + r)) := by
  have hc (a : ℝ) : Continuous (fun r ↦ S.op (a - r) (J r)) :=
    S.jointContinuous.comp ((continuous_const.sub continuous_id).prodMk hJ)
  have hfirst : S.op t (u s) = S.op (s + t) u₀ + ∫ r in (0 : ℝ)..s, S.op (s + t - r) (J r) := by
    rw [hu s hs, map_add, ← S.add t ht s hs u₀, add_comm t s,
      ← (S.op t).intervalIntegral_comp_comm ((hc s).intervalIntegrable 0 s)]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs] at hr
    dsimp only; rw [← S.add t ht (s - r) (sub_nonneg.mpr hr.2), show t + (s - r) = s + t - r by ring]
  have hsecond : (∫ r in s..(s + t), S.op (s + t - r) (J r)) =
      ∫ r in (0 : ℝ)..t, S.op (t - r) (J (s + r)) := by
    simpa only [add_zero, add_sub_add_left_eq_sub] using (intervalIntegral.integral_comp_add_left
      (fun r ↦ S.op (s + t - r) (J r)) s (a := 0) (b := t)).symm
  rw [hu (s + t) (add_nonneg hs ht), ← intervalIntegral.integral_add_adjacent_intervals
    ((hc (s + t)).intervalIntegrable 0 s)
    ((hc (s + t)).intervalIntegrable s (s + t)), ← add_assoc, ← hfirst, hsecond]

theorem IsMild.shift {G : ℝ → E → E} {u₀ : E} {u : ℝ → E} (hu : S.IsMild G u₀ u)
    (hG : Continuous (fun t ↦ G t (u t))) {s : ℝ} (hs : 0 ≤ s) :
    S.IsMild (fun t ↦ G (s + t)) (u s) (fun t ↦ u (s + max t 0)) := by
  refine ⟨hu.1.comp (continuous_const.add (continuous_id.max continuous_const)),
    fun t ht ↦ by simp [max_eq_right ht], fun t ht ↦ ?_⟩
  dsimp only
  rw [max_eq_left ht, S.restart_forcing hG hu.2.2 hs ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht] at hr
  simp only [max_eq_left hr.1]

theorem globalPath_add {L : ℝ≥0} (hF : LipschitzWith L F) (u₀ : E)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    S.globalPath F hF u₀ (s + t) = S.globalPath F hF (S.globalPath F hF u₀ s) t := by
  have hu := S.globalPath_mild F hF u₀
  have hh := IsGlobalMild.eq_globalPath S F hF (hu.shift S (hF.continuous.comp hu.1) hs)
  simpa only [max_eq_left ht] using congrFun hh t

/-- Differentiate a mild trajectory at any point in the generator domain. -/
theorem hasDerivWithinAt_forcing {S : BoundedSemigroup E} {u₀ : E} {u J : ℝ → E}
    (hc : Continuous J) (hu : ∀ t ≥ 0, u t = S.op t u₀ + ∫ r in (0 : ℝ)..t, S.op (t - r) (J r))
    {t : ℝ} (ht : 0 ≤ t) {A : E} (hA : HasDerivWithinAt (fun s : ℝ ↦ S.op s (u t)) A (Ici 0) 0) :
    HasDerivWithinAt u (A + J t) (Ici t) t := by
  have hJ : Continuous (fun s : ℝ ↦ J (t + s)) := hc.comp (continuous_const.add continuous_id)
  have hi : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, S.op (s - r) (J (t + r))) (J t) 0 := by
    simpa only [add_zero] using S.hasDerivAt_duhamel_zero hJ
  have hd : HasDerivWithinAt (fun s ↦ u (t + s)) (A + J t) (Ici 0) 0 :=
    (hA.add hi.hasDerivWithinAt).congr_of_mem (fun s hs ↦ S.restart_forcing hc hu ht hs) (by simp)
  have hh : HasDerivWithinAt (fun s : ℝ ↦ s - t) 1 (Ici t) t := ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
  have hm : MapsTo (fun s : ℝ ↦ s - t) (Ici t) (Ici 0) := fun s hs ↦ sub_nonneg.mpr hs
  simpa only [Function.comp_def, add_sub_cancel, one_smul] using hd.scomp_of_eq t hh hm (sub_self t).symm

abbrev IsTimeDependentMild (A : ℝ → E →L[ℝ] E) := S.IsMild (fun t ↦ A t)

/-- A bounded linear map commuting with the semigroups transports the
solution with its forcing. -/
theorem IsMild.map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : BoundedSemigroup E} {T : BoundedSemigroup F} {G : ℝ → E → E}
    {u₀ : E} {u : ℝ → E} (hu : S.IsMild G u₀ u) (hG : Continuous (fun t ↦ G t (u t)))
    (M : E →L[ℝ] F) (hS : ∀ t ≥ 0, ∀ z, M (S.op t z) = T.op t (M z))
    {J : ℝ → F → F} (hJ : ∀ t, M (G t (u t)) = J t (M (u t))) :
    T.IsMild J (M u₀) (fun t ↦ M (u t)) := by
  refine ⟨M.continuous.comp hu.1, fun t ht ↦ congrArg M (hu.2.1 t ht), fun t ht ↦ ?_⟩
  have hi : IntervalIntegrable (fun r ↦ S.op (t - r) (G r (u r))) volume 0 t :=
    (S.jointContinuous.comp ((continuous_const.sub continuous_id).prodMk hG)).intervalIntegrable 0 t
  dsimp only
  rw [hu.2.2 t ht, map_add, hS t ht, ← M.intervalIntegral_comp_comm hi]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le ht] at hr
  dsimp only
  rw [hS (t - r) (sub_nonneg.mpr hr.2), hJ]

variable (W : E →L[ℝ] E) {B ν M : ℝ}

theorem IsTimeDependentMild.norm_weighted_le (hB : 0 ≤ B) (hν : 0 ≤ ν)
    (hS : ∀ t ≥ 0, ∀ x, ‖W (S.op t x)‖ ≤ B * Real.exp (ν * t) * ‖W x‖)
    {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (hM : 0 ≤ M)
    (hbound : ∀ s ≥ 0, ∀ x, ‖W (A s x)‖ ≤ M * ‖W x‖)
    {x : E} {u : ℝ → E} (hu : S.IsTimeDependentMild A x u) {t : ℝ} (ht : 0 ≤ t) :
    ‖W (u t)‖ ≤ B * ‖W x‖ * Real.exp ((ν + B * M) * t) := by
  simpa only [mul_zero, add_zero] using S.norm_weighted_mild_le W hB hν hS hu.1
    (hA.clm_apply hu.1) hu.2.2 hM (le_refl 0)
    (fun s hs ↦ by rw [add_zero]; exact hbound s hs.1 _) (T := t) (t := t) ⟨ht, le_rfl⟩

theorem globalPath_norm_sub_le_of_le (u₀ v₀ : E) {t T : ℝ} (ht : t ≤ T) :
    ‖S.globalPath F hF u₀ t - S.globalPath F hF v₀ t‖ ≤ S.growthBound L T * ‖u₀ - v₀‖ :=
  (S.globalPath_mild F hF u₀).norm_sub_le S (fun _ hv ↦ hF.continuous.comp hv)
    L.coe_nonneg (fun _ ↦ hF.norm_sub_le) (S.globalPath_mild F hF v₀) ht

/-! Uniqueness makes the solution operator linear in the initial state. -/
theorem exists_linearEvolution (A : ℝ → E →L[ℝ] E) (hc : Continuous A)
    {M : ℝ} (hb : ∀ t, ‖A t‖ ≤ M) :
    ∃ T : ℝ → E →L[ℝ] E, ∀ x, S.IsTimeDependentMild A x (fun t ↦ T t x) := by
  have hm := (norm_nonneg _).trans (hb 0)
  have hcont (u : ℝ → E) (hu : Continuous u) := hc.clm_apply hu
  have hl (t : ℝ) (x y : E) : ‖A t x - A t y‖ ≤ M * ‖x - y‖ := by
    rw [← map_sub]
    exact (A t).le_of_opNorm_le (hb t) _
  have he (x : E) : ∃ u, S.IsTimeDependentMild A x u :=
    S.exists_mild (fun t ↦ A t) hcont hm hl (M := 0) (by simp) x
  choose u hu using he
  have hz : S.IsTimeDependentMild A 0 (fun _ ↦ 0) := ⟨continuous_const, fun _ _ ↦ rfl, by simp⟩
  have hadd (x y : E) : u (x + y) = u x + u y := by
    apply (hu _).unique S hcont hm hl
    refine ⟨(hu x).1.add (hu y).1, fun t ht ↦ by simp [(hu x).2.1 t ht, (hu y).2.1 t ht], ?_⟩
    intro t ht
    have hi (z) : IntervalIntegrable (fun s ↦ S.op (t - s) (A s (u z s))) volume 0 t :=
      (S.jointContinuous.comp ((continuous_const.sub continuous_id).prodMk
        (hc.clm_apply (hu z).1))).intervalIntegrable _ _
    simp only [Pi.add_apply, map_add, intervalIntegral.integral_add (hi x) (hi y)]
    rw [(hu x).2.2 _ ht, (hu y).2.2 _ ht, add_add_add_comm]
  have hsmul (c : ℝ) (x : E) : u (c • x) = c • u x := by
    apply (hu _).unique S hcont hm hl
    refine ⟨continuous_const.smul (hu x).1, fun t ht ↦ by simp [(hu x).2.1 t ht], ?_⟩
    intro t ht
    simp only [Pi.smul_apply, map_smul, intervalIntegral.integral_smul]
    rw [(hu x).2.2 _ ht, smul_add]
  let T (t : ℝ) : E →ₗ[ℝ] E := {
    toFun := fun x ↦ u x t
    map_add' := fun x y ↦ congrFun (hadd x y) t
    map_smul' := fun c x ↦ congrFun (hsmul c x) t }
  have hbound (t : ℝ) (x : E) : ‖T t x‖ ≤ S.growthBound M t * ‖x‖ := by
    simpa only [sub_zero] using! (hu x).norm_sub_le S hcont hm hl hz (le_refl t)
  exact ⟨fun t ↦ (T t).mkContinuous _ (hbound t), hu⟩

variable (V : E →L[ℝ] E)

def linearPerturbation := (S.exists_linearEvolution (fun _ ↦ V) continuous_const
  (fun _ ↦ le_refl ‖V‖)).choose

theorem linearPerturbation_mild (x : E) :
    S.IsGlobalMild V x (fun t ↦ S.linearPerturbation V t x) :=
  (S.exists_linearEvolution (fun _ ↦ V) continuous_const (fun _ ↦ le_refl ‖V‖)).choose_spec x

theorem linearPerturbation_apply (t : ℝ) (x : E) :
    S.linearPerturbation V t x = S.globalPath V V.lipschitzWith x t :=
  congrFun ((S.linearPerturbation_mild V x).eq_globalPath S V V.lipschitzWith) t

@[simp] theorem linearPerturbation_zero (x : E) : S.linearPerturbation V 0 x = x :=
  (S.linearPerturbation_mild V x).2.1 0 le_rfl

theorem linearPerturbation_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u₀ : E) :
    S.linearPerturbation V (s + t) u₀ = S.linearPerturbation V s (S.linearPerturbation V t u₀) := by
  simpa only [linearPerturbation_apply, add_comm] using
    S.globalPath_add V V.lipschitzWith u₀ ht hs

theorem IsTimeDependentMild.unique {S : BoundedSemigroup E} {A : ℝ → E →L[ℝ] E}
    {x : E} {u v : ℝ → E} (hu : S.IsTimeDependentMild A x u) (hv : S.IsTimeDependentMild A x v)
    (hc : Continuous A) (hb : ∀ t, ‖A t‖ ≤ M) : u = v :=
  IsMild.unique S (fun _ hw ↦ hc.clm_apply hw) ((norm_nonneg _).trans (hb 0))
    (fun t _ _ ↦ by rw [← map_sub]; exact (A t).le_of_opNorm_le (hb t) _) hu hv

/-! Periodic coefficients. The time arguments are elapsed time and initial time. -/
variable {P : ℝ} (A : PeriodicMap ℝ P (E →L[ℝ] E))

def periodicEvolution (t r : ℝ) : E →L[ℝ] E :=
  (S.exists_linearEvolution (fun s ↦ A (r + s))
    (A.continuous.comp (continuous_const.add continuous_id)) (fun s ↦ A.norm_apply_le (r + s))).choose t

theorem periodicEvolution_mild (r : ℝ) (u : E) :
    S.IsTimeDependentMild (fun t ↦ A (r + t)) u (fun t ↦ S.periodicEvolution A t r u) :=
  (S.exists_linearEvolution (fun s ↦ A (r + s))
    (A.continuous.comp (continuous_const.add continuous_id)) (fun s ↦ A.norm_apply_le (r + s))).choose_spec u

@[simp] theorem periodicEvolution_initial (r : ℝ) (u : E) : S.periodicEvolution A 0 r u = u :=
  (S.periodicEvolution_mild A r u).2.1 0 le_rfl

/-- Shifting a solution by one period restarts the same equation at its return value. -/
theorem periodicEvolution_add_period (hP : 0 ≤ P) {t : ℝ} (ht : 0 ≤ t) (u : E) :
    S.periodicEvolution A (t + P) 0 u =
      S.periodicEvolution A t 0 (S.periodicEvolution A P 0 u) := by
  have hm (v : E) : S.IsTimeDependentMild A v (fun s ↦ S.periodicEvolution A s 0 v) := by
    simpa only [zero_add] using S.periodicEvolution_mild A 0 v
  have hs := (hm u).shift S (A.continuous.clm_apply (hm u).1) hP
  have he : (fun s ↦ A (P + s)) = A := funext fun s ↦ (congrArg A (add_comm _ _)).trans (A.periodic s)
  change S.IsTimeDependentMild (fun s ↦ A (P + s)) _ _ at hs
  rw [he] at hs
  have hu := hs.unique (hm _) A.continuous A.norm_apply_le
  simpa only [max_eq_left ht, add_comm P t] using congrFun hu t
end BoundedSemigroup
end SpiralWave
