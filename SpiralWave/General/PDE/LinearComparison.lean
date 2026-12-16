/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Heat.DiffusionGenerator
public import SpiralWave.General.PDE.ParabolicComparison

@[expose] public noncomputable section

namespace SpiralWave
open InnerProductSpace Set
open scoped ContDiff Laplacian NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

namespace IsSmoothParabolic
variable {f : H → H} {D : H →ₗ[ℝ] H}

/-! Affine changes of spatial coordinates preserve the linear heat mild equation. -/
theorem affinePullback_mild (hp : IsSmoothParabolic f D)
    (A : ℝ → BUC (ℝ^2) (H →L[ℝ] H)) (hA : Continuous A)
    (e : ℝ^2 ≃ₗᵢ[ℝ] ℝ^2) (b : ℝ^2) {u₀ : BUC (ℝ^2) H} {u : ℝ → BUC (ℝ^2) H}
    (hu : hp.diffusionSemigroup.IsTimeDependentMild (fun t ↦ BUC.actionL (A t)) u₀ u) :
    hp.diffusionSemigroup.IsTimeDependentMild
      (fun t ↦ BUC.actionL (BUC.affinePullback e b (A t))) (BUC.affinePullback e b u₀)
      (fun t ↦ BUC.affinePullback e b (u t)) := by
  refine hu.map ((BUC.actionL.continuous.comp hA).clm_apply hu.1) (BUC.affinePullback e b)
    ?_ (fun _ ↦ rfl)
  exact fun t _ z ↦ hp.affinePullback_diffusionHeat e b t z

/-! Local uniform convergence of coefficients implies finite-time local convergence of mild evolutions. -/
theorem local_linear_convergence (hp : IsSmoothParabolic f D) {ι : Type*}
    (A B : ℝ → ι → ℝ → BUC (ℝ^2) (H →L[ℝ] H))
    (hA : ∀ ρ i, Continuous (A ρ i)) (hB : ∀ ρ i, Continuous (B ρ i))
    (u₀ : ℝ → ι → BUC (ℝ^2) H) (u v : ℝ → ι → ℝ → BUC (ℝ^2) H)
    (hu : ∀ ρ i, hp.diffusionSemigroup.IsTimeDependentMild
      (fun t ↦ BUC.actionL (A ρ i t)) (u₀ ρ i) (u ρ i))
    (hv : ∀ ρ i, hp.diffusionSemigroup.IsTimeDependentMild
      (fun t ↦ BUC.actionL (B ρ i t)) (u₀ ρ i) (v ρ i))
    {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hAb : ∀ ρ i s, s ∈ Icc 0 T → ‖A ρ i s‖ ≤ K)
    (hBb : ∀ ρ i s, s ∈ Icc 0 T → ‖B ρ i s‖ ≤ K)
    (hu₀ : ∀ ρ i, ‖u₀ ρ i‖ ≤ 1)
    (hlocal : ∀ S ≥ 0, ∀ δ > 0, ∃ ρ₀ > 0, ∀ ρ ≥ ρ₀, ∀ i s, s ∈ Icc 0 T →
      ∀ x : ℝ^2, ‖x‖ ≤ S → ‖A ρ i s x - B ρ i s x‖ ≤ δ) :
    ∀ R ≥ 0, ∀ ε > 0, ∃ ρ₀ > 0, ∀ ρ ≥ ρ₀, ∀ i t, t ∈ Icc 0 T →
      ∀ x : ℝ^2, ‖x‖ ≤ R → ‖u ρ i t x - v ρ i t x‖ < ε := by
  intro R _ ε hε
  let a := BUC.radialWeight (V := ℝ^2) zero_le_one 0
  let W : BUC (ℝ^2) H →L[ℝ] BUC (ℝ^2) H := BUC.scalarAction a
  let b := (hp.heatBound : ℝ)
  let ν := 2 * (1 : ℝ) ^ 2 * ↑hp.heatSpread
  let c := (hp.diffusionSemigroup.bound : ℝ)
  let N := c * 1 * Real.exp (c * K * T)
  have hc : 0 ≤ c := NNReal.coe_nonneg _
  have hN : 0 ≤ N := by unfold N; positivity
  have hvb (ρ : ℝ) (i : ι) (s : ℝ) (hs : s ∈ Icc 0 T) : ‖v ρ i s‖ ≤ N := by
    have hj := (BUC.actionL.continuous.comp (hB ρ i)).clm_apply (hv ρ i).1
    apply (hp.diffusionSemigroup.norm_mild_le hK (hv ρ i).1 hj (hv ρ i).2.2 _ hs.1).trans
    · unfold N c
      gcongr
      · exact hu₀ ρ i
      · exact hs.2
    · intro t ht
      exact (BUC.norm_action_le _ _).trans (mul_le_mul_of_nonneg_right
        (hBb ρ i t ⟨ht.1, ht.2.trans hs.2⟩) (norm_nonneg _))
  let C := Real.exp R * (T * (b * N) * Real.exp ((ν + b * K) * T))
  have hb : 0 ≤ b := by unfold b; positivity
  have hν : 0 ≤ ν := by unfold ν; positivity
  obtain ⟨δ, hδ, hs⟩ := exists_pos_mul_lt hε C
  obtain ⟨S, hS, htail⟩ := ((Filter.eventually_ge_atTop (0 : ℝ)).and
    ((Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (K + K)).eventually
      (gt_mem_nhds (by simpa using hδ : 0 * (K + K) < δ)))).exists
  obtain ⟨ρ₀, hρ₀, hc⟩ := hlocal S hS δ hδ
  refine ⟨ρ₀, hρ₀, fun ρ hρ i t ht x hx ↦ ?_⟩
  let P s := BUC.actionL (A ρ i s)
  let Q s := BUC.actionL (B ρ i s)
  have hp' := (BUC.actionL.continuous.comp (hA ρ i)).clm_apply (hu ρ i).1
  have hq' := (BUC.actionL.continuous.comp (hB ρ i)).clm_apply (hv ρ i).1
  have he := hp.diffusionSemigroup.mild_sub_eq hp' hq' (hu ρ i).2.2 (hv ρ i).2.2
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖W (P s (u ρ i s) - Q s (v ρ i s))‖ ≤ K * ‖W (u ρ i s - v ρ i s)‖ + δ * N := by
    let F := A ρ i s - B ρ i s
    have hF : ‖BUC.scalarAction a F‖ ≤ δ := by
      apply (BUC.norm_le hδ.le).mpr
      intro y
      rw [BUC.scalarAction_apply, norm_smul]
      rcases le_total ‖y‖ S with hy | hy
      · exact (mul_le_of_le_one_left (norm_nonneg _) ((a.norm_apply_le y).trans
          (BUC.norm_radialWeight_le _ _))).trans (hc ρ hρ i s hs y hy)
      refine le_trans ?_ htail.le
      simp only [a, BUC.radialWeight_apply, dist_zero_right, one_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hy)) ((F.norm_apply_le _).trans
        ((norm_sub_le _ _).trans (add_le_add (hAb ρ i s hs) (hBb ρ i s hs))))
        (norm_nonneg _) (Real.exp_pos _).le
    have hid : W (P s (u ρ i s) - Q s (v ρ i s)) =
        BUC.actionL (A ρ i s) (W (u ρ i s - v ρ i s)) +
          BUC.actionL (BUC.scalarAction a F) (v ρ i s) := by
      rw [show P s (u ρ i s) - Q s (v ρ i s) =
        P s (u ρ i s - v ρ i s) + BUC.actionL F (v ρ i s) by
          unfold P Q F
          rw [map_sub, map_sub BUC.actionL, _root_.sub_apply]
          abel]
      unfold P W
      rw [map_add, BUC.scalarAction_action]
      rfl
    rw [hid]
    exact (norm_add_le _ _).trans (add_le_add ((BUC.norm_action_le _ _).trans
      (mul_le_mul_of_nonneg_right (hAb ρ i s hs) (norm_nonneg _)))
      ((BUC.norm_action_le _ _).trans (mul_le_mul hF (hvb ρ i s hs) (norm_nonneg _) hδ.le)))
  have hh := hp.diffusionSemigroup.norm_weighted_mild_le W hb hν
    (fun _ hs ↦ hp.norm_scalarAction_diffusionHeat_le a (BUC.radialWeight_ratio zero_le_one 0) hs)
    ((hu ρ i).1.sub (hv ρ i).1) (hp'.sub hq') he hK (mul_nonneg hδ.le hN) hd ht
  rw [sub_self, map_zero, norm_zero, mul_zero, zero_add] at hh
  apply lt_of_le_of_lt (BUC.norm_apply_le_weighted zero_le_one 0 (u ρ i t - v ρ i t) x) _
  rw [dist_zero_right, one_mul]
  apply lt_of_le_of_lt _ hs
  unfold C
  rw [show Real.exp R * (T * (b * N) * Real.exp ((ν + b * K) * T)) * δ = Real.exp R * (T * (b * (δ * N)) *
    Real.exp ((ν + b * K) * T)) by ring]
  exact mul_le_mul (Real.exp_le_exp.mpr hx) (hh.trans (by gcongr; exact ht.2))
    (norm_nonneg _) (Real.exp_pos _).le
end IsSmoothParabolic

variable {f : H → H} {D : H →ₗ[ℝ] H}

/-! Zero initial data remain zero when the forcing is bounded by the solution norm. -/
theorem IsSmoothParabolic.eq_zero_of_linear_growth_forcing (h : IsSmoothParabolic f D)
    {u F : ℝ → ℝ^2 → H} {T M L : ℝ} (hL : 0 ≤ L)
    (hc : ContinuousOn (fun p : ℝ × ℝ^2 ↦ u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hj : ContDiffOn ℝ 1 (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hx : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (u t))
    (ht : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ u s x) (D (Δ (u t) x) + F t x) t)
    (hi : ∀ x, u 0 x = 0) (hbound : ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ M)
    (hforce : ∀ t ∈ Ioc 0 T, ∀ x, ‖F t x‖ ≤ L * ‖u t x‖) : ∀ t ∈ Icc 0 T, ∀ x, u t x = 0 := by
  intro t htm x
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound t htm x)
  obtain ⟨C, _, hb⟩ := h.exists_exponential_comparison_bound T (le_refl 0) hL ‖x‖
  have he := hb u F M hM 0 le_rfl hc hj hx ht (by simp [hi])
    (by simpa using hbound) (by simpa using hforce) t htm x le_rfl
  simpa using he

/-! Uniqueness for bounded complex-valued solutions with real parabolic coefficients. -/
theorem IsSmoothParabolic.complexified_linear_solution_eq (h : IsSmoothParabolic f D)
    {u v : ℝ → ℝ^2 → ComplexState H} {A : ℝ → ℝ^2 → H →L[ℝ] H}
    {T M N L : ℝ} (hL : 0 ≤ L)
    (hc : ContinuousOn (fun p : ℝ × ℝ^2 ↦ u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hc' : ContinuousOn (fun p : ℝ × ℝ^2 ↦ v p.1 p.2) (Icc 0 T ×ˢ univ))
    (hj : ContDiffOn ℝ 1 (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hj' : ContDiffOn ℝ 1 (Function.uncurry v) (Ioi 0 ×ˢ univ))
    (hx : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (u t))
    (hx' : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (v t))
    (ht : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ u s x)
        (complexify D.toContinuousLinearMap (Δ (u t) x) + complexify (A t x) (u t x)) t)
    (ht' : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ v s x)
        (complexify D.toContinuousLinearMap (Δ (v t) x) + complexify (A t x) (v t x)) t)
    (hi : ∀ x, u 0 x = v 0 x)
    (hbound : ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ M)
    (hbound' : ∀ t ∈ Icc 0 T, ∀ x, ‖v t x‖ ≤ N)
    (hA : ∀ t ∈ Ioc 0 T, ∀ x, ‖A t x‖ ≤ L) : ∀ t ∈ Icc 0 T, ∀ x, u t x = v t x := by
  let w := fun t x ↦ u t x - v t x
  have hw (t) (htm : t ∈ Ioc 0 T) : ContDiff ℝ 2 (w t) := (hx t htm).sub (hx' t htm)
  have hpart (P : ComplexState H →L[ℝ] H)
      (hcomm : ∀ (Q : H →L[ℝ] H) z, P (complexify Q z) = Q (P z)) :
      ∀ t ∈ Icc 0 T, ∀ x, P (w t x) = 0 := by
    apply h.eq_zero_of_linear_growth_forcing hL
      (u := fun t x ↦ P (w t x)) (F := fun t x ↦ A t x (P (w t x)))
      (M := ‖P‖ * (M + N))
    · exact P.continuous.comp_continuousOn (hc.sub hc')
    · exact P.contDiff.comp_contDiffOn (hj.sub hj')
    · exact fun t htm ↦ P.contDiff.comp (hw t htm)
    · intro t htm x
      have hΔ : Δ (fun y ↦ P (w t y)) x = P (Δ (w t) x) :=
        (hw t htm).contDiffAt.laplacian_CLM_comp_left
      have hs : Δ (w t) x = Δ (u t) x - Δ (v t) x :=
        (hx t htm).contDiffAt.laplacian_sub (hx' t htm).contDiffAt
      rw [hΔ, hs]
      have hd := P.hasFDerivAt.comp_hasDerivAt t ((ht t htm x).sub (ht' t htm x))
      simpa only [w, Pi.sub_apply, map_sub, map_add, hcomm, add_sub_add_comm, Function.comp_def] using! hd
    · simp [w, hi]
    · intro t htm x
      exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hbound t htm x) (hbound' t htm x))) (norm_nonneg P))
    · intro t htm x
      exact ((A t x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA t htm x) (norm_nonneg _))
  intro t htm x
  exact sub_eq_zero.mp (eq_zero_of_vector_parts_eq_zero
    (hpart vectorRe vectorRe_complexify t htm x) (hpart vectorIm vectorIm_complexify t htm x))
end SpiralWave
