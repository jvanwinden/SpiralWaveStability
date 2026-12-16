/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Nonlinear.FarField.DiskComparison

@[expose] public noncomputable section

namespace SpiralWave
open Filter Set
open scoped NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

namespace IsSmoothSpiral

private abbrev Scalars := {z : ℂ // ‖z‖ ≤ 1}

private def component (z : Scalars) (x : ComplexState H) := vectorRe (z.val • x)

private theorem component_le (z : Scalars) (x : ComplexState H) : ‖component z x‖ ≤ ‖x‖ := by
  apply (norm_vectorRe_le _).trans
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) z.property

private theorem norm_le_of_components {x : ComplexState H} {A : ℝ}
    (h : ∀ z, ‖component z x‖ ≤ A) : ‖x‖ ≤ 2 * A := by
  have hre : ‖vectorRe x‖ ≤ A := by simpa [component] using h ⟨1, by simp⟩
  have him : ‖vectorIm x‖ ≤ A := by
    have hh := h ⟨-Complex.I, by simp⟩
    change ‖vectorRe (-Complex.I • x)‖ ≤ A at hh
    rw [← complex_vector_decompose x, smul_add, smul_smul, map_add,
      vectorRe_smul_realToComplex, vectorRe_smul_realToComplex] at hh
    simpa using hh
  rw [← complex_vector_decompose x, two_mul]
  apply (norm_add_le _ _).trans
  rw [norm_realToComplex, norm_smul, Complex.norm_I, one_mul, norm_realToComplex]
  exact add_le_add hre him

variable (hs : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)
variable (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)
variable {L Q : ℝ≥0} (hf : LipschitzWith L f) (hD : LipschitzWith Q (fderiv ℝ f))

include hD in
private theorem small_returns (N : ℕ) (u : BUC (ℝ^2) (ComplexState H)) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ v : Scalars → ℕ → BUC (ℝ^2) H,
      (∀ z, hs.IsReturnOrbit hp hw hf (v z)) ∧ (∀ z, ∀ k ≤ N, ‖v z k‖ ≤ δ) ∧
      ∀ z, ∀ k ≤ N, ∀ x, ‖v z k x - t • component z ((hs.periodMap hp hw.smooth ^ k) u x)‖ ≤
        t * a := by
  let A := hs.periodMap hp hw.smooth
  let p := hs.profileBUC hw.smooth
  let g (z : Scalars) := BUC.postcomp vectorRe (z.val • u)
  let v (t : ℝ) (z : Scalars) (k : ℕ) :=
    hs.perturbationBUC hp hw hf (t • g z + p) (k * rotationPeriod ω₀)
  suffices hh : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k ∈ Iic N, ∀ z,
      ‖v t z k‖ ≤ δ ∧ ∀ x, ‖v t z k x - t • component z ((A ^ k) u x)‖ ≤ t * a by
    filter_upwards [hh] with t ht
    exact ⟨v t, fun z ↦ hs.perturbationBUC_isReturnOrbit hp hw hf _,
      fun z k hk ↦ (ht k hk z).1, fun z k hk ↦ (ht k hk z).2⟩
  apply (eventually_all_finite (finite_Iic N)).mpr
  intro k _
  obtain ⟨C, hC, hc⟩ := hs.period_remainder hp hw hf hD (le_refl 0) k
  have small (b : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t : ℝ in 𝓝[>] 0, t * b ≤ ε :=
    ((show Continuous (fun t : ℝ ↦ t * b) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)).eventually (ge_mem_nhds (by simpa using hε))
  filter_upwards [self_mem_nhdsWithin, small (C * ‖u‖ ^ 2) ha, small (a + ‖(A ^ k) u‖) hδ]
    with t ht ht₁ ht₂ z
  have ht' : 0 < t := ht
  have hg : ‖t • g z‖ ≤ t * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht'.le]
    apply mul_le_mul_of_nonneg_left _ ht'.le
    apply (BUC.norm_postcomp_vectorRe_le _).trans
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) z.property
  let w := BUC.postcomp vectorRe (z.val • (A ^ k) u)
  have he : ‖v t z k - t • w‖ ≤ t * a := by
    have hh := hc (t • g z + p) p
    simp only [BUC.scalarAction_radialWeight_zero, p, hs.profileBUC_nat_mul hp hw hf,
      add_sub_cancel_right, sub_self, norm_zero, zero_add, map_smul] at hh
    have hw' : w = (hs.realPeriodMap hp hw.smooth ^ k) (g z) := by
      unfold w A g
      rw [← map_smul, ← hs.complexify_realPeriodMap, ← BUC.complexifyOperatorC_pow,
        BUC.realPart_complexifyOperatorC]
    unfold v
    rw [hs.perturbationBUC_nat_mul, hw']
    apply hh.trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hg hC) hg (norm_nonneg _) (by positivity)).trans
    nlinarith only [mul_le_mul_of_nonneg_left ht₁ ht'.le]
  refine ⟨?_, fun x ↦ ((v t z k - t • w).norm_apply_le x).trans he⟩
  have hb : ‖w‖ ≤ ‖(A ^ k) u‖ := by
    apply (BUC.norm_postcomp_vectorRe_le _).trans
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) z.property
  apply (norm_le_norm_sub_add _ (t • w)).trans
  rw [norm_smul, Real.norm_of_nonneg ht'.le]
  rw [mul_add] at ht₂
  exact (add_le_add he (mul_le_mul_of_nonneg_left hb ht'.le)).trans ht₂

private theorem small_value {v : H} {u : ComplexState H} {a t M : ℝ} (ht : 0 < t)
    {z : Scalars} (hv : ‖v - t • component z u‖ ≤ t * a) (hu : ‖u‖ ≤ M) :
    ‖v‖ ≤ t * (a + M) := by
  apply (norm_le_norm_sub_add v (t • component z u)).trans
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_add]
  exact add_le_add hv (mul_le_mul_of_nonneg_left ((component_le z u).trans hu) ht.le)

private theorem recover_value {v : Scalars → H} {u : ComplexState H} {a t M : ℝ} (ht : 0 < t)
    (hv : ∀ z, ‖v z - t • component z u‖ ≤ t * a) (hu : ∀ z, ‖v z‖ ≤ t * M) :
    ‖u‖ ≤ 2 * (a + M) := by
  apply norm_le_of_components
  intro z
  apply le_of_mul_le_mul_left _ ht
  rw [← Real.norm_of_nonneg ht.le, ← norm_smul, Real.norm_of_nonneg ht.le, mul_add]
  apply (norm_le_norm_sub_add _ (v z)).trans
  rw [norm_sub_rev]
  exact add_le_add (hv z) (hu z)

private theorem match_component {v w : H} {u u' : ComplexState H} {a t M : ℝ} (ht : 0 < t)
    {i : Scalars} {z : ℂ} (hz : ‖z‖ ≤ 1) (hv : ‖v - t • component i u‖ ≤ t * a)
    (hw : ‖w - t • component ⟨i.val * z, by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) i.property).trans hz⟩ u'‖ ≤ t * a)
    {n : ℕ} (hm : (n : ℝ) * ‖u - z • u'‖ ≤ M) :
    (n : ℝ) * ‖v - w‖ ≤ t * (2 * n * a + M) := by
  let i' : Scalars := ⟨i.val * z, by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) i.property).trans hz⟩
  have he : v - w = ((v - t • component i u) - (w - t • component i' u')) +
      t • component i (u - z • u') := by
    simp only [i', component, smul_sub, map_sub, mul_smul]
    abel
  rw [he]
  have hh := (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add hv hw))
    (show ‖t • component i (u - z • u')‖ ≤ t * ‖u - z • u'‖ by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left (component_le _ _) ht.le))
  apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)).trans
  nlinarith only [mul_le_mul_of_nonneg_left hm ht.le]

include hD in
theorem linear_comparison {q : PlanarComparison U w ω₀ m K} {s : BlochPhaseSplit hw hp}
    {g : s.GradientCorrectors} (T : q.FitChart hs g) {H₀ : ℝ≥0}
    (hH : LipschitzWith H₀ (fderiv ℝ (fderiv ℝ f))) (h : T.HasWindowControl hf) :
    hs.HasLinearComparison hp hw := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  constructor
  · have hphase := T.phaseEstimates_of_windowControl hf hD hH h
    obtain ⟨B, hB, δ, hδ, hb⟩ := T.discrete_of_comparison hf
      (T.comparison_of_estimates hf hphase zero_lt_one)
    refine ⟨2 * (1 + B * 2), by linarith, fun E hE u hu N hi ↦ ?_⟩
    obtain ⟨t, ht, v, hv, hsmall, hv'⟩ := (hpos.and
      (hs.small_returns hp hw hf hD N u hE hδ)).exists
    have ht' : 0 < t := ht
    have bound (z : Scalars) : ‖v z N‖ ≤ t * (B * (E + E)) := by
      rw [mul_left_comm]
      apply hb _ (by positivity) _ (hv z) _ N (hsmall z)
      · intro k hk x hx
        rw [one_mul] at hx
        exact small_value ht' (hv' z k hk x) (hi k hk x hx)
      apply (BUC.norm_le (by positivity)).mpr
      intro x
      exact small_value ht' (hv' z 0 (Nat.zero_le _) x) ((u.norm_apply_le x).trans hu)
    apply (BUC.norm_le (by positivity)).mpr
    intro x
    apply (recover_value (v := fun z ↦ v z N x) ht' (fun z ↦ hv' z _ le_rfl x)
      (fun z ↦ ((v z N).norm_apply_le x).trans (bound z))).trans_eq
    ring
  intro c hc ε hε
  obtain ⟨j, hj, S, hS, δ, hδ, τ, hτ, hb⟩ :=
    T.disk_comparison (ι := Scalars) hf hD hH h (show 0 < ε / 8 by positivity) hc
  refine ⟨j, hj, S, hS, τ, hτ, ?_⟩
  filter_upwards [hb] with n hn
  intro k hk M hM u z hz hu hcore hmatch i hi
  let a := min M (min (ε * M / 4) (τ * M / (2 * n + 1)))
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ M := min_le_left _ _
  have ha₂ : a ≤ ε * M / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have ha₃ : a * (2 * n + 1) ≤ τ * M :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have ha₄ : a ≤ τ * M := (le_mul_of_one_le_right ha.le
    (le_add_of_nonneg_left (by positivity))).trans ha₃
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ δ / (2 * M) :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by positivity))
  obtain ⟨t, ht, hδ', v, hv, _, hv'⟩ :=
    (hpos.and (hle.and (hs.small_returns hp hw hf hD (k + j) u ha hδ))).exists
  have ht' : 0 < t := ht
  have h₀ : t * (2 * M) ≤ δ := (le_div_iff₀ (by positivity)).mp hδ'
  have hvb (i : Scalars) (l : ℕ) (hl : l ≤ k + j) : ‖v i l‖ ≤ t * (2 * M) := by
    apply (BUC.norm_le (by positivity)).mpr
    intro x
    exact (small_value ht' (hv' i l hl x) ((BUC.norm_apply_le _ x).trans (hu l hl))).trans
      (mul_le_mul_of_nonneg_left (by linarith) ht'.le)
  have hvc (i : Scalars) (x : ℝ^2) (hx : ‖x‖ ≤ S) : ‖v i (k + j) x‖ ≤ τ * (t * (2 * M)) := by
    rw [mul_left_comm]
    exact (small_value ht' (hv' i _ le_rfl x) (hcore x hx)).trans
      (mul_le_mul_of_nonneg_left (by linarith) ht'.le)
  have hvm (i : Scalars) : ∃ i', ∀ x : ℝ^2, ‖x‖ ≤ c * n + S →
      (n : ℝ) * ‖v i k x - v i' (k + j) x‖ ≤ τ * (t * (2 * M)) := by
    let i' : Scalars := ⟨i.val * z, by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) i.property).trans hz⟩
    refine ⟨i', fun x hx ↦ ?_⟩
    rw [mul_left_comm τ]
    apply (match_component ht' hz (hv' i k (Nat.le_add_right k j) x)
      (hv' i' _ le_rfl x) (hmatch x hx)).trans
    apply mul_le_mul_of_nonneg_left _ ht'.le
    linarith
  have hq := hn k hk _ ⟨by positivity, h₀⟩ v hv hvb hvc hvm
  apply (recover_value (v := fun z ↦ v z (k + j) i) (M := ε / 8 * (2 * M)) ht'
    (fun z ↦ hv' z _ le_rfl i) (fun z ↦ by rw [mul_left_comm t]; exact hq z i hi)).trans
  linarith

end IsSmoothSpiral
end SpiralWave
