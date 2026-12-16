/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Linear.Core.TailDecay

@[expose] public noncomputable section

namespace SpiralWave
open Filter Set
open scoped ContDiff Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

namespace IsSmoothSpiral

variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}
variable (h : IsSmoothSpiral f D ω₀ m U K w) (hp : IsSmoothParabolic f D)
section
variable (hw : ContDiff ℝ ∞ w) {η : ℝ} (hη : 0 ≤ η)

/-- The two growth bounds needed to test the core hypothesis. -/
structure HasModeGrowth : Prop where
  bounded : ∀ {z : ℂ} {u : WeightedSpace (ℝ^2) H hη},
    h.weightedPeriodMap hp hw hη u = z • u → 1 ≤ ‖z‖ →
    ∃ C, ∀ x, ‖WeightedSpace.evaluation hη x u‖ ≤ C * (1 + ‖x‖) ^ (0 : ℕ)
  linear : ∀ {u v : WeightedSpace (ℝ^2) H hη},
    h.weightedPeriodMap hp hw hη u = u → h.weightedPeriodMap hp hw hη v = v + u →
    ∃ C, ∀ x, ‖WeightedSpace.evaluation hη x v‖ ≤ C * (1 + ‖x‖) ^ (1 : ℕ)

end

variable (hw : IsStableOutgoingWaveTrain f D K ((m : ℝ) * ω₀) w)

/-- Two comparisons on bounded data. The first propagates control on an
expanding disk to the whole plane. The second propagates control on a fixed
core to a large disk for returns that agree there up to a scalar and a small error. -/
structure HasLinearComparison : Prop where
  exterior : ∃ B ≥ 1, ∀ E > 0, ∀ u : BUC (ℝ^2) (ComplexState H), ‖u‖ ≤ E → ∀ N : ℕ,
    (∀ k ≤ N, ∀ x : ℝ^2, ‖x‖ ≤ k → ‖(h.periodMap hp hw.smooth ^ k) u x‖ ≤ E) →
    ‖(h.periodMap hp hw.smooth ^ N) u‖ ≤ B * E
  disk : ∀ c > 0, ∀ ε > 0, ∃ j : ℕ, 0 < j ∧ ∃ S > 0, ∃ τ > 0, ∀ᶠ n : ℕ in atTop,
    ∀ k ≥ n, ∀ M > 0, ∀ u : BUC (ℝ^2) (ComplexState H), ∀ z : ℂ, ‖z‖ ≤ 1 →
    (∀ i ≤ k + j, ‖(h.periodMap hp hw.smooth ^ i) u‖ ≤ M) →
    (∀ x : ℝ^2, ‖x‖ ≤ S → ‖(h.periodMap hp hw.smooth ^ (k + j)) u x‖ ≤ τ * M) →
    (∀ x : ℝ^2, ‖x‖ ≤ c * n + S → (n : ℝ) *
      ‖(h.periodMap hp hw.smooth ^ k) u x - z • (h.periodMap hp hw.smooth ^ (k + j)) u x‖ ≤ τ * M) →
    ∀ x : ℝ^2, ‖x‖ ≤ c * n → ‖(h.periodMap hp hw.smooth ^ (k + j)) u x‖ ≤ ε * M

open WeightedSpace
variable {η : ℝ} (hη : 0 ≤ η)

private theorem chain_pow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (B : X →L[ℂ] X) {z : ℂ} {u v : X} (hu : B u = z • u) (hv : B v = z • (v + u))
    (i : ℕ) : (B ^ i) v = z ^ i • (v + (i : ℂ) • u) := by
  induction i with
  | zero => rw [pow_zero, pow_zero, Nat.cast_zero, zero_smul, add_zero, one_smul]; rfl
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, map_add, map_smul, hu, hv,
      pow_succ, Nat.cast_succ, add_smul, one_smul, mul_smul, smul_comm (i : ℂ) z, ← smul_add]
    congr 2
    abel

private theorem inv_pow_norm {z : ℂ} (hz : 1 ≤ ‖z‖) (i : ℕ) : ‖z⁻¹ ^ i‖ ≤ 1 := by
  rw [norm_pow, norm_inv]
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hz)

private theorem chain_return {z : ℂ} (hz : 1 ≤ ‖z‖) {u v : WeightedSpace (ℝ^2) H hη}
    (hu : h.weightedPeriodMap hp hw.smooth hη u = z • u)
    (hv : h.weightedPeriodMap hp hw.smooth hη v = z • (v + u))
    (g : BUC (ℝ^2) (ComplexState H)) {i N : ℕ} (hi : i ≤ N) (x : ℝ^2) :
    (h.periodMap hp hw.smooth ^ i) (z⁻¹ ^ N • g) x =
      z⁻¹ ^ (N - i) • (evaluation hη x v + (i : ℂ) • evaluation hη x u) -
      evaluation hη x (z⁻¹ ^ N • (h.weightedPeriodMap hp hw.smooth hη ^ i)
        (v - inclusion hη g)) := by
  have hz' : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  have hc : z⁻¹ ^ N * z ^ i = z⁻¹ ^ (N - i) := by
    conv_lhs => lhs; arg 2; rw [← Nat.sub_add_cancel hi]
    rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hz', one_pow, mul_one]
  rw [(h.weightedPeriodMap hp hw.smooth hη ^ i).map_sub, chain_pow _ hu hv, h.weightedPeriodMap_pow_inclusion hη hp hw,
    smul_sub, ← mul_smul, hc, (evaluation hη x).map_sub, (evaluation hη x).map_smul,
    (evaluation hη x).map_add, (evaluation hη x).map_smul, (evaluation hη x).map_smul,
    evaluation_inclusion, sub_sub_cancel, map_smul, BUC.complex_smul_apply]

omit [FiniteDimensional ℝ H] in
private theorem chain_norm {z : ℂ} (hz : 1 ≤ ‖z‖) {x y e : ComplexState H} (N i : ℕ) :
    ‖z⁻¹ ^ (N - i) • (x + (i : ℂ) • y) - e‖ ≤ ‖x‖ + i * ‖y‖ + ‖e‖ := by
  apply (norm_sub_le _ _).trans
  apply add_le_add _ le_rfl
  rw [norm_smul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (inv_pow_norm hz _)).trans
  simpa only [norm_smul, Complex.norm_natCast] using norm_add_le x ((i : ℂ) • y)

omit [FiniteDimensional ℝ H] in
private theorem chain_difference {z : ℂ} (hz : 1 ≤ ‖z‖) (x y e e' : ComplexState H) (k j : ℕ) :
    ‖(z⁻¹ ^ j • (x + (k : ℂ) • y) - e) -
      z⁻¹ ^ j • (x + ((k + j : ℕ) : ℂ) • y - e')‖ ≤ ‖e‖ + (j * ‖y‖ + ‖e'‖) := by
  rw [show (z⁻¹ ^ j • (x + (k : ℂ) • y) - e) -
      z⁻¹ ^ j • (x + ((k + j : ℕ) : ℂ) • y - e') =
      -(e + z⁻¹ ^ j • ((j : ℂ) • y - e')) by
        rw [Nat.cast_add, add_smul]; simp only [smul_sub, smul_add]; abel, norm_neg]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  rw [norm_smul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (inv_pow_norm hz _)).trans
  simpa only [norm_smul, Complex.norm_natCast] using norm_sub_le ((j : ℂ) • y) e'

/-- The error is small up to the expanding observation disk at early times. -/
private theorem early_error (B : WeightedSpace (ℝ^2) H hη →L[ℂ] WeightedSpace (ℝ^2) H hη)
    {e : WeightedSpace (ℝ^2) H hη} {R a : ℝ} (ha : 0 ≤ a)
    (he : ‖e‖ ≤ Real.exp (-(η * R)) * a) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (i : ℕ) (hi : (‖B‖ + η) * i ≤ η * R) {x : ℝ^2} (hx : ‖x‖ ≤ i) :
    ‖evaluation hη x (z • (B ^ i) e)‖ ≤ a := by
  apply (norm_evaluation_le _ _ _).trans
  rw [norm_smul]
  have hb : ‖B‖ ≤ Real.exp ‖B‖ :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hh := (mul_le_of_le_one_left (norm_nonneg _) hz).trans (norm_iterate_le B i e)
  apply (mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) hb i) he (norm_nonneg _) (by positivity)))
    (Real.exp_pos _).le).trans
  rw [← Real.exp_natCast_mul, ← mul_assoc, ← Real.exp_add, mul_right_comm, ← Real.exp_add]
  exact mul_le_of_le_one_left ha (Real.exp_le_one_iff.mpr (by
    linarith [mul_le_mul_of_nonneg_left hx hη]))

/-- After many blocks even the error on a fixed enlargement of the cutoff
disk is small enough to sum over a linear number of radial comparisons. -/
private theorem late_error (B : WeightedSpace (ℝ^2) H hη →L[ℂ] WeightedSpace (ℝ^2) H hη)
    (j : ℕ) (b : ℝ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ∀ R a : ℝ, 0 ≤ a → ∀ e,
      ‖(B ^ k) e‖ ≤ (1 / 2 : ℝ) ^ n * (2 * ‖e‖) →
      ‖e‖ ≤ Real.exp (-(η * R)) * a → ∀ z : ℂ, ‖z‖ ≤ 1 →
      ∀ i ∈ ({k, k + j} : Set ℕ),
      (n : ℝ) * (‖z • (B ^ i) e‖ * Real.exp (η * (R + b))) ≤ p * a := by
  let C := 1 + ‖B‖ ^ j
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have ht := (tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_const (C * 2 * Real.exp (η * b))
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hp)] with n hn
  intro k R a ha e he he' z hz i hi
  have h₁ : ‖(B ^ i) e‖ ≤ C * ‖(B ^ k) e‖ := by
    rcases hi with rfl | hi
    · exact le_mul_of_one_le_left (norm_nonneg _) hC
    rw [show i = k + j from hi, add_comm, pow_add, mul_apply_eq_comp]
    exact (norm_iterate_le _ _ _).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  rw [norm_smul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_of_lt hn) ha)
  have h₂ := (mul_le_of_le_one_left (norm_nonneg _) hz).trans h₁
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (h₂.trans (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he' (by norm_num)) (by positivity))) (zero_le_one.trans hC)))
    (Real.exp_pos _).le) (Nat.cast_nonneg n)).trans_eq
  rw [mul_add η, Real.exp_add, Real.exp_neg]
  field_simp

private theorem cap_estimate (v e : WeightedSpace (ℝ^2) H hη) (x : ℝ^2) (R : ℝ)
    {G Y : ℝ} (hY : 0 ≤ Y)
    (hh : ‖evaluation hη x v‖ ≤ G + Y + ‖evaluation hη x e‖) :
    ‖cap hη R v x‖ ≤ Real.exp (η * min ‖x‖ R - η * ‖x‖) * G + Y +
      ‖e‖ * Real.exp (η * R) := by
  let a := Real.exp (η * min ‖x‖ R - η * ‖x‖)
  have ha : a ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hη))
  have he : a * Real.exp (η * ‖x‖) = Real.exp (η * min ‖x‖ R) := by
    unfold a
    rw [← Real.exp_add, sub_add_cancel]
  have hcap : ‖cap hη R v x‖ = a * ‖evaluation hη x v‖ := by
    rw [cap_apply, evaluation_apply, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← mul_assoc, he]
  rw [hcap]
  apply (mul_le_mul_of_nonneg_left hh (show 0 ≤ a from (Real.exp_pos _).le)).trans
  rw [mul_add, mul_add]
  apply add_le_add (add_le_add le_rfl (mul_le_of_le_one_left hY ha))
  apply (mul_le_mul_of_nonneg_left (norm_evaluation_le hη x e) (Real.exp_pos _).le).trans
  rw [mul_left_comm, he]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hη)) (norm_nonneg _)

/-- Convert a small last return on a disk, and a global bound outside it,
into a strict improvement of the capped norm. -/
private theorem cap_improvement {R L F a : ℝ} (ha : 0 ≤ a) (hL : 4 * F ≤ Real.exp (η * L))
    (v e : WeightedSpace (ℝ^2) H hη) (g : BUC (ℝ^2) (ComplexState H))
    (hg : ‖g‖ ≤ F * a) (hd : ∀ x : ℝ^2, ‖x‖ ≤ R + L → ‖g x‖ ≤ a / 4)
    (he : ‖e‖ * Real.exp (η * R) ≤ a / 8)
    (hv : ∀ x, ‖evaluation hη x v‖ ≤ ‖g x‖ + a / 8 + ‖evaluation hη x e‖) :
    ‖cap hη R v‖ ≤ a / 2 := by
  apply (BUC.norm_le (by positivity)).mpr
  intro x
  apply (cap_estimate hη v e x R (by positivity) (hv x)).trans
  suffices hh : Real.exp (η * min ‖x‖ R - η * ‖x‖) * ‖g x‖ ≤ a / 4 by linarith
  rcases le_total ‖x‖ (R + L) with hx | hx
  · exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (sub_nonpos.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) hη)))).trans (hd x hx)
  have hh : η * min ‖x‖ R - η * ‖x‖ ≤ -(η * L) := by
    linarith [mul_le_mul_of_nonneg_left (min_le_right ‖x‖ R) hη,
      mul_le_mul_of_nonneg_left hx hη]
  apply (mul_le_mul (Real.exp_le_exp.mpr hh) ((g.norm_apply_le x).trans hg)
    (norm_nonneg _) (Real.exp_pos _).le).trans
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  nlinarith

/-- Bounds for the final pair of returns. The forcing term contributes
linearly in the elapsed time, and only the time difference enters the defect. -/
private theorem last_returns {v u : WeightedSpace (ℝ^2) H hη} {z : ℂ} (hz : 1 ≤ ‖z‖)
    {Y : ℝ} (hu : ∀ x, ‖evaluation hη x u‖ ≤ Y)
    {k j n : ℕ} (hn : 1 ≤ (n : ℝ)) {c S L R q : ℝ} (hc : 0 ≤ c) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hR : R + L = c * n)
    (hv : ‖v‖ * Real.exp (η * S) ≤ q) (hY : (↑(k + j) : ℝ) * Y ≤ q)
    (hj : (n : ℝ) * (j * Y) ≤ q)
    (G : ℕ → BUC (ℝ^2) (ComplexState H)) (e : ℕ → WeightedSpace (ℝ^2) H hη)
    (hg : ∀ i ≤ k + j, ∀ x, G i x = z⁻¹ ^ (k + j - i) •
      (evaluation hη x v + (i : ℂ) • evaluation hη x u) - evaluation hη x (e i))
    (he : ∀ i ∈ ({k, k + j} : Set ℕ),
      (n : ℝ) * (‖e i‖ * Real.exp (η * (R + (L + S)))) ≤ q) :
    (∀ x : ℝ^2, ‖x‖ ≤ S → ‖G (k + j) x‖ ≤ 3 * q) ∧
    (∀ x : ℝ^2, ‖x‖ ≤ c * n + S → (n : ℝ) * ‖G k x - z⁻¹ ^ j • G (k + j) x‖ ≤ 3 * q) ∧
    ‖e (k + j)‖ * Real.exp (η * R) ≤ q ∧
    ∀ x, ‖evaluation hη x v‖ ≤ ‖G (k + j) x‖ + q + ‖evaluation hη x (e (k + j))‖ := by
  have he' (i : ℕ) (hi : i ∈ ({k, k + j} : Set ℕ)) (x : ℝ^2) (hx : ‖x‖ ≤ c * n + S) :
      (n : ℝ) * ‖evaluation hη x (e i)‖ ≤ q := by
    apply le_trans _ (he i hi)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (norm_evaluation_le _ _ _).trans
    rw [← add_assoc, hR]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hx hη)) (norm_nonneg _)
  have he₁ := he' k (by simp)
  have he₂ := he' (k + j) (by simp)
  have hlast (x : ℝ^2) : G (k + j) x = evaluation hη x v +
      ((k + j : ℕ) : ℂ) • evaluation hη x u - evaluation hη x (e (k + j)) := by
    rw [hg _ le_rfl, Nat.sub_self, pow_zero, one_smul]
  have h₁ (x : ℝ^2) : ‖((k + j : ℕ) : ℂ) • evaluation hη x u‖ ≤ q := by
    rw [norm_smul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (hu x) (Nat.cast_nonneg _)).trans hY
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, fun x ↦ ?_⟩
  · have hh := (le_mul_of_one_le_left (norm_nonneg _) hn).trans
      (he₂ x (hx.trans (le_add_of_nonneg_left (by positivity))))
    have hvx := (norm_evaluation_le hη x v).trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hη)) (norm_nonneg _)).trans hv)
    rw [hlast]
    apply (norm_sub_le _ _).trans
    exact (add_le_add ((norm_add_le _ _).trans (add_le_add hvx (h₁ x))) hh).trans_eq (by ring)
  · rw [hg k (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hlast]
    apply (mul_le_mul_of_nonneg_left (chain_difference hz _ _ _ _ k j) (Nat.cast_nonneg _)).trans
    rw [mul_add, mul_add]
    have hmid := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu x)
      (Nat.cast_nonneg j)) (Nat.cast_nonneg n)).trans hj
    exact (add_le_add (he₁ x hx) (add_le_add hmid (he₂ x hx))).trans_eq (by ring)
  · apply le_trans _ (he (k + j) (by simp))
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hn)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hη
    exact le_add_of_nonneg_right (by positivity)
  · rw [hlast, show evaluation hη x v + _ - evaluation hη x (e (k + j)) =
        evaluation hη x v - (evaluation hη x (e (k + j)) -
          ((k + j : ℕ) : ℂ) • evaluation hη x u) by abel]
    rw [add_assoc]
    apply (norm_le_norm_sub_add _ _).trans
    apply add_le_add le_rfl
    rw [norm_sub_rev]
    exact (norm_sub_le _ _).trans (add_le_add (h₁ x) le_rfl)

private theorem growing_disk {v u : WeightedSpace (ℝ^2) H hη} {z : ℂ} (hz : 1 ≤ ‖z‖)
    {Y : ℝ} (hY : 0 ≤ Y) (hu : ∀ x, ‖evaluation hη x u‖ ≤ Y)
    {R : ℝ} {N : ℕ} (hR : (N : ℝ) ≤ R) {a : ℝ} (ha : ‖cap hη R v‖ = a)
    (hy : N * Y ≤ a)
    (G : ℕ → BUC (ℝ^2) (ComplexState H)) (e : ℕ → WeightedSpace (ℝ^2) H hη)
    (hg : ∀ i ≤ N, ∀ x, G i x = z⁻¹ ^ (N - i) •
      (evaluation hη x v + (i : ℂ) • evaluation hη x u) - evaluation hη x (e i))
    (he : ∀ i ≤ N, ∀ x : ℝ^2, ‖x‖ ≤ i → ‖evaluation hη x (e i)‖ ≤ a) :
    ∀ i ≤ N, ∀ x : ℝ^2, ‖x‖ ≤ i → ‖G i x‖ ≤ 3 * a := by
  intro i hi x hx
  have hi' : (i : ℝ) ≤ N := Nat.cast_le.mpr hi
  have hvx : ‖evaluation hη x v‖ ≤ a := by
    rw [← cap_eq hη R v (hx.trans (hi'.trans hR))]
    exact ((cap hη R v).norm_apply_le x).trans_eq ha
  have hy' := (mul_le_mul_of_nonneg_left (hu x) (Nat.cast_nonneg i)).trans
    ((mul_le_mul_of_nonneg_right hi' hY).trans hy)
  rw [hg i hi]
  exact (chain_norm hz N i).trans
    ((add_le_add (add_le_add hvx hy') (he i hi x hx)).trans_eq (by ring))

private theorem observation_speed {η : ℝ} (hη : 0 < η) {A W : ℝ} (hA : 0 ≤ A) (hW : 1 ≤ W)
    (l : ℕ) :
    ∃ c > 0, ∀ L : ℝ, ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      let R := c * n - L
      W * n ≤ R ∧ (↑(l * n + j) : ℝ) ≤ R ∧
        ∀ i ≤ l * n + j, (A + η) * i ≤ η * R := by
  let V := max W ((A + η) * (l + 1) / η)
  have hV : 1 ≤ V := hW.trans (le_max_left _ _)
  have hV' : (A + η) * (l + 1) ≤ η * V := by
    rw [mul_comm η]
    exact (div_le_iff₀ hη).mp (le_max_right _ _)
  refine ⟨V + 1, by linarith, fun L j ↦ ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop L),
    eventually_ge_atTop j] with n hn hj
  have hr : V * n ≤ (V + 1) * n - L := by linarith
  have h₁ : (↑(l * n + j) : ℝ) ≤ (l + 1 : ℝ) * n := by
    push_cast
    linarith [show (j : ℝ) ≤ n from Nat.cast_le.mpr hj]
  have h₂ : (l + 1 : ℝ) ≤ V := by
    apply le_of_mul_le_mul_left _ hη
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity)).trans hV'
  refine ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)).trans hr,
    h₁.trans ((mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n)).trans hr), fun i hi ↦ ?_⟩
  apply (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hi).trans h₁) (by positivity : 0 ≤ A + η)).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hV' (Nat.cast_nonneg n)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hr hη.le

/-- Cap the inverse weight at radius R and normalize the orbit by the final
Floquet multiplier. A large capped norm would make the final data small in
the core relative to that norm. The disk comparison then makes them small
up to R + L. Beyond that radius the frozen weight supplies the missing
small factor. The resulting improvement of the capped norm is impossible. -/
private theorem mode_disk_bound (hcomp : h.HasLinearComparison hp hw)
    {η : ℝ} (hη : 0 < η) {l : ℕ} (hl : 0 < l)
    (he : h.ContractsOutside hp hw hη.le l (1 / 2 / 2))
    {u v : WeightedSpace (ℝ^2) H hη.le} {z : ℂ} (hz : 1 ≤ ‖z‖)
    (hu : h.weightedPeriodMap hp hw.smooth hη.le u = z • u)
    (hv : h.weightedPeriodMap hp hw.smooth hη.le v = z • (v + u))
    {Y : ℝ} (hY : 0 ≤ Y) (hy : ∀ x, ‖evaluation hη.le x u‖ ≤ Y) :
    ∃ p > 0, ∃ P ≥ 0, ∃ Q ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ^2, ‖x‖ ≤ n →
      p * ‖evaluation hη.le x v‖ ≤ P + Q * n * Y := by
  let B := h.weightedPeriodMap hp hw.smooth hη.le
  let A := h.periodMap hp hw.smooth
  obtain ⟨W, hW, htail⟩ := h.exists_tail_decay hη.le hp hw he
  obtain ⟨c, hc, hradius⟩ := observation_speed hη (norm_nonneg B) hW l
  obtain ⟨F, hF, hout⟩ := hcomp.exterior
  have hF' := zero_lt_one.trans_le hF
  let L := 4 * (F * 3) / η
  have hL : 0 < L := by unfold L; positivity
  have hL' : 4 * (F * 3) ≤ Real.exp (η * L) := by
    have hh : η * L = 4 * (F * 3) := mul_div_cancel₀ _ hη.ne'
    rw [hh]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  let ε := 1 / (4 * (F * 3))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨j, _, S, hS, τ, hτ, hdisk⟩ := hcomp.disk c hc ε hε
  let p := min (1 / 8) (τ / 4)
  have hp' : 0 < p := by unfold p; positivity
  let Q := (l : ℝ) + 1 + j
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨p, hp', ‖v‖ * Real.exp (η * S), by positivity, Q, hQ, ?_⟩
  filter_upwards [hdisk, hradius L j, late_error hη.le B j (L + S) hp',
    eventually_ge_atTop j, eventually_ge_atTop 1] with n hd hr herr hj hn
  let R := c * n - L
  let k := l * n
  let N := k + j
  let g := cap hη.le R v
  let a := ‖g‖
  have ha : 0 ≤ a := norm_nonneg _
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hkn : n ≤ k := Nat.le_mul_of_pos_left n hl
  have hR : (n : ℝ) ≤ R :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hW).trans hr.1
  suffices hh : p * a ≤ ‖v‖ * Real.exp (η * S) + Q * n * Y by
    intro x hx
    rw [← cap_eq hη.le R v (hx.trans hR)]
    exact (mul_le_mul_of_nonneg_left (g.norm_apply_le x) hp'.le).trans hh
  by_contra! hbig
  have ha' : 0 < a := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hbig) hp'.le
  have hq : p * a ≤ a / 8 := by
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_left (1 / 8) (τ / 4)) ha]
  have hτ' : 3 * (p * a) ≤ τ * (F * 3 * a) := by
    have hh : p ≤ τ / 4 := min_le_right _ _
    nlinarith only [mul_le_mul_of_nonneg_right hh ha,
      mul_le_mul_of_nonneg_right hF (show 0 ≤ τ * a by positivity), mul_nonneg hτ.le ha]
  have hY' : Q * n * Y ≤ p * a := (le_add_of_nonneg_left (by positivity)).trans hbig.le
  have hNY : (N : ℝ) * Y ≤ p * a := by
    apply le_trans _ hY'
    apply mul_le_mul_of_nonneg_right _ hY
    unfold N k Q
    push_cast
    linarith [show (j : ℝ) ≤ n from Nat.cast_le.mpr hj, mul_nonneg (Nat.cast_nonneg (α := ℝ) j)
      (Nat.cast_nonneg (α := ℝ) n)]
  let d := v - inclusion hη.le g
  let e (i : ℕ) := z⁻¹ ^ N • (B ^ i) d
  let G (i : ℕ) := (A ^ i) (z⁻¹ ^ N • g)
  have hd₀ : ‖d‖ ≤ Real.exp (-(η * R)) * a := cap_error hη.le R v
  have ht : ‖(B ^ k) d‖ ≤ (1 / 2 : ℝ) ^ n * (2 * ‖d‖) := by
    apply htail n R hr.1 d
    intro x hx
    unfold d
    rw [(evaluation hη.le x).map_sub, evaluation_inclusion, show g x = _ from cap_eq hη.le R v hx,
      sub_self]
  have hg (i : ℕ) (hi : i ≤ N) (x : ℝ^2) : G i x = z⁻¹ ^ (N - i) •
      (evaluation hη.le x v + (i : ℂ) • evaluation hη.le x u) - evaluation hη.le x (e i) :=
    h.chain_return hp hw hη.le hz hu hv g hi x
  have hinner := growing_disk hη.le hz hY hy hr.2.1 (show ‖cap hη.le R v‖ = a from rfl)
    (hNY.trans (hq.trans (by linarith))) G e hg
    (fun i hi x hx ↦ early_error hη.le B ha hd₀ (inv_pow_norm hz N) i (hr.2.2 i hi) hx)
  have hglobal (i : ℕ) (hi : i ≤ N) : ‖G i‖ ≤ F * 3 * a := by
    rw [mul_assoc]
    apply hout _ (by positivity) _ _ i (fun r hr ↦ hinner r (hr.trans hi))
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_pow_norm hz N)).trans
      (show a ≤ 3 * a by linarith)
  have hjY : (n : ℝ) * (j * Y) ≤ p * a := by
    rw [mul_left_comm, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (j : ℝ) ≤ Q from le_add_of_nonneg_left (by positivity))
      (Nat.cast_nonneg n)) hY).trans hY'
  have hv' : ‖v‖ * Real.exp (η * S) ≤ p * a :=
    (le_add_of_nonneg_right (by positivity)).trans hbig.le
  obtain ⟨hcore, hmatch, hsmall, hfinal⟩ :=
    last_returns hη.le hz hy hn' hc.le hS.le hL.le (show R + L = c * n from sub_add_cancel _ _)
      hv' hNY hjY G e hg (herr k R a ha d ht hd₀ _ (inv_pow_norm hz N))
  have hbound := hd k hkn (F * 3 * a) (by positivity) _ _ (inv_pow_norm hz j) hglobal
    (fun x hx ↦ (hcore x hx).trans hτ') (fun x hx ↦ (hmatch x hx).trans hτ')
  have hlocal (x : ℝ^2) (hx : ‖x‖ ≤ R + L) : ‖G N x‖ ≤ a / 4 := by
    rw [show R + L = c * n from sub_add_cancel _ _] at hx
    apply (hbound x hx).trans_eq
    unfold ε
    field_simp
  have hbad : a ≤ a / 2 := cap_improvement hη.le ha hL' v (e N) (G N) (hglobal N le_rfl)
    hlocal (hsmall.trans hq) (fun x ↦ (hfinal x).trans
      (add_le_add (add_le_add le_rfl hq) le_rfl))
  linarith

/-- The exponentially weighted space introduces no additional unstable or
neutral modes. First take zero forcing, then use the resulting bounded
eigenvector as the forcing of a generalized eigenvector. -/
theorem exterior_mode_growth (hcomp : h.HasLinearComparison hp hw)
    {η : ℝ} (hη : 0 < η) {l : ℕ} (hl : 0 < l)
    (he : h.ContractsOutside hp hw hη.le l (1 / 2 / 2)) : h.HasModeGrowth hp hw.smooth hη.le := by
  have bounded {z : ℂ} {v : WeightedSpace (ℝ^2) H hη.le}
      (hv : h.weightedPeriodMap hp hw.smooth hη.le v = z • v) (hz : 1 ≤ ‖z‖) :
      ∃ C, ∀ x, ‖evaluation hη.le x v‖ ≤ C := by
    obtain ⟨p, hp', P, _, Q, _, hd⟩ := h.mode_disk_bound hp hw hcomp hη hl he
      (u := 0) (v := v) hz (by rw [(h.weightedPeriodMap hp hw.smooth hη.le).map_zero, smul_zero])
      (by rwa [add_zero]) (Y := 0) le_rfl (fun x ↦ by rw [(evaluation hη.le x).map_zero, norm_zero])
    refine ⟨P / p, fun x ↦ ?_⟩
    obtain ⟨n, hn, hx⟩ := (hd.and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖))).exists
    rw [le_div_iff₀ hp', mul_comm]
    simpa only [mul_zero, add_zero] using hn x hx
  constructor
  · intro z v hv hz
    simpa only [pow_zero, mul_one] using bounded hv hz
  intro u v hu hv
  have hu' : h.weightedPeriodMap hp hw.smooth hη.le u = (1 : ℂ) • u := by rwa [one_smul]
  obtain ⟨Y, hy⟩ := bounded hu' (by simp)
  have hY := (norm_nonneg _).trans (hy 0)
  obtain ⟨p, hp', P, hP, Q, hQ, hd⟩ := h.mode_disk_bound hp hw hcomp hη hl he
    (v := v) (by simp) hu' (by rwa [one_smul]) hY hy
  obtain ⟨N, hN⟩ := eventually_atTop.1 hd
  refine ⟨(P + Q * (N + 1) * Y) / p, fun x ↦ ?_⟩
  let n := N + ⌈‖x‖⌉₊
  have hx : ‖x‖ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have hn : (n : ℝ) ≤ (N + 1 : ℝ) * (1 + ‖x‖) := by
    unfold n
    push_cast
    nlinarith [Nat.ceil_lt_add_one (norm_nonneg x),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (norm_nonneg x)]
  rw [pow_one, div_mul_eq_mul_div, le_div_iff₀ hp', mul_comm _ p]
  apply (hN n (Nat.le_add_right _ _) x hx).trans
  rw [add_mul]
  apply add_le_add (le_mul_of_one_le_right hP (le_add_of_nonneg_right (norm_nonneg _)))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hQ) hY).trans_eq (by ring)

end IsSmoothSpiral
end SpiralWave
