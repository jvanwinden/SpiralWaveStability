/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Foundations.Complexification

@[expose] public noncomputable section

namespace SpiralWave
open Filter Set
open scoped ContDiff Topology

section
/-! Selection of radii for testing inverse-radius decay. A truncated radius
gives nearby control without continuity of the error function. -/
open Topology

variable {α : Type*} {d : ℝ → α → ℝ} {M : ℝ}

theorem exists_radius_of_large_product (hd : ∀ r a, 0 ≤ d r a) (hb : ∀ r a, d r a ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {R : ℝ} (hR : 0 ≤ R) {b : α} (hbig : 2 * T < R * d R b) :
    ∃ r > 0, ∃ a : α, 0 < d r a ∧ T < r * d r a ∧ ∀ s ≥ r / 2, ∀ c, d s c ≤ 4 * d r a := by
  let S := {v : ℝ | ∃ r ≥ 0, ∃ a, v = min r R * d r a}
  have hmem : R * d R b ∈ S := ⟨R, hR, b, by rw [min_self]⟩
  have hbu : BddAbove S := by
    refine ⟨R * M, ?_⟩
    rintro _ ⟨r, hr, a, rfl⟩
    exact mul_le_mul (min_le_right _ _) (hb _ _) (hd _ _) hR
  have hs : 2 * T < sSup S := hbig.trans_le (le_csSup hbu hmem)
  obtain ⟨v, ⟨r, hr, a, hv⟩, hhigh⟩ := exists_lt_of_lt_csSup
    (show S.Nonempty from ⟨_, hmem⟩) (show sSup S / 2 < sSup S by linarith)
  rw [hv] at hhigh
  have hpos : 0 < min r R * d r a := by linarith
  have hmin := pos_of_mul_pos_left hpos (hd _ _)
  have hr' := hmin.trans_le (min_le_left r R)
  have ha := pos_of_mul_pos_right hpos hmin.le
  refine ⟨r, hr', a, ha, lt_of_lt_of_le (by linarith : T < min r R * d r a)
    (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le), fun s hs' c ↦ ?_⟩
  have hcmp : min r R / 2 ≤ min s R := le_min
    ((div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans hs')
    (by linarith [min_le_right r R])
  have htop : min s R * d s c ≤ sSup S := le_csSup hbu ⟨s, by linarith, c, rfl⟩
  have hlow := mul_le_mul_of_nonneg_right hcmp (hd s c)
  apply le_of_mul_le_mul_left _ hmin
  linarith

theorem exists_radial_selection (hd : ∀ r a, 0 ≤ d r a) (hb : ∀ r a, d r a ≤ M)
    (hbad : ¬∃ C ≥ 0, ∀ r ≥ 0, ∀ a, r * d r a ≤ C) :
    ∃ (r : ℕ → ℝ) (a : ℕ → α), Tendsto r atTop atTop ∧
      Tendsto (fun i ↦ r i * d (r i) (a i)) atTop atTop ∧
      (∀ i, 0 < r i) ∧ (∀ i, 0 < d (r i) (a i)) ∧
      ∀ i, ∀ s ≥ r i / 2, ∀ c, d s c ≤ 4 * d (r i) (a i) := by
  push Not at hbad
  have hex (i : ℕ) : ∃ r > 0, ∃ a : α, 0 < d r a ∧ (i : ℝ) < r * d r a ∧
      ∀ s ≥ r / 2, ∀ c, d s c ≤ 4 * d r a := by
    obtain ⟨R, hR, b, hbig⟩ := hbad (2 * i) (by positivity)
    exact exists_radius_of_large_product hd hb (Nat.cast_nonneg i) hR hbig
  choose r hr a ha hh hctrl using hex
  have ht : Tendsto (fun i ↦ r i * d (r i) (a i)) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ (hh i).le) tendsto_natCast_atTop_atTop
  refine ⟨r, a, ?_, ht, hr, ha, hctrl⟩
  have hp := (ha 0).trans_le (hb _ _)
  exact (tendsto_atTop_mono (fun i ↦ mul_le_mul_of_nonneg_left (hb _ _) (hr i).le)
    ht).atTop_of_mul_const₀ hp
end

/-! Interpolating a first derivative from bounds on a ball. -/

section
open Metric

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
variable [NormedSpace ℝ F]

theorem norm_fderiv_le_of_local_bounds {f : V → F} (hf : ContDiff ℝ ∞ f) {x : V}
    {δ A B : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h₀ : ∀ y ∈ closedBall x 1, ‖f y‖ ≤ A)
    (h₂ : ∀ y ∈ closedBall x 1, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B) :
    ‖fderiv ℝ f x‖ ≤ 2 * A / δ + B * δ := by
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hc := closedBall_subset_closedBall (x := x) hd'
  have hx : x ∈ closedBall x δ := mem_closedBall_self hd.le
  have hdiff (y : V) (hy : y ∈ closedBall x δ) : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * δ :=
    ((convex_closedBall x δ).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hf'.differentiable (by simp) z) (fun z hz ↦ h₂ z (hc hz)) hx hy).trans
      (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hy) hb)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv ↦ ?_
  let y := x + δ • v
  have he : y - x = δ • v := add_sub_cancel_left _ _
  have hn : ‖y - x‖ = δ := by rw [he, norm_smul, hv, mul_one, Real.norm_of_nonneg hd.le]
  have hy : y ∈ closedBall x δ := by rw [mem_closedBall, dist_eq_norm, hn]
  have ht := (convex_closedBall x δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ hf.differentiable (by simp) z) hdiff hx hy
  rw [hn] at ht
  apply (mul_le_mul_iff_right₀ hd).mp
  calc
    _ = ‖fderiv ℝ f x (y - x)‖ := by rw [he, map_smul, norm_smul, Real.norm_of_nonneg hd.le]
    _ ≤ ‖f y - f x‖ + ‖f y - f x - fderiv ℝ f x (y - x)‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (f y - f x) (f y - f x - fderiv ℝ f x (y - x))
    _ ≤ (A + A) + B * δ * δ :=
      add_le_add ((norm_sub_le _ _).trans (add_le_add (h₀ _ (hc hy)) (h₀ _ (hc hx)))) ht
    _ = _ := by field_simp; ring
end

/-! Strong continuity and uniform convergence from a dense set of test vectors. -/

section
open Topology

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {A : X → E →L[𝕜] F} {s : Set X} {M : ℝ}

theorem tendstoUniformlyOn_apply_of_opNorm_le (hA : ∀ x ∈ s, ‖A x‖ ≤ M)
    {u : ℕ → E} {v : E} (hu : Tendsto u atTop (𝓝 v)) :
    TendstoUniformlyOn (fun j x ↦ A x (u j)) (fun x ↦ A x v) atTop s := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have ht : Tendsto (fun j ↦ M * ‖v - u j‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul
      ((tendsto_const_nhds (x := v)).sub hu).norm
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with j hj
  intro x hx
  rw [dist_eq_norm, ← map_sub]
  exact lt_of_le_of_lt ((A x).le_of_opNorm_le (hA x hx) _) hj
end

/-! A limiting derivative controls affine increments uniformly on a tail. -/
theorem affine_increment_bound_of_tendsto_deriv {Φ : ℝ → ℝ} {K : ℝ}
    (hΦ : Differentiable ℝ Φ) (hlim : Tendsto (deriv Φ) atTop (𝓝 K))
    {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ r ≥ R, ∀ s ≥ R, |Φ r - Φ s - K * (r - s)| ≤ ε * |r - s| := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) ε hε)
  have hd (x : ℝ) : HasDerivAt (fun z ↦ Φ z - K * z) (deriv Φ x - K) x := by
    simpa only [mul_one, Pi.sub_apply, id_eq] using! (hΦ x).hasDerivAt.sub ((hasDerivAt_id x).const_mul K)
  refine ⟨R, fun r hr s hs ↦ ?_⟩
  have hh := (convex_Ici R).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hd x).differentiableAt)
    (fun x hx ↦ by simpa only [(hd x).deriv, ← dist_eq_norm] using (hR x hx).le) hs hr
  have he : (Φ r - K * r) - (Φ s - K * s) = Φ r - Φ s - K * (r - s) := by ring
  simpa only [he, Real.norm_eq_abs] using hh

/-- Subdivide the segment into unit steps. This applies both to radial
phase increments on a half-line and to changes of the phase rate on a ball. -/
theorem norm_sub_le_of_unit_increment {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {u : E → F} {C : ℝ} {s : Set E}
    (hs : Convex ℝ s) (hC : 0 ≤ C)
    (hu : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ 1 → ‖u x - u y‖ ≤ C)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) : ‖u x - u y‖ ≤ C * (1 + ‖x - y‖) := by
  let n := ⌊dist x y⌋₊ + 1
  have hn : 0 < (n : ℝ) := by positivity
  let z (i : ℕ) := AffineMap.lineMap x y ((i : ℝ) / n)
  have hz (i : ℕ) (hi : i ≤ n) : z i ∈ s :=
    hs.lineMap_mem hx hy ⟨by positivity, (div_le_one hn).mpr (Nat.cast_le.mpr hi)⟩
  have hstep (i : ℕ) (hi : i ∈ Finset.range n) : dist (u (z i)) (u (z (i + 1))) ≤ C := by
    have hi' := Finset.mem_range.mp hi
    rw [dist_eq_norm]
    apply hu _ (hz _ hi'.le) _ (hz _ hi')
    unfold z
    rw [← dist_eq_norm, dist_lineMap_lineMap, Real.dist_eq, Nat.cast_succ i, ← sub_div,
      sub_add_cancel_left, abs_div, abs_neg, abs_one, abs_of_pos hn, one_div, inv_mul_le_iff₀ hn,
      mul_one]
    simpa [n] using (Nat.lt_floor_add_one (dist x y)).le
  have hb := (dist_le_range_sum_dist (fun i ↦ u (z i)) n).trans (Finset.sum_le_sum hstep)
  simp only [z, Nat.cast_zero, zero_div, AffineMap.lineMap_apply_zero, div_self hn.ne',
    AffineMap.lineMap_apply_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hb
  rw [← dist_eq_norm, ← dist_eq_norm, mul_comm C]
  exact hb.trans (mul_le_mul_of_nonneg_right (by
    rw [show (n : ℝ) = _ from Nat.cast_succ _, add_comm]
    exact add_le_add le_rfl (Nat.floor_le dist_nonneg)) hC)
end SpiralWave
