/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.PDE.LocalizedHeat

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function InnerProductSpace Metric Set
open scoped ContDiff Laplacian Topology

private theorem norm_sub_of_interior_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {b C : ℝ} (hb : 0 ≤ b) (hc : ContinuousOn g (Icc 0 b))
    (hd : ∀ s ∈ Ioo 0 b, ∃ d, HasDerivAt g d s ∧ ‖d‖ ≤ C) :
    ‖g b - g 0‖ ≤ C * b := by
  rcases hb.eq_or_lt with rfl | hb
  · simp
  choose! d hd hb' using hd
  have he {x y : ℝ} (hx : x ∈ Ioo 0 b) (hy : y ∈ Ioo 0 b) :=
    (convex_Ioo (0 : ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hd s hs).hasDerivWithinAt) hb' hx hy
  have hg (x) (hx : x ∈ Icc 0 b) : Tendsto g (𝓝[Ioo 0 b] x) (𝓝 (g x)) :=
    (hc x hx).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have ht (x) (hx : x ∈ Icc 0 b) : (𝓝[Ioo 0 b] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hb.ne]; exact hx)
  have := ht 0 (left_mem_Icc.mpr hb.le)
  have hb₀ := ht b (right_mem_Icc.mpr hb.le)
  have tid (x : ℝ) : Tendsto (fun r : ℝ ↦ r) (𝓝[Ioo 0 b] x) (𝓝 x) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₀ (s) (hs : s ∈ Ioo 0 b) : ‖g s - g 0‖ ≤ C * ‖s - 0‖ :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (hg 0 (left_mem_Icc.mpr hb.le))).norm
      ((tendsto_const_nhds.sub (tid 0)).norm.const_mul C)
        (eventually_mem_nhdsWithin.mono fun _ hx ↦ he hx hs)
  simpa only [sub_zero, Real.norm_of_nonneg hb.le] using
    le_of_tendsto_of_tendsto ((hg b (right_mem_Icc.mpr hb.le)).sub tendsto_const_nhds).norm
      (((tid b).sub (tendsto_const_nhds (x := (0 : ℝ)))).norm.const_mul C)
      (eventually_mem_nhdsWithin.mono h₀)

private theorem cutoff_bound {b : ℝ^2 → ℝ} (hc : ContDiff ℝ 2 b) (hcomp : HasCompactSupport b) :
    ∃ P ≥ 0, ∀ y, ‖b y‖ ≤ P ∧ ‖fderiv ℝ b y‖ ≤ P ∧ ‖Δ b y‖ ≤ P := by
  obtain ⟨A, hA⟩ := hcomp.exists_bound_of_continuous hc.continuous
  have hd : ContDiff ℝ 1 (fderiv ℝ b) := hc.fderiv_right (by norm_num)
  have hs := hcomp.fderiv ℝ
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hd.continuous
  let w := BUC.ofCompact (hd.continuous_fderiv one_ne_zero) (hs.fderiv ℝ)
  let v := BUC.postcomp BUC.hessianTrace w
  refine ⟨max |A| (max B ‖v‖), le_max_of_le_left (abs_nonneg _), fun y ↦
    ⟨le_max_of_le_left ((hA y).trans (le_abs_self _)),
      le_max_of_le_right (le_max_of_le_left (hB y)), le_max_of_le_right (le_max_of_le_right ?_)⟩⟩
  rw [← BUC.hessianTrace_fderiv]
  exact v.norm_apply_le y

private theorem exists_uniform_cutoff :
    ∃ P ≥ 0, ∀ x : ℝ^2, ∃ χ : ℝ^2 → ℝ, ContDiff ℝ 2 χ ∧ χ x = 1 ∧
      tsupport χ ⊆ closedBall x 2 ∧
      ∀ y, ‖χ y‖ ≤ P ∧ ‖fderiv ℝ χ y‖ ≤ P ∧ ‖Δ χ y‖ ≤ P := by
  let b : ContDiffBump (0 : ℝ^2) := ⟨1, 2, by norm_num, by norm_num⟩
  have hc : ContDiff ℝ 2 b := b.contDiff
  obtain ⟨P, hP, hb⟩ := cutoff_bound hc b.hasCompactSupport
  refine ⟨P, hP, fun x ↦ ?_⟩
  let χ (y : ℝ^2) := b (y - x)
  refine ⟨χ, hc.comp (contDiff_id.sub contDiff_const), ?_, ?_, fun y ↦ ?_⟩
  · unfold χ
    rw [sub_self]
    exact b.eventuallyEq_one.eq_of_nhds
  · apply closure_minimal _ isClosed_closedBall
    intro y hy
    by_contra hn
    rw [mem_closedBall, not_le, dist_eq_norm] at hn
    exact hy (b.zero_of_le_dist (by rw [dist_zero_right]; exact hn.le))
  · have he : fderiv ℝ χ = fun z ↦ fderiv ℝ b (z - x) := funext fun _ ↦ fderiv_comp_sub x
    rw [← BUC.hessianTrace_fderiv, he, fderiv_comp_sub]
    have hh := hb (y - x)
    rwa [← BUC.hessianTrace_fderiv] at hh

namespace IsSmoothParabolic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} (h : IsSmoothParabolic f D)

include h in
private theorem local_comparison :
    ∃ A ≥ 0, ∃ C ≥ 0, ∀ {T : ℝ} {u F : ℝ → ℝ^2 → H},
      ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ) →
      ContDiffOn ℝ 1 (uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ s ∈ Ioc 0 T, ContDiff ℝ 2 (u s)) →
      (∀ s ∈ Ioc 0 T, ∀ x, HasDerivAt (fun q ↦ u q x) (D (Δ (u s) x) + F s x) s) →
      ∀ {a t : ℝ}, 0 ≤ a → a ≤ t → t ≤ T → t - a ≤ 1 → ∀ x, ∀ B ≥ 0, ∀ M ≥ 0,
      (∀ y ∈ closedBall x 2, ‖u a y‖ ≤ B) →
      (∀ s ∈ Ioo a t, ∀ y ∈ closedBall x 2, ‖u s y‖ ≤ M ∧ ‖F s y‖ ≤ M) →
      ‖u t x‖ ≤ A * B + C * M * Real.sqrt (t - a) := by
  obtain ⟨P, hP, hcut⟩ := exists_uniform_cutoff
  let A : ℝ := h.diffusionSemigroup.bound * P
  let N := ‖D.toContinuousLinearMap‖
  let C := 2 * h.diffusionSemigroup.bound * (P + P * N) + 8 * h.diffusionGradientBound * P * N
  have := h.diffusionGradientBound_nonneg
  refine ⟨A, by unfold A; positivity, C, by unfold C N; positivity, ?_⟩
  intro T u F hc hd hx ht a t ha hat htT hsmall x B hB M hM hi hm
  obtain ⟨χ, hχ, hχx, hK, hb⟩ := hcut x
  have hs : HasCompactSupport χ := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport χ) hK
  let w (s : ℝ) (y : ℝ^2) := χ y • u s y
  have hz (s : ℝ) (y : ℝ^2) (hy : y ∉ tsupport χ) : w s y = 0 := by
    unfold w
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hw : ContDiffOn ℝ 1 (uncurry w) (Ioi 0 ×ˢ univ) :=
    (((hχ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp contDiff_snd).contDiffOn).smul hd
  obtain ⟨U, hU, he⟩ := BUC.exists_compact_path (u := w) isCompact_Icc
    ((hχ.continuous.comp continuous_snd).continuousOn.smul hc) hs (fun s _ ↦ hz s)
  let b := Real.sqrt (t - a)
  have hb₀ : 0 ≤ b := Real.sqrt_nonneg _
  have hb₂ : b ^ 2 = t - a := Real.sq_sqrt (sub_nonneg.mpr hat)
  let G (r : ℝ) := h.diffusionHeat (r ^ 2) (U (t - r ^ 2))
  have hg : ContinuousOn G (Icc 0 b) := by
    have hm : MapsTo (fun r : ℝ ↦ t - r ^ 2) (Icc 0 b) (Icc 0 T) := by
      intro r hr
      exact ⟨by dsimp; nlinarith [hr.1, hr.2], by dsimp; nlinarith [sq_nonneg r]⟩
    have hp : ContinuousOn (fun r : ℝ ↦ (r ^ 2, U (t - r ^ 2))) (Icc 0 b) :=
      (continuous_id.pow 2).continuousOn.prodMk
        (hU.comp (continuous_const.sub (continuous_id.pow 2)).continuousOn hm)
    simpa only [Function.comp_def, G] using! h.diffusionSemigroup.jointContinuous.comp_continuousOn hp
  have hg' (r) (hr : r ∈ Ioo 0 b) : ∃ d, HasDerivAt G d r ∧ ‖d‖ ≤ C * M := by
    let s := t - r ^ 2
    have hs' : s ∈ Ioo a t := ⟨by unfold s; nlinarith [hr.1, hr.2],
      sub_lt_self _ (sq_pos_of_pos hr.1)⟩
    have hst : s ∈ Ioo 0 T := ⟨ha.trans_lt hs'.1, hs'.2.trans_le htT⟩
    have hsu := Ioo_subset_Ioc_self hst
    obtain ⟨V, hV, hV'⟩ := BUC.hasDerivAt_of_compact_support he hw hs hz hst
    have hu : (U (t - r ^ 2) : ℝ^2 → H) = w s := funext (he s (Ioo_subset_Icc_self hst))
    obtain ⟨L, hL, hder⟩ := h.reverse_heat_deriv (t := t) (r := r) (U := U) hr.1 hV
      (by rw [hu]; exact hχ.smul (hx s hsu)) (by rw [hu]; exact hs.smul_right)
    refine ⟨_, hder, h.localized_residual_bound hχ hs hP hb (hx s hsu) hM
      (F := F s) (fun y hy ↦ hm s hs' y (hK hy)) ?_ ?_ hr.1 (by nlinarith [hr.1, hr.2])⟩
    · exact fun y ↦ (hV' y).unique ((ht s hsu y).const_smul (χ y))
    · intro y
      rw [hL, hu]
  have hdiff := norm_sub_of_interior_bound hb₀ hg hg'
  have hinit : ‖U a‖ ≤ P * B := by
    apply (BUC.norm_le (by positivity)).mpr
    intro y
    rw [he a ⟨ha, hat.trans htT⟩]
    by_cases hy : y ∈ tsupport χ
    · unfold w
      rw [norm_smul]
      exact mul_le_mul (hb y).1 (hi _ (hK hy)) (norm_nonneg _) hP
    rw [hz a y hy, norm_zero]
    positivity
  have hstart : ‖G b‖ ≤ A * B := by
    unfold G
    rw [hb₂, sub_sub_cancel]
    exact (h.diffusionSemigroup.norm_bound _ _).trans (by unfold A; rw [mul_assoc]; gcongr)
  have hend : G 0 x = u t x := by
    simp [G, he t ⟨ha.trans hat, htT⟩, w, hχx]
  rw [← hend]
  apply ((G 0).norm_apply_le x).trans
  rw [norm_sub_rev] at hdiff
  exact (norm_le_norm_sub_add _ (G b)).trans (by rw [add_comm]; exact add_le_add hstart hdiff)

/-- Absorb the contribution from the current time interval, then iterate. -/
private theorem iterate_comparison {A B δ M T : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hδ : 0 < δ) {p : ℝ → ℝ^2 → ℝ} (hp : ∀ s y, 0 ≤ p s y)
    (hi : ∀ y, p 0 y ≤ B) (hm : ∀ s ∈ Icc 0 T, ∀ y, p s y ≤ M)
    (step : ∀ {a t}, 0 ≤ a → a ≤ t → t ≤ T → t - a ≤ δ →
      ∀ S ≥ 0, ∀ N ≥ 0, (∀ y, p a y ≤ S) → (∀ s ∈ Ioo a t, ∀ y, p s y ≤ N) →
      ∀ x, p t x ≤ A * S + (N + B) / 2) (n : ℕ) :
    ∀ t ∈ Icc 0 T, t ≤ n * δ → ∀ x, p t x ≤ (2 * A + 2) ^ n * B := by
  induction n with
  | zero =>
    intro t ht hn x
    have := ht.1.antisymm (by simpa using hn)
    simpa [← this] using hi x
  | succ n ih =>
    intro t ht hn x
    rw [Nat.cast_succ, add_mul, one_mul] at hn
    let a := max 0 (t - δ)
    have ha : 0 ≤ a := le_max_left _ _
    have hat : a ≤ t := max_le ht.1 (sub_le_self _ hδ.le)
    have hna : a ≤ n * δ := max_le (by positivity) (by linarith)
    have hta : t - a ≤ δ := by linarith [show t - δ ≤ a from le_max_right _ _]
    let S := (2 * A + 2) ^ n * B
    have hS : B ≤ S := le_mul_of_one_le_left hB (one_le_pow₀ (by linarith))
    let E := {b | ∃ s ∈ Icc a t, ∃ y, p s y = b}
    have hne : E.Nonempty := ⟨_, a, left_mem_Icc.mpr hat, x, rfl⟩
    have hbd : BddAbove E := by
      refine ⟨M, ?_⟩
      rintro _ ⟨s, hs, y, rfl⟩
      exact hm s ⟨ha.trans hs.1, hs.2.trans ht.2⟩ y
    have he (s) (hs : s ∈ Icc a t) (y) : p s y ≤ sSup E :=
      le_csSup hbd ⟨s, hs, y, rfl⟩
    have hN := (hp t x).trans (he t (right_mem_Icc.mpr hat) x)
    have hu : sSup E ≤ A * S + (sSup E + B) / 2 := by
      apply csSup_le hne
      rintro _ ⟨s, hs, y, rfl⟩
      exact step ha hs.1 (hs.2.trans ht.2) (by linarith [hs.2]) S
        (hB.trans hS) _ hN (ih a ⟨ha, hat.trans ht.2⟩ hna)
        (fun r hr ↦ he r ⟨hr.1.le, hr.2.le.trans hs.2⟩) y
    apply (he t (right_mem_Icc.mpr hat) x).trans
    rw [pow_succ', mul_assoc]
    change sSup E ≤ (2 * A + 2) * S
    linarith

private theorem exists_step (q : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ q * Real.sqrt δ ≤ 1 / 2 := by
  have hc : Continuous (fun r ↦ q * Real.sqrt r) := continuous_const.mul Real.continuous_sqrt
  have he := hc.continuousWithinAt (x := 0) (s := Ioi 0)
  have he' : ∀ᶠ r in 𝓝[>] (0 : ℝ), q * Real.sqrt r < 1 / 2 :=
    he.eventually (gt_mem_nhds (by norm_num))
  exact (eventually_mem_nhdsWithin.and ((eventually_le_nhds (by norm_num : (0 : ℝ) < 1)
    |>.filter_mono nhdsWithin_le_nhds).and he')).exists.imp fun _ hr ↦
      ⟨hr.1, hr.2.1, hr.2.2.le⟩

include h in
/-- Uniform local control from exponential growth bounds, with no spatial growth
assumption on derivatives of the solution. -/
theorem exists_exponential_comparison_bound (T : ℝ) {η L : ℝ}
    (hη : 0 ≤ η) (hL : 0 ≤ L) (R : ℝ) :
    ∃ C ≥ 0, ∀ u F : ℝ → ℝ^2 → H, ∀ M ≥ 0, ∀ B ≥ 0,
    ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ) →
    ContDiffOn ℝ 1 (uncurry u) (Ioi 0 ×ˢ univ) →
    (∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (u t)) →
    (∀ t ∈ Ioc 0 T, ∀ x, HasDerivAt (fun s ↦ u s x) (D (Δ (u t) x) + F t x) t) →
    (∀ x, ‖u 0 x‖ ≤ B * Real.exp (η * ‖x‖)) →
    (∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ M * Real.exp (η * ‖x‖)) →
    (∀ t ∈ Ioc 0 T, ∀ x, ‖F t x‖ ≤ L * ‖u t x‖ + B * Real.exp (η * ‖x‖)) →
    ∀ t ∈ Icc 0 T, ∀ x, ‖x‖ ≤ R → ‖u t x‖ ≤ C * B := by
  obtain ⟨A, hA, C, hC, hloc⟩ := h.local_comparison
  let E := Real.exp (η * 2)
  have hE : 0 < E := Real.exp_pos _
  let q := C * (1 + L) * E
  obtain ⟨δ, hδ, hδ', hq⟩ := exists_step q
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  refine ⟨(2 * (A * E) + 2) ^ n * Real.exp (η * R), by positivity, ?_⟩
  intro u F M _ B hB hc hd hx ht hi hm hf t htm x hxR
  let W (y : ℝ^2) := Real.exp (η * ‖y‖)
  have hw (y) : 0 < W y := Real.exp_pos _
  let p (s : ℝ) (y : ℝ^2) := ‖u s y‖ / W y
  have hp (s y) : 0 ≤ p s y := div_nonneg (norm_nonneg _) (hw y).le
  have hpi (y) : p 0 y ≤ B := (div_le_iff₀ (hw y)).mpr (hi y)
  have hpm (s) (hs : s ∈ Icc 0 T) (y) : p s y ≤ M := (div_le_iff₀ (hw y)).mpr (hm s hs y)
  have hb : p t x ≤ (2 * (A * E) + 2) ^ n * B := by
    refine iterate_comparison (mul_nonneg hA hE.le) hB hδ hp hpi hpm ?_ n t htm
      (htm.2.trans ((div_lt_iff₀ hδ).mp hn).le) x
    intro a b ha hab hbt hba S hS N hN h₀ h₁ z
    have hwz := hw z
    have hlocW (y) (hy : y ∈ closedBall z 2) : W y ≤ E * W z := by
      rw [mem_closedBall, dist_eq_norm] at hy
      unfold W E
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((norm_le_norm_sub_add y z).trans (add_le_add_left hy _)) hη)
    apply (div_le_iff₀ hwz).mpr
    apply (hloc hc hd hx ht ha hab hbt (hba.trans hδ') z
      (S * (E * W z)) (by positivity) ((1 + L) * (N + B) * (E * W z)) (by positivity) ?_ ?_).trans
    · have hsmall : q * Real.sqrt (b - a) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hba) (by unfold q; positivity)).trans hq
      calc
        _ = (A * E * S + q * Real.sqrt (b - a) * (N + B)) * W z := by unfold q; ring
        _ ≤ (A * E * S + 1 / 2 * (N + B)) * W z := by gcongr
        _ = _ := by ring
    · intro y hy
      exact ((div_le_iff₀ (hw y)).mp (h₀ y)).trans (mul_le_mul_of_nonneg_left (hlocW _ hy) hS)
    · intro r hr y hy
      have hy' := hlocW y hy
      have hu := ((div_le_iff₀ (hw y)).mp (h₁ r hr y)).trans (mul_le_mul_of_nonneg_left hy' hN)
      constructor
      · exact hu.trans (mul_le_mul_of_nonneg_right
          (by nlinarith : N ≤ (1 + L) * (N + B)) (by positivity))
      · apply (hf r ⟨ha.trans_lt hr.1, hr.2.le.trans hbt⟩ y).trans
        calc
          _ ≤ L * (N * (E * W z)) + B * (E * W z) :=
            add_le_add (mul_le_mul_of_nonneg_left hu hL) (mul_le_mul_of_nonneg_left hy' hB)
          _ = (L * N + B) * (E * W z) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hwR : W x ≤ Real.exp (η * R) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxR hη)
  exact ((div_le_iff₀ (hw x)).mp hb).trans (by rw [mul_right_comm]; gcongr)

end IsSmoothParabolic
end SpiralWave
