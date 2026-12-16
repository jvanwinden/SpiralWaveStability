/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import Mathlib

/-! # Convergence of functions with uniform derivative bounds -/

public section

namespace SpiralWave
open Filter Real Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {f g : ι → ℝ → ℝ} {a b : ℝ → ℝ} {t C : ℝ}

private theorem distance_of_deriv_bound {f : ℝ → ℝ} (hd : Differentiable ℝ f)
    (hu : ∀ s ∈ Icc (t - 1) (t + 1), |deriv f s| ≤ C) {s : ℝ} (hs : |s - t| ≤ 1) :
    |f s - f t| ≤ C * |s - t| := by
  have he : s ∈ Icc (t - 1) (t + 1) := by
    constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2]
  have ht : t ∈ Icc (t - 1) (t + 1) := by constructor <;> linarith
  simpa only [Real.norm_eq_abs] using
    (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hd x)
      (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hu x hx) ht he

theorem tendsto_moving_of_deriv_bound (ht : Tendsto (fun i ↦ f i t) l (𝓝 (a t)))
    (hf : ∀ᶠ i in l, Differentiable ℝ (f i) ∧ ∀ s ∈ Icc (t - 1) (t + 1), |deriv (f i) s| ≤ C) :
    Tendsto (fun p ↦ f p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (a t)) := by
  have he : Tendsto (fun p : ι × ℝ ↦ C * |p.2 - t|) (l ×ˢ 𝓝 t) (𝓝 0) := by
    simpa using! (((tendsto_snd (f := l) (g := 𝓝 t)).sub_const t).abs.const_mul C)
  have hc : Tendsto (fun p ↦ f p.1 p.2 - f p.1 t) (l ×ˢ 𝓝 t) (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) ?_ he
    filter_upwards [tendsto_fst.eventually hf, tendsto_snd.eventually (Metric.ball_mem_nhds t
      zero_lt_one)] with p hp hs
    rw [Real.dist_eq] at hs
    exact distance_of_deriv_bound hp.1 hp.2 hs.le
  simpa using! hc.add (ht.comp tendsto_fst)

private theorem quotient_bound {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Differentiable ℝ g) (hu : ∀ s ∈ Icc (t - 1) (t + 1), |deriv g s| ≤ C)
    (hC : 0 ≤ C) {d : ℝ} (hp : 0 < d) (hs : d ≤ 1) :
    |g t - (f (t + d) - f t) / d| ≤ C * d := by
  obtain ⟨s, ht, he⟩ := exists_hasDerivAt_eq_slope f g (show t < t + d by linarith)
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
  have hl : |s - t| ≤ d := by rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2]
  rw [add_sub_cancel_left] at he
  rw [← he, abs_sub_comm]
  exact (distance_of_deriv_bound hg hu (hl.trans hs)).trans (mul_le_mul_of_nonneg_left hl hC)

/-- Pointwise convergence and a uniform local second derivative bound suffice for
convergence of the first derivatives, even when their evaluation points vary. -/
theorem tendsto_derivative_of_second_bound
    (h : ∀ x, Tendsto (fun i ↦ f i x) l (𝓝 (a x)))
    (ha : ∀ x, HasDerivAt a (b x) x) (hb : Differentiable ℝ b)
    (hC : 0 ≤ C) (hu : ∀ s ∈ Icc (t - 1) (t + 1), |deriv b s| ≤ C)
    (hf : ∀ᶠ i in l, (∀ s, HasDerivAt (f i) (g i s) s) ∧ Differentiable ℝ (g i) ∧
      ∀ s ∈ Icc (t - 1) (t + 1), |deriv (g i) s| ≤ C) :
    Tendsto (fun p ↦ g p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (b t)) := by
  refine tendsto_moving_of_deriv_bound (a := b) ?_ (hf.mono fun _ hi ↦ hi.2)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d, hp, hs, hd⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually
    ((gt_mem_nhds zero_lt_one : ∀ᶠ x : ℝ in 𝓝 0, x < 1).and
      ((continuous_const.mul continuous_id' : Continuous (fun x : ℝ ↦ C * x)).continuousAt.eventually_lt_const
        (by simpa using (by linarith : 0 < ε / 4) : C * 0 < ε / 4)))).exists
  have he := quotient_bound ha hb hu hC hp hs.le
  filter_upwards [hf, Metric.tendsto_nhds.mp (((h (t + d)).sub (h t)).div_const d) (ε / 2)
    (by linarith)] with i hi hi'
  have hv := quotient_bound hi.1 hi.2.1 hi.2.2 hC hp hs.le
  rw [Real.dist_eq] at hi' ⊢
  simp only [abs_lt] at hi' ⊢
  rw [abs_le] at he hv
  change C * d < ε / 4 at hd
  constructor <;> linarith

end SpiralWave
