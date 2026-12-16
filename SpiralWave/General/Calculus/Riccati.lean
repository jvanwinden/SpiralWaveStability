/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Calculus.DifferentialBarrier

/-! # Upper bounds for global solutions of Riccati inequalities -/

public section

namespace SpiralWave
open Real Set

/-- A positive function on a half-line cannot satisfy `G² ≤ C G'`. -/
theorem not_global_riccati {G : ℝ → ℝ} {a C : ℝ} (hC : 0 < C)
    (hp : ∀ t ≥ a, 0 < G t) (hd : ∀ t ≥ a, DifferentiableAt ℝ G t)
    (h : ∀ t ≥ a, G t ^ 2 ≤ C * deriv G t) : False := by
  let f (t : ℝ) := C / G t + t
  have hf (t : ℝ) (ht : a ≤ t) : HasDerivAt f
      ((0 * G t - C * deriv G t) / G t ^ 2 + 1) t :=
    ((hasDerivAt_const t C).fun_div (hd t ht).hasDerivAt (hp t ht).ne').fun_add
      (hasDerivAt_id' t)
  have hm : AntitoneOn f (Ici a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun r hr ↦ (hf r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hf r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    have hr' := mem_Ici.mp (interior_subset hr)
    have hg := hp _ hr'
    rw [(hf r hr').deriv]
    field_simp
    linarith [h r hr']
  have hs : ∀ t ≥ a, t < f t := fun t ht ↦ lt_add_of_pos_left _ (div_pos hC (hp t ht))
  have ha := (hs a le_rfl).le
  exact (hm (show a ∈ Ici a from le_rfl) ha ha).not_gt (hs _ ha)

/-- The only global function on the line satisfying this Riccati inequality is zero. -/
theorem eq_zero_of_riccati {G : ℝ → ℝ} {C : ℝ} (hC : 0 < C) (hd : Differentiable ℝ G)
    (h : ∀ t, G t ^ 2 ≤ C * deriv G t) : G = 0 := by
  have hm : Monotone G := monotone_of_deriv_nonneg hd fun t ↦
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h t)) hC
  funext t
  rcases lt_trichotomy (G t) 0 with ht | ht | ht
  · have he (s : ℝ) : HasDerivAt (fun x ↦ -G (-x)) (deriv G (-s)) s := by
      simpa only [Function.comp_def, mul_neg, mul_one, neg_neg] using
        ((hd (-s)).hasDerivAt.comp (h := fun x ↦ -x) s (hasDerivAt_id' s).fun_neg).fun_neg
    refine (not_global_riccati (G := fun x ↦ -G (-x)) (a := -t) hC
      (fun s hs ↦ neg_pos.mpr ((hm (neg_le.mpr hs)).trans_lt ht))
      (fun s _ ↦ (he s).differentiableAt) ?_).elim
    intro s _
    rw [(he s).deriv, neg_sq]
    exact h _
  · exact ht
  exact (not_global_riccati hC (a := t) (fun s hs ↦ ht.trans_le (hm hs))
    (fun s _ ↦ hd s) (fun s _ ↦ h s)).elim

/-- Forcing by a squared exponential permits at most exponential growth. -/
theorem riccati_exponential_bound {G : ℝ → ℝ} {C k : ℝ} (hC : 1 ≤ C) (hk : 0 ≤ k)
    (hd : Differentiable ℝ G) (h : ∀ t, G t ^ 2 ≤ C * (deriv G t + (k * exp t) ^ 2))
    (t : ℝ) : G t ≤ 2 * C * (1 + k * exp t) := by
  let B (s : ℝ) := 2 * C * (1 + k * exp s)
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hstep (s : ℝ) (hs : B s ≤ G s) :
      G s ^ 2 ≤ 2 * C * deriv G s ∧ 2 * C * (k * exp s) < deriv G s := by
    let x := k * exp s
    have hx : 0 ≤ x := mul_nonneg hk (exp_pos s).le
    have hu : 2 * C * (1 + x) ≤ G s := hs
    have hv : 2 * C * x ^ 2 ≤ G s ^ 2 := by
      have he : 2 * C * x ≤ G s := by linarith only [hu, hc]
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he 2)
      rw [mul_pow (2 * C) x]
      exact mul_le_mul_of_nonneg_right (show 2 * C ≤ (2 * C) ^ 2 by nlinarith) (sq_nonneg _)
    have he : G s ^ 2 ≤ C * (deriv G s + x ^ 2) := h s
    have hw : G s ^ 2 ≤ 2 * C * deriv G s := by linarith only [hv, he]
    refine ⟨hw, ?_⟩
    change 2 * C * x < _
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * C by positivity)
    linarith only [hw, pow_le_pow_left₀ (by positivity) hu 2, sq_pos_of_pos hc,
      mul_nonneg (sq_nonneg C) hx, sq_nonneg (C * x)]
  by_contra! hgt
  have hpos (s : ℝ) (hs : t ≤ s) : B s < G s := by
    apply sub_pos.mp
    have hB (x : ℝ) : HasDerivAt B (2 * C * (k * exp x)) x :=
      (((hasDerivAt_exp x).const_mul k).const_add 1).const_mul (2 * C)
    refine positive_of_deriv_pos_at_zero (f := fun x ↦ G x - B x) hs (sub_pos.mpr hgt)
      (fun x _ ↦ ((hd x).hasDerivAt.fun_sub (hB x)).continuousAt.continuousWithinAt) ?_
    intro x _ he
    rw [((hd x).hasDerivAt.fun_sub (hB x)).deriv]
    exact sub_pos.mpr (hstep x (sub_eq_zero.mp he).ge).2
  exact not_global_riccati (G := G) (a := t) (show 0 < 2 * C by positivity)
    (fun s hs ↦ lt_trans (show 0 < B s by unfold B; positivity) (hpos s hs)) (fun s _ ↦ hd s)
    (fun s hs ↦ (hstep s (hpos s hs).le).1)

end SpiralWave
