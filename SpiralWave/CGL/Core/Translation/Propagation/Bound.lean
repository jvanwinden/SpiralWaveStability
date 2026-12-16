/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Limit.Normalization
public import SpiralWave.CGL.Core.Translation.Propagation.Scale

/-! # Propagation of the rescaled unrotated flux to infinity -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate
open Filter Set
open scoped Topology

variable {β K t : ℝ} {ν : ℂ} {F Φ : ℝ → ℝ} {X : ℝ → State} {side : Side}

def scaledFlux (X : ℝ → State) (t : ℝ) : ℝ := -(exp t ^ 2) * flux 1 (X t)

/-- The hypotheses used for propagation on the exterior. -/
structure ExteriorSolution (side : Side) (β K : ℝ) (F Φ : ℝ → ℝ) (ν : ℂ) (X : ℝ → State) : Prop
    extends SignedSolution side β K F Φ ν X where
  profile : IsRadialProfile β K F Φ
  positive : 0 < |β|
  small : |β| ≤ 1 / 10 ^ 40
  start : scaledFlux X 400 ≤ 101

theorem Branch.exterior {l : Filter ℝ} {k : ℝ → ℝ} {F Φ : ℝ → ℝ → ℝ}
    {ν : ℝ → ℂ} {X : ℝ → ℝ → State} (m : Branch l k F Φ side ν X)
    (h : ∀ᶠ β in 𝓝 0, IsRadialProfile β (k β) (F β) (Φ β)) (hl : l ≤ 𝓝[≠] 0) :
    ∀ᶠ β in l, ExteriorSolution side β (k β) (F β) (Φ β) (ν β) (X β) := by
  have he : ∀ᶠ β in 𝓝 (0 : ℝ), |β| < 1 / 10 ^ 40 :=
    continuous_abs.continuousAt.eventually_lt_const (by norm_num)
  have hc := (((flux_continuous 1).tendsto _).comp
    (local_pointwise m.convergence 400)).const_mul (-(exp 400 ^ 2))
  have hs := hc.eventually (gt_mem_nhds ((Vortex.direction_flux h.self_of_nhds side 400).trans_lt
    (by norm_num : (100 : ℝ) < 101)))
  filter_upwards [m.solutions, (h.and he).filter_mono (hl.trans nhdsWithin_le_nhds),
    small_parameters hl, hs] with β hm hp hb hs
  exact ⟨hm, hp.1, hb.1, hp.2.le, hs.le⟩

namespace ExteriorSolution
variable (m : ExteriorSolution side β K F Φ ν X)
include m

theorem small' : |β| ≤ 1 / 10 ^ 12 := by linarith only [m.small]

theorem wave : β * K ≠ 0 :=
  mul_ne_zero (abs_pos.mp m.positive) (m.profile.wavenumber_ne_zero (abs_pos.mp m.positive))

theorem nonnegative (ht : 400 ≤ t) : 0 ≤ scaledFlux X t :=
  mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) (m.signs.right _ (by linarith))

theorem scaled_deriv (t : ℝ) : HasDerivAt (scaledFlux X)
    (2 * scaledFlux X t - exp t ^ 2 * deriv (fun s ↦ flux 1 (X s)) t) t := by
  apply (((hasDerivAt_exp t).fun_pow 2).fun_neg.fun_mul
    (m.equation.flux_diff 1 t).hasDerivAt).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, scaledFlux]
  ring

theorem lower (ht : 400 ≤ t) :
    energy (exp t) (decayScale β K t) (X t) / 2 ≤ deriv (fun s ↦ flux 1 (X s)) t :=
  m.equation.right_energy m.profile m.positive m.small' m.nonneg (by linarith)

private theorem scaled_upper (ht : 400 ≤ t) :
    deriv (scaledFlux X) t ≤ 40 * errorScale β t * scaledFlux X t := by
  have hh : 200 ≤ t := by linarith
  have h₁ := m.equation.right_lower m.profile m.positive m.small' hh m.nonneg
  have he : -(2 * flux 1 (X t)) ≤ energy (exp t) (decayScale β K t) (X t) := by
    linarith only [flux_energy (exp t) (decayScale β K t) (X t), neg_le_abs (flux 1 (X t))]
  have hl := (mul_le_mul_of_nonneg_left he
    (show 0 ≤ 1 - 20 * errorScale β t by linarith [errorScale_small m.small' hh])).trans h₁
  rw [(m.scaled_deriv t).deriv, scaledFlux]
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (exp t))]

private theorem far_nonpos (ht : 400 ≤ t) (hu : cutoff β K 0 + 1 ≤ t) :
    deriv (scaledFlux X) t ≤ 0 := by
  have he := flux_sq 1 (X t) (decayScale_nonneg β K t)
  rw [norm_one, one_mul] at he
  have hf : -2 * flux 1 (X t) ≤ deriv (fun s ↦ flux 1 (X s)) t := by
    have hh := m.lower ht
    unfold energy at hh
    linarith only [he, hh, mul_le_mul_of_nonneg_right (far_decay m.wave hu) (abs_nonneg (flux 1 (X t))),
      neg_le_abs (flux 1 (X t)), mass_nonneg (X t).1,
      mul_nonneg (sq_nonneg (exp t)) (sq_nonneg ‖(X t).1.1‖)]
  rw [(m.scaled_deriv t).deriv, scaledFlux]
  linarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg (exp t))]

private theorem initial_bound (ht : 400 ≤ t) (hu : t ≤ cutoff β K 0 + 1) :
    scaledFlux X t ≤ 400 := by
  let g := fun s ↦ exp (40 * (integrated β t - integrated β s))
  have he : g t * scaledFlux X t - g 400 * scaledFlux X 400 ≤ (0 : ℝ) - 0 := by
    refine increment_le (f := fun s ↦ g s * scaledFlux X s) (g := fun _ ↦ 0) ht fun s hs ↦ ?_
    have hd := (((integrated_deriv β s).const_sub (integrated β t)).const_mul 40).exp
    refine ⟨_, _, hd.fun_mul (m.scaled_deriv s).differentiableAt.hasDerivAt, hasDerivAt_const _ _, ?_⟩
    linear_combination mul_le_mul_of_nonneg_left (m.scaled_upper hs.1)
      (exp_pos (40 * (integrated β t - integrated β s))).le
  have hg : g 400 ≤ 3 := by
    refine (exp_le_exp.mpr (show 40 * (integrated β t - integrated β 400) ≤ 1 from ?_)).trans
      (by linarith [exp_one_lt_d9])
    linarith only [integrated_lower (le_refl 400) β,
      integrated_upper m.profile m.positive m.small hu]
  rw [show g t = 1 by simp [g]] at he
  linarith only [he, mul_le_mul hg m.start (m.nonnegative le_rfl) (by norm_num)]

theorem bound (ht : 400 ≤ t) : scaledFlux X t ≤ 400 := by
  rcases le_total t (cutoff β K 0 + 1) with hu | hu
  · exact m.initial_bound ht hu
  let a := max 400 (cutoff β K 0 + 1)
  have ha : scaledFlux X a ≤ 400 := by
    unfold a
    rcases max_choice 400 (cutoff β K 0 + 1) with he | he <;> rw [he]
    · linarith only [m.start]
    exact m.initial_bound (le_max_left _ _ |>.trans he.le) le_rfl
  have hc : scaledFlux X t - scaledFlux X a ≤ (0 : ℝ) - 0 := by
    refine increment_le (f := scaledFlux X) (g := fun _ ↦ 0) (max_le ht hu) fun u hh ↦ ?_
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp hh.1
    exact ⟨_, _, (m.scaled_deriv u).differentiableAt.hasDerivAt, hasDerivAt_const _ _,
      m.far_nonpos h₁ h₂⟩
  linarith

theorem position (ht : 400 ≤ t) : exp t * ‖(X t).1‖ ≤ 200 := by
  have hh := (mass_lower (X t).1).trans
    (m.signs.right_bound m.equation m.profile m.positive m.small' m.nonneg (by linarith : 200 ≤ t))
  have he := m.bound ht
  unfold scaledFlux at he
  nlinarith only [he, mul_le_mul_of_nonneg_left hh (sq_nonneg (exp t)),
    mul_nonneg (exp_pos t).le (norm_nonneg (X t).1)]

end ExteriorSolution
end SpiralWave.CGL.Core.Translation
