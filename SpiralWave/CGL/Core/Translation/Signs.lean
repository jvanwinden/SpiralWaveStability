/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Endpoints

/-! # The endpoint signs and the uniform bound on spectral shifts -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate
open Filter Set
open scoped Topology

/-- These signs persist under local convergence of the states and coefficients. -/
structure Signs (side : Side) (β : ℝ) (F : ℝ → ℝ) (X : ℝ → State) : Prop where
  left : ∀ t ≤ -50, 0 ≤ leftFlux (interior side β F X) t
  right : ∀ t ≥ 200, flux 1 (X t) ≤ 0

variable {β K t : ℝ} {F Φ : ℝ → ℝ} {side : Side} {X : ℝ → State} {ν : ℂ}

private theorem shear_zero (side : Side) (β : ℝ) : shear side β 0 = 0 := by
  cases side <;> simp [shear]

namespace Solution
variable (m : Solution side β K F Φ ν X 0) (h : IsRadialProfile β K F Φ)
  (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 12) (hν : 0 ≤ ν.re) (hx : Admissible X)
include m h hs hν

theorem left_energy (ht : t ≤ -50) :
    let Y := interior side β F X
    mass (Y t).2 / 4 + exp t ^ 2 * mass (Y t).1 ≤ deriv (leftFlux Y) t := by
  simpa only [Pi.zero_apply, shear_zero, herm, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
    Complex.zero_re] using m.left_lower h (by linarith) hν ht

theorem left_mono : MonotoneOn (leftFlux (interior side β F X)) (Iic (-50)) := by
  have hd := m.left_diff h
  refine monotoneOn_of_deriv_nonneg (convex_Iic _) hd.continuous.continuousOn hd.differentiableOn
    (fun t ht ↦ le_trans ?_ (m.left_energy h hs hν (interior_subset ht)))
  exact add_nonneg (div_nonneg (mass_nonneg _) (by norm_num)) (mul_nonneg (sq_nonneg _) (mass_nonneg _))

include hb

theorem right_energy (ht : 200 ≤ t) :
    energy (exp t) (decayScale β K t) (X t) / 2 ≤ deriv (fun s ↦ flux 1 (X s)) t := by
  refine le_trans ?_ (m.right_lower h hb hs ht hν)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [errorScale_small hs ht]) (energy_nonneg _ _ _)

theorem right_mono : MonotoneOn (fun s ↦ flux 1 (X s)) (Ici 200) := by
  have hd := m.flux_diff 1
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
    (fun t ht ↦ le_trans ?_ (m.right_energy h hb hs hν (interior_subset ht)))
  exact div_nonneg (energy_nonneg _ _ _) zero_le_two

theorem rotated_mono : MonotoneOn (fun s ↦ flux (rotateShift ν) (X s)) (Ici 200) := by
  have hd := m.flux_diff (rotateShift ν)
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
    (fun t ht ↦ le_trans ?_ (m.right_rotated h hb hs (interior_subset ht) hν))
  exact add_nonneg (div_nonneg (energy_nonneg _ _ _) zero_le_two)
    (mul_nonneg (by positivity) (mass_nonneg _))

include hx

private theorem right_limit :
    ∃ L : Filter ℝ, L.NeBot ∧ L ≤ atTop ∧ Tendsto (fun t ↦ ‖(X t).2‖) L (𝓝 0) :=
  (m.right_control h hb hs hν hx admissible_zero (fun _ ↦ rfl)).small (.inl rfl)

omit hb in
private theorem left_limit :
    ∃ L : Filter ℝ, L.NeBot ∧ L ≤ atBot ∧
      Tendsto (fun t ↦ ‖(interior side β F X t).2‖) L (𝓝 0) :=
  (m.left_control h hs hν hx admissible_zero (fun _ ↦ rfl)).small (.inr rfl)

theorem signs : Signs side β F X := by
  constructor
  · intro t ht
    obtain ⟨L, hn, hl, hp⟩ := m.left_limit h hs hν hx
    obtain ⟨B, he⟩ := hx.interior_bound side (by linarith : |β| ≤ 1) F
    apply le_of_tendsto (leftFlux_tendsto_zero hl ((eventually_atBot.mpr ⟨0, he⟩).filter_mono hl) hp)
    filter_upwards [(eventually_le_atBot t).filter_mono hl] with s hst
    exact m.left_mono h hs hν (hst.trans ht) ht hst
  intro t ht
  obtain ⟨L, hn, hl, hp⟩ := m.right_limit h hb hs hν hx
  apply ge_of_tendsto (flux_tendsto_zero ((hx.right_bound.mono fun _ he ↦ he.1).filter_mono hl) hp 1)
  filter_upwards [(eventually_ge_atTop t).filter_mono hl] with s hst
  exact m.right_mono h hb hs hν ht (ht.trans hst) hst

theorem rotated_nonpos (ht : 200 ≤ t) : flux (rotateShift ν) (X t) ≤ 0 := by
  obtain ⟨L, hn, hl, hp⟩ := m.right_limit h hb hs hν hx
  have he := (hx.right_bound.mono fun _ he ↦ he.1).filter_mono hl
  apply ge_of_tendsto (flux_tendsto_zero he hp (rotateShift ν))
  filter_upwards [(eventually_ge_atTop t).filter_mono hl] with s hst
  exact m.rotated_mono h hb hs hν ht (ht.trans hst) hst

private theorem right_interior_limit :
    ∃ L : Filter ℝ, L.NeBot ∧ L ≤ atTop ∧
      Tendsto (fun t ↦ ‖(interior side β F X t).2‖) L (𝓝 0) := by
  obtain ⟨L, hn, hl, hp⟩ := m.right_limit h hb hs hν hx
  have he : Tendsto (fun t ↦ ‖(X t).1‖) L (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (hx.right.mono_left hl)
    filter_upwards [(eventually_ge_atTop 0).filter_mono hl] with t ht
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_exp ht)
  have hc := (hp.add (he.const_mul 8)).const_mul 2
  norm_num at hc
  refine ⟨L, hn, hl, squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ ?_) hc⟩
  refine (shear_bound side (by linarith : |β| ≤ 1) _).trans ?_
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul, Complex.norm_real, norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (slope_bound h (by linarith) t) (norm_nonneg _)

theorem shift_bound (hn : X ≠ 0) : ‖ν‖ ≤ 10 ^ 6 := by
  by_contra! hν'
  let W := interior side β F X
  let J := fun t ↦ flux (rotateShift ν) (W t)
  have hd : Differentiable ℝ J := m.interior_flux_diff h _
  have hu (t : ℝ) :
      mass (W t).2 / 2 + ((rotateShift ν * ν).re - 10 ^ 6) * exp t ^ 2 * mass (W t).1 ≤
        deriv J t := by
    simpa only [Pi.zero_apply, shear_zero, herm, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
      Complex.zero_re] using m.interior_flux h (by linarith) (rotateShift_re ν) (rotateShift_norm ν) t
  have ha := sub_pos.mpr (hν'.trans_le (rotateShift_lower hν))
  have hm : Monotone J := monotone_of_deriv_nonneg hd fun t ↦ le_trans
    (add_nonneg (div_nonneg (mass_nonneg _) zero_le_two) (mul_nonneg
      (mul_nonneg ha.le (sq_nonneg _)) (mass_nonneg _))) (hu t)
  obtain ⟨L, hL, hl, hl'⟩ := m.left_limit h hs hν hx
  obtain ⟨R, hR, hr, hr'⟩ := m.right_interior_limit h hb hs hν hx
  obtain ⟨B, he⟩ := hx.interior_bound side (by linarith : |β| ≤ 1) F
  have hl₀ := flux_tendsto_zero ((eventually_atBot.mpr ⟨0, he⟩).filter_mono hl) hl' (rotateShift ν)
  have hr₀ := flux_tendsto_zero ((hx.right_bound.mono fun t ht ↦
    (shear_bound side (by linarith : |β| ≤ 1) (X t).1).trans
      (mul_le_mul_of_nonneg_left ht.1 zero_le_two)).filter_mono hr) hr' (rotateShift ν)
  have hz : J = 0 := by
    funext t
    exact le_antisymm (ge_of_tendsto hr₀ (((eventually_ge_atTop t).filter_mono hr).mono
      fun _ hs ↦ hm hs)) (le_of_tendsto hl₀ (((eventually_le_atBot t).filter_mono hl).mono
      fun _ hs ↦ hm hs))
  apply hn
  funext t
  apply frame_injective side β (slope β F t)
  have hh := hu t
  rw [hz] at hh
  simp only [Pi.zero_def, deriv_const] at hh
  have hc := mul_pos ha (sq_pos_of_pos (exp_pos t))
  have h₁ : mass (W t).1 = 0 := by
    apply le_antisymm _ (mass_nonneg _)
    apply le_of_mul_le_mul_left _ hc
    linarith only [hh, mass_nonneg (W t).2]
  rw [h₁, mul_zero] at hh
  have h₂ : mass (W t).2 = 0 := by linarith only [hh, mass_nonneg (W t).2]
  have hzero (x : Pair) (he : mass x = 0) : x = 0 := by
    apply norm_eq_zero.mp
    nlinarith only [mass_lower x, he, norm_nonneg x]
  exact Prod.ext (hzero _ h₁) (hzero _ h₂)

end Solution
end SpiralWave.CGL.Core.Translation
