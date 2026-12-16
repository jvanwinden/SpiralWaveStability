/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Exterior.Estimates
public import SpiralWave.CGL.Core.Translation.Interior.Flux
public import SpiralWave.CGL.Core.Translation.Growth
public import SpiralWave.General.Calculus.SmallFlux

/-! # Simultaneous small momenta at the endpoints -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate
open Filter
open scoped Topology

/-- The flux controls the momentum up to an error tending to zero.
The auxiliary mass can be taken to be zero if the flux is already bounded. -/
def FluxControl (l : Filter ℝ) (X : ℝ → State) : Prop :=
  ∃ (M J : ℝ → ℝ) (B : ℝ), Differentiable ℝ M ∧ Differentiable ℝ J ∧
    (∀ᶠ t in l, |M t| ≤ B ∧ |deriv M t / 2 - J t| ≤ B) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ t in l, ‖(X t).2‖ ^ 2 ≤ 4 * deriv J t + ε

variable {X Y : ℝ → State} {l : Filter ℝ}

theorem FluxControl.joint (hx : FluxControl l X) (hy : FluxControl l Y)
    (hl : l = atTop ∨ l = atBot) :
    ∃ L : Filter ℝ, L.NeBot ∧ L ≤ l ∧ Tendsto (fun t ↦ ‖(X t).2‖) L (𝓝 0) ∧
      Tendsto (fun t ↦ ‖(Y t).2‖) L (𝓝 0) := by
  obtain ⟨M, J, B, hM, hJ, hb, hp⟩ := hx
  obtain ⟨N, K, C, hN, hK, hc, hq⟩ := hy
  have hd (t : ℝ) : deriv (fun s ↦ J s + K s) t = deriv J t + deriv K t :=
    ((hJ t).hasDerivAt.fun_add (hK t).hasDerivAt).deriv
  have hu : ∀ᶠ t in l, |M t + N t| ≤ B + C ∧
      |deriv (fun s ↦ M s + N s) t / 2 - (J t + K t)| ≤ B + C := by
    filter_upwards [hb, hc] with t ht ht'
    refine ⟨(abs_add_le _ _).trans (add_le_add ht.1 ht'.1), ?_⟩
    rw [((hM t).hasDerivAt.fun_add (hN t).hasDerivAt).deriv,
      show (deriv M t + deriv N t) / 2 - (J t + K t) =
        deriv M t / 2 - J t + (deriv N t / 2 - K t) by ring]
    exact (abs_add_le _ _).trans (add_le_add ht.2 ht'.2)
  have he : MapClusterPt 0 l (fun t ↦ ‖(X t).2‖ + ‖(Y t).2‖) := by
    apply mapClusterPt_iff_frequently.mpr
    intro s hs
    obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.mp hs
    have hh : 0 < ε ^ 2 / 32 := by positivity
    have hf := frequently_small_deriv_of_flux hl (hM.fun_add hN) (hJ.fun_add hK) hu hh
    apply (hf.and_eventually ((hp _ hh).and (hq _ hh))).mono
    intro t ht
    apply hε'
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have ht' := ht.1
    rw [hd t] at ht'
    nlinarith only [ht', ht.2.1, ht.2.2, sq_nonneg (‖(X t).2‖ - ‖(Y t).2‖),
      hε, norm_nonneg (X t).2, norm_nonneg (Y t).2]
  obtain ⟨L, hl', he'⟩ := mapClusterPt_iff_ultrafilter.mp he
  exact ⟨L, inferInstance, hl', squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun _ ↦ le_add_of_nonneg_right (norm_nonneg _)) he', squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun _ ↦ le_add_of_nonneg_left (norm_nonneg _)) he'⟩

theorem FluxControl.small (hx : FluxControl l X) (hl : l = atTop ∨ l = atBot) :
    ∃ L : Filter ℝ, L.NeBot ∧ L ≤ l ∧ Tendsto (fun t ↦ ‖(X t).2‖) L (𝓝 0) := by
  obtain ⟨L, hn, hh, he, _⟩ := hx.joint hx hl
  exact ⟨L, hn, hh, he⟩

theorem flux_tendsto_zero {B : ℝ} (hb : ∀ᶠ t in l, ‖(X t).1‖ ≤ B)
    (hp : Tendsto (fun t ↦ ‖(X t).2‖) l (𝓝 0)) (ζ : ℂ) :
    Tendsto (fun t ↦ flux ζ (X t)) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have he := (hp.const_mul (2 * B)).const_mul ‖ζ‖
  simp only [mul_zero] at he
  refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) ?_ he
  filter_upwards [hb] with t ht
  exact (flux_le ζ (X t)).trans (by gcongr)

theorem leftFlux_tendsto_zero {B : ℝ} (hl : l ≤ atBot)
    (hb : ∀ᶠ t in l, ‖(X t).1‖ ≤ B) (hp : Tendsto (fun t ↦ ‖(X t).2‖) l (𝓝 0)) :
    Tendsto (leftFlux X) l (𝓝 0) := by
  have hd := ((tendsto_exp_atBot.mono_left hl).pow 2).const_mul ((10 : ℝ) ^ 7)
  have he := hd.mul_const (2 * B ^ 2)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul] at he
  have hc : Tendsto (fun t ↦ 10 ^ 7 * exp t ^ 2 * mass (X t).1) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun t ↦ mul_nonneg (by positivity) (mass_nonneg _)) ?_ he
    filter_upwards [hb] with t ht
    exact mul_le_mul_of_nonneg_left ((mass_upper _).trans (by gcongr)) (by positivity)
  simpa only [add_zero] using! (flux_tendsto_zero hb hp 1).add hc

theorem admissible_zero : Admissible 0 := by
  constructor
  · exact ⟨0, by simp⟩
  simp

theorem Admissible.right_bound (hx : Admissible X) :
    ∀ᶠ t in atTop, ‖(X t).1‖ ≤ 1 ∧ exp t * ‖(X t).1‖ ≤ 1 := by
  filter_upwards [eventually_ge_atTop 0, hx.right.eventually (gt_mem_nhds zero_lt_one)]
    with t ht he
  exact ⟨(le_mul_of_one_le_left (norm_nonneg _) (one_le_exp ht)).trans he.le, he.le⟩

variable {β K : ℝ} {F Φ : ℝ → ℝ} {side : Side} {ν : ℂ} {f : ℝ → Pair}

theorem Admissible.interior_bound (hx : Admissible X) (side : Side) (hb : |β| ≤ 1) (F : ℝ → ℝ) :
    ∃ B, ∀ t ≤ 0, ‖(interior side β F X t).1‖ ≤ B := by
  obtain ⟨B, he⟩ := hx.left
  exact ⟨2 * B, fun t ht ↦ (shear_bound side hb _).trans
    (mul_le_mul_of_nonneg_left (he t ht) zero_le_two)⟩

namespace Solution

variable (m : Solution side β K F Φ ν X f) (h : IsRadialProfile β K F Φ)
  (hb : 0 < |β|) (hs : |β| ≤ 1 / 10 ^ 12) (hν : 0 ≤ ν.re) (hx : Admissible X)
  (hy : Admissible Y) (hf : ∀ t, f t = (Y t).1)
include m h hs hν hx hy hf

theorem left_control : FluxControl atBot (interior side β F X) := by
  let W := interior side β F X
  obtain ⟨B, hB⟩ := hx.interior_bound side (by linarith : |β| ≤ 1) F
  obtain ⟨C, hC⟩ := hy.interior_bound side (by linarith : |β| ≤ 1) F
  have hn := (norm_nonneg _).trans (hB 0 le_rfl)
  refine ⟨_, _, 10 ^ 9 * B ^ 2, m.interior_mass_diff h, m.left_diff h, ?_, ?_⟩
  · filter_upwards [eventually_le_atBot 0] with t ht
    have hu := (mass_upper (W t).1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB t ht) 2) zero_le_two)
    rw [abs_of_nonneg (mass_nonneg _)]
    refine ⟨by linarith only [hu, sq_nonneg B], (m.left_mass_error h (by linarith) t).trans ?_⟩
    linarith only [sq_nonneg B, mul_le_mul (pow_le_one₀ (exp_pos t).le (exp_le_one_iff.mpr ht)
      (n := 2)) hu (mass_nonneg _) zero_le_one]
  intro ε hε
  have he := (tendsto_exp_atBot.pow 2).mul_const (8 * B * C)
  norm_num at he
  filter_upwards [eventually_le_atBot (-50), he.eventually (gt_mem_nhds hε)] with t ht he'
  have hu := m.left_lower h (by linarith) hν ht
  simp only [hf] at hu
  have ht' : t ≤ 0 := by linarith
  have ha := (Complex.abs_re_le_norm _).trans ((herm_le (W t).1 (shear side β (Y t).1)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hB t ht') zero_le_two) (hC t ht')
      (norm_nonneg _) (by positivity)))
  linarith only [he', hu, mass_lower (W t).2,
    mul_le_mul_of_nonneg_left (abs_le.mp ha).1 (sq_nonneg (exp t)),
    mul_nonneg (sq_nonneg (exp t)) (mass_nonneg (W t).1)]

include hb in
theorem right_control : FluxControl atTop X := by
  refine ⟨_, _, 10, m.mass_diff, m.flux_diff 1, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 200, hx.right_bound] with t ht ht'
    have hu := (mass_upper (X t).1).trans (mul_le_mul_of_nonneg_left
      (pow_le_one₀ (norm_nonneg _) ht'.1 (n := 2)) zero_le_two)
    rw [abs_of_nonneg (mass_nonneg _)]
    refine ⟨by linarith only [hu], (m.right_mass_error h hb hs ht).trans ?_⟩
    have hc := (mul_le_mul_of_nonneg_left (norm_fst_le (X t).1) (exp_pos t).le).trans ht'.2
    have hd := add_le_add ((norm_fst_le (X t).1).trans ht'.1) ((norm_snd_le (X t).1).trans ht'.1)
    linarith only [hu, mul_le_mul (errorScale_small hs ht)
      (mul_le_mul hc hd (by positivity) zero_le_one) (by positivity) (by norm_num)]
  intro ε hε
  have he := (hx.right.mul hy.right).const_mul 8
  norm_num at he
  filter_upwards [eventually_ge_atTop 200, he.eventually (gt_mem_nhds hε)] with t ht he'
  have hu := m.right_flux h hb hs ht hν
  rw [hf] at hu
  have ha := (Complex.abs_re_le_norm _).trans (herm_le (X t).1 (Y t).1)
  have hc := energy_lower (exp t) (decayScale β K t) (X t)
  linarith only [he', hu, hc, mass_lower (X t).2, mass_nonneg (X t).1,
    mul_le_mul_of_nonneg_left (abs_le.mp ha).1 (sq_nonneg (exp t)),
    mul_le_mul_of_nonneg_right (errorScale_small hs ht)
      (energy_nonneg (exp t) (decayScale β K t) (X t)), sq_nonneg ‖(X t).2‖]

end Solution
end SpiralWave.CGL.Core.Translation
