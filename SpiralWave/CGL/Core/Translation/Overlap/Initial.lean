/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Translation.Overlap.Approximation

/-! # Entry into the overlap and divergence of the decay radius -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate
open Filter Set
open scoped Topology

private theorem initial_direction {K : ℝ} {F Φ : ℝ → ℝ} (h : IsRadialProfile 0 K F Φ)
    (side : Side) :
    ‖incoming 0 (Vortex.direction side F) 400 - Vortex.orientation side‖ ≤ 1 / 10000 := by
  have he : incoming 0 (Vortex.direction side F) 400 - Vortex.orientation side =
      Vortex.orientation side * ↑(amp F 400 - 1) := by
    have hn := Complex.ofReal_ne_zero.mpr (exp_pos 400).ne'
    rw [incoming, multiplier, exponent]
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.ofReal_ofNat, sub_self,
      zero_add, div_one, Vortex.direction, Vortex.height, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_one]
    rw [show Complex.exp 400 = ↑(exp 400) by rw [Complex.ofReal_exp, Complex.ofReal_ofNat]]
    field_simp
    ring
  rw [he, norm_mul, Vortex.orientation_norm, one_mul, Complex.norm_real, norm_eq_abs]
  have hh := h.early_deficit (by norm_num) (by simp : |(0 : ℝ)| * 400 ≤ 1 / 16)
  have hl : 10 ^ 6 ≤ exp 400 ^ 2 := by
    have hu := exp_le_exp.mpr (show (100 : ℝ) ≤ 400 by norm_num)
    have hv := exp_neg_hundred
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by positivity)] at hv
    nlinarith only [hu, hv]
  have hc := mul_le_mul_of_nonneg_right hl
    (sub_nonneg.mpr (pow_le_one₀ (h.amp_pos 400).le (h.amp_le 400) (n := 2)))
  rw [abs_of_nonpos (sub_nonpos.mpr (h.amp_le _))]
  nlinarith only [hc, hh, exp_one_lt_d9, exp_pos 1, h.amp_le 400, h.amp_pos 400]

namespace Branch

variable {l : Filter ℝ} {k : ℝ → ℝ} {F Φ : ℝ → ℝ → ℝ} {side : Side}
  {ν : ℝ → ℂ} {X : ℝ → ℝ → State} (m : Branch l k F Φ side ν X)
  (h : ∀ᶠ β in 𝓝 0, IsRadialProfile β (k β) (F β) (Φ β)) (hl : l ≤ 𝓝[≠] 0)
include m h hl

theorem initial :
    ∀ᶠ β in l, ‖incoming β (X β) 400 - Vortex.orientation side‖ ≤ 1 / 1000 := by
  let G := fun p : ℝ × State ↦
    ‖multiplier p.1 400 * (p.2.1.2 - p.2.2.2 / exponent p.1) / 2 - Vortex.orientation side‖
  have hg : Continuous G := by
    have hd : Continuous (fun p : ℝ × State ↦ p.2.2.2 / exponent p.1) :=
      continuous_snd.snd.snd.div (by unfold exponent; fun_prop) (fun _ ↦ exponent_ne _)
    have he : Continuous (fun p : ℝ × State ↦ multiplier p.1 400) := by
      unfold multiplier exponent
      fun_prop
    exact (((he.mul (continuous_snd.fst.snd.sub hd)).div_const _).sub continuous_const).norm
  have hb : Tendsto id l (𝓝 0) := tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)
  have hc := (hg.tendsto _).comp (hb.prodMk_nhds (local_pointwise m.convergence 400))
  have he : G (0, Vortex.direction side (F 0) 400) < 1 / 1000 :=
    (initial_direction h.self_of_nhds side).trans_lt (by norm_num)
  exact (hc.eventually (gt_mem_nhds he)).mono fun _ hi ↦ le_of_lt hi

theorem cutoff_limit : Tendsto (fun β ↦ cutoff β (k β) (ν β)) l atTop := by
  have hb : Tendsto id l (𝓝 0) := tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)
  have hk := (wavenumber_continuation h).1.tendsto.mono_left (hl.trans nhdsWithin_le_nhds)
  have he := (((hb.mul hk).pow 2).add m.shift.norm).sqrt
  simp only [zero_mul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, sqrt_zero] at he
  have hu : Tendsto (fun β ↦ √((β * k β) ^ 2 + ‖ν β‖)) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨he, ?_⟩
    filter_upwards [m.exterior h hl] with β hm
    exact sqrt_pos_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hm.wave) (norm_nonneg _))
  exact tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hu)

end Branch
end SpiralWave.CGL.Core.Translation
