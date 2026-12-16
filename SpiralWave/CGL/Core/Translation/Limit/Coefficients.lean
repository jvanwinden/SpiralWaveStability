/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Continuation
public import SpiralWave.CGL.Core.Translation.System
public import SpiralWave.General.Calculus.DerivativeLimit

/-! # Local convergence of the coefficients at zero twist -/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Real
open scoped ComplexConjugate
open Filter Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {k : ℝ → ℝ} {F Φ : ℝ → ℝ → ℝ}
  (h : ∀ᶠ β in 𝓝 0, IsRadialProfile β (k β) (F β) (Φ β))
  {b : ι → ℝ} (hb : Tendsto b l (𝓝 0))

private theorem slope_deriv_bound {β K t s : ℝ} {f φ : ℝ → ℝ}
    (hp : IsRadialProfile β K f φ) (hs : |β| ≤ 1 / 65536) (ht : s ≤ t + 1) :
    |deriv (logSlope f) s| ≤ 20 + exp (t + 1) ^ 2 := by
  have hw := pow_le_pow_left₀ (abs_nonneg _) (hp.twist_quarter hs s) 2
  rw [sq_abs] at hw
  have he := pow_le_pow_left₀ (exp_pos s).le (exp_le_exp.mpr ht) 2
  rw [(hp.slope_deriv s).deriv, potential]
  apply abs_le.mpr
  constructor <;> linarith only [hw, he, sq_nonneg (exp s), sq_nonneg (twist φ s),
    pow_le_pow_left₀ (hp.slope_nonneg s) (hp.logSlope_le_four hs s) 2, sq_nonneg (logSlope f s),
    mul_nonneg (sq_nonneg (exp s)) (sq_nonneg (amp f s)),
    mul_le_of_le_one_right (sq_nonneg (exp s)) (pow_le_one₀ (hp.amp_pos s).le (hp.amp_le s) (n := 2))]

private theorem log_deriv {β K : ℝ} {f φ : ℝ → ℝ} (hp : IsRadialProfile β K f φ) (t : ℝ) :
    HasDerivAt (fun s ↦ log (amp f s)) (logSlope f t) t := by
  simpa only [mul_div_cancel_left₀ _ (hp.amp_pos t).ne'] using!
    (hp.amp_deriv t).log (hp.amp_pos t).ne'

include h hb

private theorem eventually_profile :
    ∀ᶠ i in l, IsRadialProfile (b i) (k (b i)) (F (b i)) (Φ (b i)) ∧ |b i| ≤ 1 / 65536 := by
  refine (hb.eventually h).and ?_
  simpa using! (hb.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 65536))).mono
    fun _ hi ↦ le_of_lt hi

theorem slope_limit (t : ℝ) :
    Tendsto (fun p ↦ logSlope (F (b p.1)) p.2) (l ×ˢ 𝓝 t) (𝓝 (logSlope (F 0) t)) := by
  have hh := h.self_of_nhds
  refine tendsto_derivative_of_second_bound (g := fun i ↦ logSlope (F (b i))) (l := l)
    (f := fun i s ↦ log (amp (F (b i)) s)) (a := fun s ↦ log (amp (F 0) s))
    (C := 20 + exp (t + 1) ^ 2) ?_ (log_deriv hh) (fun s ↦ (hh.slope_deriv s).differentiableAt)
    (by positivity) (fun s hs ↦ slope_deriv_bound hh (by norm_num) hs.2) ?_
  · intro s
    exact ((amplitude_continuous h (exp_pos s).le).tendsto.comp hb).log (hh.amp_pos s).ne'
  filter_upwards [eventually_profile h hb] with i hi
  exact ⟨log_deriv hi.1, fun s ↦ (hi.1.slope_deriv s).differentiableAt,
    fun s hs ↦ slope_deriv_bound hi.1 hi.2 hs.2⟩

private theorem amp_limit (t : ℝ) :
    Tendsto (fun p ↦ amp (F (b p.1)) p.2) (l ×ˢ 𝓝 t) (𝓝 (amp (F 0) t)) := by
  refine tendsto_moving_of_deriv_bound (f := fun i ↦ amp (F (b i))) (t := t) (l := l)
    (a := amp (F 0)) (C := 4)
    ((amplitude_continuous h (exp_pos t).le).tendsto.comp hb) ?_
  filter_upwards [eventually_profile h hb] with i hi
  refine ⟨fun s ↦ (hi.1.amp_deriv s).differentiableAt, fun s _ ↦ ?_⟩
  rw [(hi.1.amp_deriv s).deriv, abs_of_nonneg
    (mul_nonneg (hi.1.amp_pos s).le (hi.1.slope_nonneg s))]
  exact (mul_le_of_le_one_left (hi.1.slope_nonneg s) (hi.1.amp_le s)).trans
    (hi.1.logSlope_le_four hi.2 s)

private theorem twist_limit (t : ℝ) :
    Tendsto (fun p ↦ twist (Φ (b p.1)) p.2) (l ×ˢ 𝓝 t) (𝓝 (twist (Φ 0) t)) := by
  have he := ((hb.abs.comp (tendsto_fst (g := 𝓝 t))).mul
    (((continuous_exp.tendsto t).comp tendsto_snd).pow 2))
  rw [abs_zero, zero_mul] at he
  have hz : twist (Φ 0) t = 0 := by simpa using h.self_of_nhds.twist_le t
  rw [hz, tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) ?_ he
  filter_upwards [tendsto_fst.eventually (hb.eventually h)] with p hp
  exact hp.twist_le _

omit h hb in
private def assemble (side : Side) (x : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℂ) :=
  (entries side x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1).operator
    (x.2.2.2.2.2.2 * (x.2.2.1 : ℂ) ^ 2)

omit h hb in
private theorem assemble_continuous (side : Side) : Continuous (assemble side) := by
  unfold assemble
  exact entries_continuous side continuous_fst continuous_snd.fst continuous_snd.snd.fst
    continuous_snd.snd.snd.fst continuous_snd.snd.snd.snd.fst continuous_snd.snd.snd.snd.snd.fst
    continuous_snd.snd.snd.snd.snd.snd

private def arguments (k : ℝ → ℝ) (F Φ : ℝ → ℝ → ℝ) (β : ℝ) (ν : ℂ) (t : ℝ) :=
  (β, k β, exp t, amp (F β) t, logSlope (F β) t, twist (Φ β) t, ν)

private theorem arguments_limit {ν : ι → ℂ} {μ : ℂ} (hν : Tendsto ν l (𝓝 μ)) (t : ℝ) :
    Tendsto (fun p ↦ arguments k F Φ (b p.1) (ν p.1) p.2)
      (l ×ˢ 𝓝 t) (𝓝 (arguments k F Φ 0 μ t)) := by
  have hk := (wavenumber_continuation h).1.tendsto.comp hb
  exact (hb.comp (tendsto_fst (g := 𝓝 t))).prodMk_nhds ((hk.comp tendsto_fst).prodMk_nhds
    (((continuous_exp.tendsto t).comp tendsto_snd).prodMk_nhds
      ((amp_limit h hb t).prodMk_nhds ((slope_limit h hb t).prodMk_nhds
        ((twist_limit h hb t).prodMk_nhds (hν.comp tendsto_fst))))))

theorem matrix_limit {ν : ι → ℂ} {μ : ℂ} (hν : Tendsto ν l (𝓝 μ)) (side : Side) (t : ℝ) :
    Tendsto (fun p ↦ matrix side (b p.1) (k (b p.1)) (F (b p.1)) (Φ (b p.1)) (ν p.1) p.2)
      (l ×ˢ 𝓝 t) (𝓝 (matrix side 0 (k 0) (F 0) (Φ 0) μ t)) := by
  have he (β : ℝ) (ν : ℂ) (s : ℝ) : matrix side β (k β) (F β) (Φ β) ν s =
      assemble side (arguments k F Φ β ν s) := by unfold matrix coeff assemble arguments; rfl
  simp only [he]
  exact ((assemble_continuous side).tendsto _).comp (arguments_limit h hb hν t)

end SpiralWave.CGL.Core.Translation
