/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Nonlinear.FarField.ExpandingWindows

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function Set
open scoped NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

section
variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

namespace PlanarComparison.FitChart
variable {q : PlanarComparison U w ω₀ m K} {hs : IsSmoothSpiral f D ω₀ m U K w}
variable {hp : IsSmoothParabolic f D}
variable {hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w}
variable {s : BlochPhaseSplit hw hp} {g : s.GradientCorrectors} (T : q.FitChart hs g)

/-- The window readings are Lipschitz in the data on their sampling ball. -/
theorem amplitude_sub_le {u v : BUC (ℝ^2) H} (hu : ‖u‖ ≤ T.threshold)
    (hv : ‖v‖ ≤ T.threshold) {r : ℝ} (hr : T.radius ≤ r) (θ : ℝ) {S E : ℝ}
    (hd : ∀ x : ℝ^2, ‖x‖ ≤ S → ‖u x - v x‖ ≤ E) (hr' : r + T.reconstruction.radius ≤ S) :
    |T.amplitude u r θ - T.amplitude v r θ| ≤ 2 * T.reconstruction.bound * E := by
  let P := T.coefficients u r θ
  let Q := T.coefficients v r θ
  let F := fun x ↦ rotate θ x + polarPoint r θ
  have ha := T.fits_coefficients hu hr θ
  have hb := T.fits_coefficients hv hr θ
  have hfit : T.Fits r θ ((u ∘ F - v ∘ F) + q.spiralFit hs g r θ Q) P := by
    refine ⟨ha.1, ?_⟩
    rw [show (u ∘ F - v ∘ F) + q.spiralFit hs g r θ Q - q.spiralFit hs g r θ P =
      (u ∘ F - q.spiralFit hs g r θ P) - (v ∘ F - q.spiralFit hs g r θ Q) by abel,
      map_sub, show T.reconstruction.read _ (u ∘ F - _) = 0 from ha.2,
      show T.reconstruction.read _ (v ∘ F - _) = 0 from hb.2, sub_zero]
  have hval := (P - Q).norm_value_le
  rw [PlanarQuadratic.value_sub, Real.norm_eq_abs] at hval
  apply hval.trans
  apply hfit.compare hr hb.1
  intro x hx
  rw [Pi.add_apply, add_sub_cancel_right]
  apply hd
  apply (norm_add_le _ _).trans
  rw [norm_rotate, norm_polarPoint, abs_of_nonneg (zero_le_one.trans (T.radius_ge.trans hr))]
  linarith

/-- After sufficiently many periods the entire quadratic sampling window
lies strictly upstream of the arrival point, by any prescribed distance. -/
private theorem upstream_samples (s : BlochPhaseSplit hw hp) (g : s.GradientCorrectors)
    {c : ℝ} (hc : 0 < c) :
    ∃ j : ℕ, 0 < j ∧ ∃ R > 0,
    c + ‖euclideanPlaneEquiv.symm.toContinuousLinearMap‖ * R ≤
      s.phaseSpeed * (j * rotationPeriod ω₀) ∧
    ∃ d > 0, ∀ P : PlanarQuadratic, ‖P‖ ≤ d → ∀ M : ℝ,
      (∀ z : ℝ × ℝ, ‖z‖ ≤ R → |P.eval z| ≤ M) →
      |P.value + (j * rotationPeriod ω₀) * g.phaseRate P| ≤ M := by
  let L := ‖euclideanPlaneEquiv.symm.toContinuousLinearMap‖
  let A := s.longitudinalDiffusion + s.transverseDiffusion
  let v := s.phaseSpeed
  have hv : 0 < v := s.phaseSpeed_pos
  have hA : 0 < A := add_pos s.longitudinalDiffusion_pos s.transverseDiffusion_pos
  have hT := rotationPeriod_pos ω₀
  obtain ⟨j, hj⟩ := exists_nat_gt (max (2 * c / v) (16 * L ^ 2 * A / v ^ 2) / rotationPeriod ω₀)
  have hj' : 0 < j := Nat.cast_pos.mp (lt_trans (by positivity) hj)
  let t := (j : ℝ) * rotationPeriod ω₀
  have ht : 0 < t := mul_pos (Nat.cast_pos.mpr hj') hT
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp ((div_le_iff₀ hT).mp hj.le)
  obtain ⟨R, hR, hsq, hd⟩ := exists_planar_quadratic_maximum ht
    s.longitudinalDiffusion_pos s.transverseDiffusion_pos g.bxx g.byy
  refine ⟨j, hj', R, hR, ?_, hd⟩
  have hl : (2 * (L * R)) ^ 2 ≤ (v * t) ^ 2 := by
    have hh : 16 * L ^ 2 * A ≤ t * v ^ 2 := (div_le_iff₀ (by positivity)).mp h₂
    change R ^ 2 ≤ 4 * t * A at hsq
    nlinarith only [mul_le_mul_of_nonneg_right hh ht.le,
      mul_le_mul_of_nonneg_left hsq (sq_nonneg L)]
  have hb : 2 * (L * R) ≤ v * t := le_of_sq_le_sq hl (by positivity)
  change c + L * R ≤ v * t
  have ha : 2 * c ≤ t * v := (div_le_iff₀ hv).mp h₁
  linarith

variable {L Q H₀ : ℝ≥0} (hf : LipschitzWith L f) (hD : LipschitzWith Q (fderiv ℝ f))
  (hH : LipschitzWith H₀ (fderiv ℝ (fderiv ℝ f)))

include hD hH in
private theorem shell_comparison (h : T.HasWindowControl hf)
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ j : ℕ, 0 < j ∧ ∃ b > 0, ∃ δ > 0, δ ≤ T.threshold ∧ ∃ J : ℕ, T.radius ≤ c * J ∧
    ∃ e : ℕ → ℝ, Summable e ∧ (∀ l, 0 ≤ e l) ∧
    ∀ v, hs.IsReturnOrbit hp hw hf v → ∀ k : ℕ, ∀ M ∈ Ioc 0 δ,
    (∀ i ≤ k + j, ‖v i‖ ≤ M) → ∀ l ≥ J, l ≤ k →
    ∀ r ≥ c * l + b, ∀ θ,
      (‖v (k + j) (polarPoint r θ)‖ ≤ T.comparisonConstant *
        |T.amplitude (v (k + j)) r θ| + ε * M) ∧
      (r ≤ c * (l + 1 : ℝ) + b → ∀ E : ℝ, (∀ ρ ≥ T.radius, ρ ≤ c * l + b →
        ∀ α, |T.amplitude (v k) ρ α| ≤ E) →
        |T.amplitude (v (k + j)) r θ| ≤ E + e l * M) := by
  obtain ⟨j, hj, R, hR, hspeed, d, hd, hmax⟩ := upstream_samples s g hc
  obtain ⟨C, hC, δ, hδ, J, hb⟩ := T.exists_phase_bounds hf hD hH h hj hε hc R
  let b := s.phaseSpeed * (j * rotationPeriod ω₀)
  have hb' : 0 < b := mul_pos s.phaseSpeed_pos (mul_pos (Nat.cast_pos.mpr hj) (rotationPeriod_pos _))
  have hT := T.threshold_pos
  have hB := zero_lt_one.trans_le T.comparisonConstant_ge
  obtain ⟨J', hJ⟩ := exists_nat_gt (T.radius / c)
  refine ⟨j, hj, b, hb', min δ (min T.threshold (d / T.comparisonConstant)), by positivity,
    (min_le_right _ _).trans (min_le_left _ _), max J J',
    ((div_le_iff₀ hc).mp (hJ.le.trans (Nat.cast_le.mpr (le_max_right J J')))).trans_eq
      (mul_comm _ _),
    fun l ↦ 2 * C * (l : ℝ) ^ (-(7 / 6) : ℝ),
    (Real.summable_nat_rpow.mpr (by norm_num : (-(7 / 6) : ℝ) < -1)).mul_left _,
    fun l ↦ by positivity, fun v hv k M hM hu l hl hlk r hr θ ↦ ?_⟩
  obtain ⟨hl₁, hl₂⟩ := max_le_iff.mp hl
  obtain ⟨hδ', hM'⟩ := le_min_iff.mp hM.2
  obtain ⟨ht, hm⟩ := le_min_iff.mp hM'
  have H := hb v hv _ M ⟨hM.1, hδ'⟩ hu l hl₁
  refine ⟨(H _ (hlk.trans (Nat.le_add_right k j)) le_rfl r
    ((le_add_of_nonneg_right hb'.le).trans hr) θ).1, fun hr' E hE ↦ ?_⟩
  let y := r - b
  have hy : c * l ≤ y := le_sub_iff_add_le.mpr hr
  have hyt : T.radius ≤ y := by
    have hh := (div_le_iff₀ hc).mp (hJ.le.trans (Nat.cast_le.mpr hl₂))
    exact hh.trans ((mul_comm _ _).le.trans hy)
  obtain ⟨_, hsp, hstep⟩ := H k hlk (Nat.le_add_right k j) y hy θ
  let P := T.coefficients (v k) y θ
  let a := C * (l : ℝ) ^ (-(7 / 6) : ℝ) * M
  have hP : ‖P‖ ≤ d := by
    have hvk := hu k (Nat.le_add_right k j)
    apply (T.norm_coefficients_le (hvk.trans ht) hyt θ).trans
    apply (mul_le_mul T.reconstruction_le hvk (norm_nonneg _) hB.le).trans
    rwa [mul_comm, ← le_div_iff₀ hB]
  have hpred : |P.value + (j * rotationPeriod ω₀) * g.phaseRate P| ≤ E + a := by
    apply hmax P hP
    intro z hz
    obtain ⟨ρ, hρ, α, hρ', he⟩ := hsp z hz
    have hlo : ρ ≤ c * l + b := by
      change c + _ ≤ b at hspeed
      unfold y at hρ'
      linarith
    have hh : |T.amplitude (v k) ρ α - P.eval z| ≤ a := he
    rw [abs_sub_comm] at hh
    exact (norm_le_norm_sub_add (P.eval z) (T.amplitude (v k) ρ α)).trans
      ((add_le_add hh (hE ρ hρ hlo α)).trans_eq (add_comm _ _))
  have hh := hstep le_rfl
  rw [show y + s.phaseSpeed * (j * rotationPeriod ω₀) = r from sub_add_cancel _ _] at hh
  apply (norm_le_norm_sub_add (T.amplitude (v (k + j)) r θ)
    (P.value + (j * rotationPeriod ω₀) * g.phaseRate P)).trans
  apply (add_le_add hh hpred).trans_eq
  unfold a
  ring

include hD hH in
/-- A family whose earlier returns are close on a disk to later returns of
other members of the family is controlled there by its values in a fixed core.
Allowing the member to vary handles the argument of a complex multiplier. -/
theorem disk_comparison {ι : Type*} (h : T.HasWindowControl hf)
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ j : ℕ, 0 < j ∧ ∃ S > 0, ∃ δ > 0, ∃ τ > 0, ∀ᶠ n : ℕ in atTop,
    ∀ k ≥ n, ∀ M ∈ Ioc 0 δ, ∀ v : ι → ℕ → BUC (ℝ^2) H,
    (∀ i, hs.IsReturnOrbit hp hw hf (v i)) →
    (∀ i, ∀ l ≤ k + j, ‖v i l‖ ≤ M) →
    (∀ i, ∀ x : ℝ^2, ‖x‖ ≤ S → ‖v i (k + j) x‖ ≤ τ * M) →
    (∀ i, ∃ i', ∀ x : ℝ^2, ‖x‖ ≤ c * n + S →
      (n : ℝ) * ‖v i k x - v i' (k + j) x‖ ≤ τ * M) →
    ∀ i, ∀ x : ℝ^2, ‖x‖ ≤ c * n → ‖v i (k + j) x‖ ≤ ε * M := by
  let B := T.comparisonConstant
  have hB : 0 < B := zero_lt_one.trans_le T.comparisonConstant_ge
  let τ := ε / (B * (2 * B + 1) + 1)
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ' : τ * (B * (2 * B + 1) + 1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨j, hj, b, hb, δ, hδ, ht, K₀, hK, e, he, he', hstep⟩ :=
    T.shell_comparison hf hD hH h hτ hc
  obtain ⟨J, hJ, d, hd, hd', hdstep⟩ := exists_small_sum_tail he he' hτ K₀
  let S := c * J + b + T.reconstruction.radius
  have hrad := T.reconstruction.radius_nonneg
  have hS : 0 < S := by unfold S; positivity
  refine ⟨j, hj, S, hS, δ, hδ, τ, hτ, ?_⟩
  filter_upwards [eventually_ge_atTop J, eventually_gt_atTop 0] with n hn hn'
  intro k hk M hM v hv hu hcore hmatch
  have hM' := hM.1
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
  let E := τ * M / n
  have hE : 0 ≤ E := by unfold E; positivity
  have hsmall (i : ι) (l : ℕ) (hl : l ≤ k + j) : ‖v i l‖ ≤ T.threshold :=
    (hu i l hl).trans (hM.2.trans ht)
  let A (l : ℕ) := B * (τ * M) + l * (B * E) + d l * M
  have ha (l : ℕ) (hl : J ≤ l) (hln : l ≤ n) : ∀ i, ∀ r ≥ T.radius, r ≤ c * l + b →
      ∀ θ, |T.amplitude (v i (k + j)) r θ| ≤ A l := by
    induction l, hl using Nat.le_induction with
    | base =>
      intro i r hr hr' θ
      have hh := T.amplitude_le_on_disk (hsmall i _ le_rfl) hr θ (hcore i)
        (add_le_add_left hr' T.reconstruction.radius)
      apply hh.trans
      unfold A
      rw [hd, zero_mul, add_zero]
      exact (mul_le_mul_of_nonneg_right T.reconstruction_le (by positivity : 0 ≤ τ * M)).trans
        (le_add_of_nonneg_right (by positivity))
    | succ l hl ih =>
      have hln' := Nat.le_of_succ_le hln
      have prev := ih hln'
      intro i r hr hr' θ
      have hnext : A (l + 1) = A l + B * E + e l * M := by
        unfold A
        rw [hdstep, Nat.cast_add, Nat.cast_one]
        ring
      rw [hnext]
      rcases le_total r (c * l + b) with hrl | hrl
      · exact ((prev i r hr hrl θ).trans (le_add_of_nonneg_right (by positivity))).trans
          (le_add_of_nonneg_right (mul_nonneg (he' l) hM'.le))
      rw [Nat.cast_add, Nat.cast_one] at hr'
      apply (hstep _ (hv i) k M hM (hu i) l (hJ.trans hl) (hln'.trans hk) r hrl θ).2 hr'
      intro ρ hρ hρ' α
      obtain ⟨i', hh⟩ := hmatch i
      have hdiff (x : ℝ^2) (hx : ‖x‖ ≤ c * n + S) :
          ‖v i k x - v i' (k + j) x‖ ≤ E :=
        (le_div_iff₀ hn₀).mpr (by rw [mul_comm]; exact hh x hx)
      have hdisk : ρ + T.reconstruction.radius ≤ c * n + S := by
        unfold S
        linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hln' : (l : ℝ) ≤ n) hc.le,
          mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) J)]
      have h₁ := T.amplitude_sub_le (hsmall i _ (Nat.le_add_right k j)) (hsmall i' _ le_rfl)
        hρ α hdiff hdisk
      have h₂ := h₁.trans (mul_le_mul_of_nonneg_right T.reconstruction_le hE)
      exact (norm_le_norm_sub_add (T.amplitude (v i k) ρ α)
        (T.amplitude (v i' (k + j)) ρ α)).trans
          ((add_le_add h₂ (prev i' ρ hρ hρ' α)).trans_eq (add_comm _ _))
  have hfinal : B * A n + τ * M ≤ ε * M := by
    have hne : (n : ℝ) * E = τ * M := mul_div_cancel₀ _ hn₀.ne'
    unfold A
    rw [mul_left_comm (n : ℝ) B E, hne]
    apply (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hd' n hn).2 hM'.le)) hB.le) le_rfl).trans_eq
    rw [← hτ']
    ring
  intro i x hx
  rcases le_total ‖x‖ (c * J + b) with hxs | hxs
  · have hh := hcore i x (hxs.trans (le_add_of_nonneg_right hrad))
    apply hh.trans
    have hτle : τ ≤ ε := by
      exact hτ'.symm ▸ le_mul_of_one_le_right hτ.le (le_add_of_nonneg_left (by positivity))
    exact mul_le_mul_of_nonneg_right hτle hM'.le
  obtain ⟨r, hr, θ, rfl⟩ := exists_polarPoint x
  rw [norm_polarPoint, abs_of_nonneg hr] at hx hxs
  have hrT : T.radius ≤ r := hK.trans
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJ) hc.le).trans
      ((le_add_of_nonneg_right hb.le).trans hxs))
  exact (hstep _ (hv i) k M hM (hu i) J hJ (hn.trans hk) r hxs θ).1.trans
    ((add_le_add (mul_le_mul_of_nonneg_left
      (ha n hn le_rfl i r hrT (hx.trans (le_add_of_nonneg_right hb.le)) θ) hB.le) le_rfl).trans
        hfinal)

end PlanarComparison.FitChart
end
end SpiralWave
