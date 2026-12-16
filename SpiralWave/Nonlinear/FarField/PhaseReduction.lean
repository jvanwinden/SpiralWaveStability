/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Dynamics.DiscreteHeat
public import SpiralWave.Nonlinear.FarField.PhaseReturn

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

section
variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

namespace PlanarComparison.FitChart
variable {q : PlanarComparison U w ω₀ m K} {hs : IsSmoothSpiral f D ω₀ m U K w}
variable {hp : IsSmoothParabolic f D}
variable {hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w}
variable {s : BlochPhaseSplit hw hp} {g : s.GradientCorrectors} (T : q.FitChart hs g)
variable {L : ℝ≥0} (hf : LipschitzWith L f)

/-! Discrete modulation in radial windows and the local estimates
needed for a scalar comparison. -/
def coefficients (u : BUC (ℝ^2) H) (r θ : ℝ) : PlanarQuadratic :=
  T.fit r θ (fun x ↦ u (rotate θ x + polarPoint r θ))

def amplitude (u : BUC (ℝ^2) H) (r θ : ℝ) : ℝ := (T.coefficients u r θ).value

theorem fits_coefficients {u : BUC (ℝ^2) H} (hu : ‖u‖ ≤ T.threshold)
    {r : ℝ} (hr : T.radius ≤ r) (θ : ℝ) :
    T.Fits r θ (fun x ↦ u (rotate θ x + polarPoint r θ)) (T.coefficients u r θ) :=
  T.fits_fit hr θ (fun _ _ ↦ (u.norm_apply_le _).trans hu)

theorem norm_coefficients_le {u : BUC (ℝ^2) H} (hu : ‖u‖ ≤ T.threshold)
    {r : ℝ} (hr : T.radius ≤ r) (θ : ℝ) :
    ‖T.coefficients u r θ‖ ≤ 2 * T.reconstruction.bound * ‖u‖ :=
  (T.fits_coefficients hu hr θ).norm_le hr (fun _ _ ↦ u.norm_apply_le _)

theorem amplitude_le_on_disk {u : BUC (ℝ^2) H} (hu : ‖u‖ ≤ T.threshold)
    {r : ℝ} (hr : T.radius ≤ r) (θ : ℝ) {S E : ℝ}
    (hd : ∀ x : ℝ^2, ‖x‖ ≤ S → ‖u x‖ ≤ E) (hr' : r + T.reconstruction.radius ≤ S) :
    |T.amplitude u r θ| ≤ 2 * T.reconstruction.bound * E := by
  rw [amplitude, ← Real.norm_eq_abs]
  apply (T.coefficients _ _ _).norm_value_le.trans
  apply (T.fits_coefficients hu hr θ).norm_le hr
  intro x hx
  apply hd
  apply (norm_add_le _ _).trans
  rw [norm_rotate, norm_polarPoint, abs_of_nonneg (zero_le_one.trans (T.radius_ge.trans hr))]
  exact (add_le_add hx le_rfl).trans ((add_comm _ _).le.trans hr')

def comparisonConstant : ℝ :=
  max 1 (max (2 * T.reconstruction.bound) (‖hs.gradientBUC hw.smooth hp‖ / |K|))

def PhaseBounds (v : ℕ → BUC (ℝ^2) H) (c R C M : ℝ) (J N : ℕ) : Prop :=
  ∀ k ≥ J, k ≤ N → ∀ r ≥ c * (k : ℝ), ∀ θ : ℝ,
      let P := T.coefficients (v k) r θ
      let d := C * (k : ℝ) ^ (-(7 / 6) : ℝ) * M
      ‖v k (polarPoint r θ)‖ ≤ T.comparisonConstant * |P.value| + M / 4 ∧
      (∀ z : ℝ × ℝ, ‖z‖ ≤ R → ∃ ρ ≥ T.radius, ∃ α : ℝ,
        |T.amplitude (v k) ρ α - P.eval z| ≤ d) ∧
      (k < N → |T.amplitude (v (k + 1)) (r + s.phaseSpeed * rotationPeriod ω₀) θ -
        (P.value + rotationPeriod ω₀ * g.phaseRate P)| ≤ d)

/-- Local estimates well away from the core. The first estimate only
needs a fixed small fraction of the interval bound. The two phase errors
have a summable order in the return index. -/
def HasPhaseEstimates : Prop :=
  ∀ c > 0, ∀ R > 0, ∃ C ≥ 0, ∃ δ > 0, ∃ J : ℕ,
    ∀ v, hs.IsReturnOrbit hp hw hf v → ∀ N : ℕ, ∀ M ∈ Ioc 0 δ,
    (∀ k ≤ N, ‖v k‖ ≤ M) → T.PhaseBounds v c R C M J N

/-! The local estimates imply a one-step comparison of the scalar phase.
The inner disk controls centers whose sample points might enter the core. -/

section
def amplitudeBound (u : BUC (ℝ^2) H) (b : ℝ) : Prop :=
  ∀ r ≥ T.radius, ∀ θ, |T.amplitude u r θ| ≤ b

theorem comparisonConstant_ge : 1 ≤ T.comparisonConstant := le_max_left _ _

theorem reconstruction_le : 2 * T.reconstruction.bound ≤ T.comparisonConstant :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem amplitudeBound_of_norm {u : BUC (ℝ^2) H} (hu : ‖u‖ ≤ T.threshold) :
    T.amplitudeBound u (T.comparisonConstant * ‖u‖) := by
  intro r hr θ
  rw [amplitude, ← Real.norm_eq_abs]
  exact ((T.coefficients u r θ).norm_value_le.trans (T.norm_coefficients_le hu hr θ)).trans
    (mul_le_mul_of_nonneg_right T.reconstruction_le (norm_nonneg _))

theorem phase_maximum_parameters (s : BlochPhaseSplit hw hp) (g : s.GradientCorrectors) :
    ∃ R > 0, ∃ d > 0, ∀ P : PlanarQuadratic, ‖P‖ ≤ d → ∀ M : ℝ,
      (∀ z : ℝ × ℝ, ‖z‖ ≤ R → |P.eval z| ≤ M) →
      |P.value + rotationPeriod ω₀ * g.phaseRate P| ≤ M := by
  obtain ⟨R, hR, _, h⟩ := exists_planar_quadratic_maximum (rotationPeriod_pos ω₀)
    s.longitudinalDiffusion_pos s.transverseDiffusion_pos g.bxx g.byy
  exact ⟨R, hR, h⟩

variable {T} {v : ℕ → BUC (ℝ^2) H} {c R C M E b : ℝ} {J k N : ℕ}

theorem PhaseBounds.norm_le (h : T.PhaseBounds v (c / 2) R C M J N)
    (hc : 0 < c) (hM : 0 ≤ M) (hE : 0 ≤ E) (hk : J ≤ k) (hkN : k ≤ N)
    (hr : T.radius ≤ c / 2 * k)
    (hi : ∀ x : ℝ^2, ‖x‖ ≤ c * k → ‖v k x‖ ≤ E)
    (hb : T.comparisonConstant * E ≤ b) (ha : T.amplitudeBound (v k) b) :
    ‖v k‖ ≤ T.comparisonConstant * b + M / 4 := by
  have hc' := T.comparisonConstant_ge
  have hEb := (le_mul_of_one_le_left hE hc').trans hb
  have hb' := hE.trans hEb
  have hbb := le_mul_of_one_le_left hb' hc'
  apply (BUC.norm_le (by linarith)).mpr
  intro x
  rcases le_total ‖x‖ (c * k) with hx | hx
  · exact (hi x hx).trans (by linarith)
  obtain ⟨r, hr', θ, rfl⟩ := exists_polarPoint x
  rw [norm_polarPoint, abs_of_nonneg hr'] at hx
  have hh : c / 2 * k ≤ r := (mul_le_mul_of_nonneg_right (half_le_self hc.le)
    (Nat.cast_nonneg k)).trans hx
  exact (h k hk hkN r hh θ).1.trans (add_le_add
    (mul_le_mul_of_nonneg_left (ha r (hr.trans hh) θ) (zero_le_one.trans hc')) le_rfl)

private theorem abs_le_abs_sub_add_abs (x y : ℝ) : |x| ≤ |x - y| + |y| := norm_le_norm_sub_add x y

theorem PhaseBounds.step (h : T.PhaseBounds v (c / 2) R C M J N)
    (hc : 0 < c) (hM : 0 ≤ M) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hk : J ≤ k) (hkN : k < N)
    (hr : T.radius + T.reconstruction.radius + s.phaseSpeed * rotationPeriod ω₀ ≤ c / 2 * k)
    (hu : ∀ j ≤ N, ‖v j‖ ≤ T.threshold)
    (hi : ∀ x : ℝ^2, ‖x‖ ≤ c * ↑(k + 1) → ‖v (k + 1) x‖ ≤ E)
    (hb : T.comparisonConstant * E ≤ b) (ha : T.amplitudeBound (v k) b)
    {d : ℝ} (hd : ∀ r ≥ T.radius, ∀ θ, ‖T.coefficients (v k) r θ‖ ≤ d)
    (hmax : ∀ P : PlanarQuadratic, ‖P‖ ≤ d → ∀ m : ℝ,
      (∀ z : ℝ × ℝ, ‖z‖ ≤ R → |P.eval z| ≤ m) →
      |P.value + rotationPeriod ω₀ * g.phaseRate P| ≤ m) :
    T.amplitudeBound (v (k + 1)) (b + (2 * C * (k : ℝ) ^ (-(7 / 6) : ℝ)) * M) := by
  intro ρ hρ θ
  rcases le_total (ρ + T.reconstruction.radius) (c * ↑(k + 1)) with hh | hh
  · exact (T.amplitude_le_on_disk (hu _ hkN) hρ θ hi hh).trans
      (((mul_le_mul_of_nonneg_right T.reconstruction_le hE).trans hb).trans
        (le_add_of_nonneg_right (by positivity)))
  let r := ρ - s.phaseSpeed * rotationPeriod ω₀
  have h₀ := T.radius_ge
  have h₁ := T.reconstruction.radius_nonneg
  have h₂ := mul_pos s.phaseSpeed_pos (rotationPeriod_pos ω₀)
  have hr' : c / 2 * k ≤ r := by
    rw [Nat.cast_add, Nat.cast_one] at hh
    dsimp only [r]
    linarith
  have hr₀ : T.radius ≤ r := by linarith
  obtain ⟨hspace, htime⟩ := (h k hk hkN.le r hr' θ).2
  let e := C * (k : ℝ) ^ (-(7 / 6) : ℝ) * M
  have he := htime hkN
  rw [show r + s.phaseSpeed * rotationPeriod ω₀ = ρ from sub_add_cancel _ _] at he
  have hz := hmax _ (hd r hr₀ θ) (b + e) (fun z hz ↦ by
    obtain ⟨a, hα, φ, hφ⟩ := hspace z hz
    rw [abs_sub_comm] at hφ
    exact (abs_le_abs_sub_add_abs _ _).trans ((add_le_add hφ (ha a hα φ)).trans_eq (add_comm _ _)))
  exact (abs_le_abs_sub_add_abs _ _).trans ((add_le_add he hz).trans_eq (by unfold e; ring))
end

/-! Uniform comparison inequalities for small return orbits. -/
def HasPhaseComparison (c : ℝ) : Prop :=
  ∃ J : ℕ, ∃ e : ℕ → ℝ, Summable e ∧ (∀ k, 0 ≤ e k) ∧ ∃ δ > 0, δ ≤ T.threshold ∧
    ∀ E ≥ 0, ∀ v, hs.IsReturnOrbit hp hw hf v → ∀ N : ℕ, ∀ M ∈ Ioc 0 δ,
    (∀ k ≤ N, ‖v k‖ ≤ M) → (∀ k ≤ N, ∀ x : ℝ^2, ‖x‖ ≤ c * k → ‖v k x‖ ≤ E) →
    ∀ k ≥ J, k ≤ N → ∀ b ≥ T.comparisonConstant * E, T.amplitudeBound (v k) b →
      ‖v k‖ ≤ T.comparisonConstant * b + M / 4 ∧
      (k < N → T.amplitudeBound (v (k + 1)) (b + e k * M))

theorem comparison_of_estimates (h : T.HasPhaseEstimates hf) {c : ℝ} (hc : 0 < c) :
    T.HasPhaseComparison hf c := by
  obtain ⟨R, hR, d, hd, hmax⟩ := phase_maximum_parameters s g
  obtain ⟨C, hC, ε, hε, J, hest⟩ := h (c / 2) (half_pos hc) R hR
  let S := T.radius + T.reconstruction.radius + s.phaseSpeed * rotationPeriod ω₀
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (S / (c / 2))
  have hs' (k : ℕ) (hk : K₀ ≤ k) : S ≤ c / 2 * k := by
    rw [mul_comm]
    exact (div_le_iff₀ (half_pos hc)).mp (hK₀.le.trans (Nat.cast_le.mpr hk))
  have hS : T.radius ≤ S := le_add_of_le_of_nonneg
    (le_add_of_nonneg_right T.reconstruction.radius_nonneg)
    (mul_nonneg s.phaseSpeed_pos.le (rotationPeriod_pos ω₀).le)
  have hc' : 0 < T.comparisonConstant := zero_lt_one.trans_le T.comparisonConstant_ge
  let δ := min (min ε (d / T.comparisonConstant)) T.threshold
  have hδ : 0 < δ := lt_min (lt_min hε (div_pos hd hc')) T.threshold_pos
  have hd' : T.comparisonConstant * δ ≤ d := by
    rw [mul_comm]
    exact (le_div_iff₀ hc').mp ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨max J K₀, fun k ↦ 2 * C * (k : ℝ) ^ (-(7 / 6) : ℝ),
    (Real.summable_nat_rpow.mpr (by norm_num : (-(7 / 6) : ℝ) < -1)).mul_left _,
    fun k ↦ by positivity, δ, hδ, min_le_right _ _,
    fun E hE v hv N M hM hu hi k hk hkN b hb ha ↦ ?_⟩
  have hM' := hM.2.trans ((min_le_left _ _).trans (min_le_left _ _) : δ ≤ ε)
  have hphase := hest v hv N M ⟨hM.1, hM'⟩ hu
  have hsmall (j : ℕ) (hj : j ≤ N) : ‖v j‖ ≤ T.threshold :=
    (hu j hj).trans (hM.2.trans (min_le_right _ _))
  have hcoeff (r : ℝ) (hr : T.radius ≤ r) (θ : ℝ) : ‖T.coefficients (v k) r θ‖ ≤ d :=
    (T.norm_coefficients_le (hsmall k hkN) hr θ).trans ((mul_le_mul T.reconstruction_le
      ((hu k hkN).trans hM.2) (norm_nonneg _) hc'.le).trans hd')
  have hk₁ := (le_max_left _ _).trans hk
  have hk₂ := hs' k ((le_max_right _ _).trans hk)
  exact ⟨hphase.norm_le hc hM.1.le hE hk₁ hkN (hS.trans hk₂) (hi k hkN) hb ha,
    fun hk' ↦ hphase.step hc hM.1.le hC hE hk₁ hk' hk₂ hsmall (hi _ hk') hb ha hcoeff hmax⟩

/-! Reduction from nonlinear exterior stability to local estimates
for a fitted phase and its derivatives at return times. -/
theorem discrete_of_comparison {c : ℝ} (h : T.HasPhaseComparison hf c) :
    hs.HasDiscreteExteriorEstimate hp hw hf c := by
  obtain ⟨K₀, e, he, he', δ, hδ, hsmall, hcomp⟩ := h
  let I := {p : ℝ × ℝ // T.radius ≤ p.1}
  let C := T.comparisonConstant
  have hC : 0 ≤ C := zero_le_one.trans T.comparisonConstant_ge
  obtain ⟨J, _, hbound⟩ := discrete_amplitude_bound (ι := I) hC he he' K₀
  let B := hp.diffusionSemigroup.growthBound L (J * rotationPeriod ω₀)
  have hB : 1 ≤ B := hp.diffusionSemigroup.one_le_growthBound _ _
  refine ⟨B + 2 * C * (C * B), by positivity, δ, hδ, fun E hE v hv hv0 N hu hi ↦ ?_⟩
  let X := fun k ↦ ‖v k‖
  let A := fun k (i : I) ↦ |T.amplitude (v k) i.val.1 i.val.2|
  obtain ⟨m, hm, hmax⟩ := (Finset.range (N + 1)).exists_max_image X
    ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  have hm' : m ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  have hearly (k : ℕ) (_ : k ≤ N) (hk : k ≤ J) : X k ≤ B * E :=
    (hv.early_bound hk).trans (mul_le_mul_of_nonneg_left hv0 (zero_le_one.trans hB))
  have hmax' (k : ℕ) (hk : k ≤ N) : X k ≤ X m :=
    hmax k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hA (k : ℕ) (hk : k ≤ N) (i : I) : A k i ≤ C * X k :=
    T.amplitudeBound_of_norm ((hu k hk).trans hsmall) _ i.property _
  rcases (norm_nonneg (v m)).eq_or_lt with hz | hmpos
  · exact (hmax' N le_rfl).trans (hz.ge.trans (by positivity))
  have hcmp := hcomp E hE v hv N (X m) ⟨hmpos, hu m hm'⟩ hmax' hi
  have hlocal (k : ℕ) (hk : K₀ ≤ k) (hN : k ≤ N) (b : ℝ) (hb : C * E ≤ b)
      (ha : ∀ i, A k i ≤ b) := hcmp k hk hN b hb (fun r hr θ ↦ ha ⟨(r, θ), hr⟩)
  exact (hmax' N le_rfl).trans (hbound B hB E hE (X m) (norm_nonneg _) N X A
    ⟨m, hm', le_rfl⟩ hearly hA
    (fun k hk hN b hb ha ↦ (hlocal k hk hN b hb ha).1)
    (fun k hk hN b hb ha i ↦ (hlocal k hk hN.le b hb ha).2 hN _ i.property _))

theorem exterior_of_phaseEstimates (h : T.HasPhaseEstimates hf)
    (η : ℝ) (hη : 0 < η) (κ : ℝ) (hκ : 0 < κ) : hs.HasExteriorEstimate hp hw hf η κ hη.le :=
  hs.exteriorEstimate_of_discrete hp hw hf hη hκ
    (fun _ hc ↦ T.discrete_of_comparison hf (T.comparison_of_estimates hf h hc))
end PlanarComparison.FitChart
end

variable {f : H → H} {D : H →ₗ[ℝ] H}

/-! A return evaluated along the radial characteristic. -/

variable {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

theorem movingCoordinates_axis (c t : ℝ) (x : ℝ^2) :
    movingCoordinates c t (x + !₂[c * t, 0]) = euclideanPlaneCoordinates x := by
  simp [movingCoordinates]

namespace PlanarComparison
variable (q : PlanarComparison U w ω₀ m K) (hs : IsSmoothSpiral f D ω₀ m U K w)
variable {hp : IsSmoothParabolic f D} {hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w}
variable {s : BlochPhaseSplit hw hp} (g : s.GradientCorrectors)

theorem advancedFit_axis (r θ : ℝ) (P : PlanarQuadratic) (j : ℕ) (x : ℝ^2) :
    let t := (j : ℝ) * rotationPeriod ω₀
    let b := s.phaseSpeed * t
    let β := K * x 0 + (q.phase r θ + K * b) + P.value
    q.advancedFit hs g r θ P t (x + !₂[b, 0]) =
      hs.radialFrame hw (r + b) θ (x + planePhaseShift K P.value) -
      hs.radialFrame hw (r + b) θ x +
      (g.increment β P (euclideanPlaneCoordinates x) + (t * g.phaseRate P) • deriv w β) := by
  let t := (j : ℝ) * rotationPeriod ω₀
  let b := s.phaseSpeed * t
  dsimp only [advancedFit]
  rw [g.expansion_at_period (hw.rotationPeriod_phase j), movingCoordinates_axis,
    add_right_comm x !₂[b, 0], hs.radialFrame_apply, hs.radialFrame_apply, hs.radialFrame_apply,
    hs.radialFrame_apply, radialFrame_displacement, radialFrame_displacement,
    PiLp.add_apply, show !₂[b, (0 : ℝ)] 0 = b from rfl, mul_comm (g.phaseRate P)]
  rw [show K * (x 0 + b) + (q.phase r θ + P.value) =
    K * x 0 + (q.phase r θ + K * b) + P.value by ring]

include hs in
theorem exists_axis_alignment (s : BlochPhaseSplit hw hp) {b : ℝ} (hb : 0 ≤ b) :
    ∃ C ≥ 0, ∀ r ≥ 1, ∀ θ,
      ∃ d : ℝ, Periodic w d ∧ |q.phase (r + b) θ - (q.phase r θ + K * b + d)| ≤ C * r⁻¹ := by
  obtain ⟨A, hA, ha⟩ := q.exists_radialPhase_alignment hs hw s.phase_function_ne_zero
  refine ⟨A * (1 + b), by positivity, fun r hr θ ↦ ?_⟩
  obtain ⟨d, hd, he⟩ := ha r hr r le_rfl (r + b) (le_add_of_nonneg_right hb) θ θ
  rw [add_sub_cancel_left, polarPoint_add_radius, norm_sub_rev, add_sub_cancel_left,
    norm_polarPoint, abs_of_nonneg hb, div_eq_mul_inv] at he
  exact ⟨d, hd, he⟩
end PlanarComparison

/-! Scale dependent bounds on the predicted phase change. -/

namespace BlochPhaseSplit.GradientCorrectors
variable {K Ω : ℝ} {w : ℝ → H} {h : IsStableOutgoingWaveTrain f D K Ω w}
variable {hp : IsSmoothParabolic f D}
variable {s : BlochPhaseSplit h hp} (g : s.GradientCorrectors)

def advancedPolynomial (P : PlanarQuadratic) (t : ℝ) : PlanarQuadratic :=
  P.addValue (t * g.phaseRate P)

theorem exists_scaled_rate_bound (t : ℝ) :
    ∃ B ≥ 0, ∀ P : PlanarQuadratic, ∀ M a, P.Scaled M a →
      ‖t * g.phaseRate P‖ ≤ B * (M * a ^ 2) := by
  obtain ⟨A, hA, ha⟩ := g.exists_phaseRate_bound
  refine ⟨‖t‖ * A * 2, by positivity, fun P M a hP ↦ ?_⟩
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left ((ha P).trans
    (mul_le_mul_of_nonneg_left hP.remainder hA)) (norm_nonneg _)).trans_eq (by ring)

theorem exists_advancedPolynomial_bound (t : ℝ) :
    ∃ B ≥ 0, ∀ P : PlanarQuadratic, ∀ M a, P.Scaled M a →
      ‖g.advancedPolynomial P t‖ ≤ ‖P‖ + B * M := by
  obtain ⟨B, hB, hb⟩ := g.exists_scaled_rate_bound t
  refine ⟨B, hB, fun P M a hP ↦ ?_⟩
  apply (P.norm_addValue_le _).trans
  exact add_le_add le_rfl ((hb P M a hP).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hP.amplitude.1 (by nlinarith [hP.scale.1, hP.scale.2])) hB))
end BlochPhaseSplit.GradientCorrectors

namespace PlanarComparison
variable (q : PlanarComparison U w ω₀ m K)

/-! At the downstream center, the advanced approximation agrees with
the fit for the predicted polynomial to third order in the inverse scale. -/

section
variable (hs : IsSmoothSpiral f D ω₀ m U K w) {hp : IsSmoothParabolic f D}
variable {hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w} {s : BlochPhaseSplit hw hp}
variable (g : s.GradientCorrectors)

theorem exists_advancedFit_comparison (j : ℕ) (R : ℝ) :
    let t := (j : ℝ) * rotationPeriod ω₀
    let b := s.phaseSpeed * t
    ∃ C ≥ 0, ∀ r ≥ 1, ∀ θ (P : PlanarQuadratic) M a, P.Scaled M a →
    ‖P.value‖ ≤ 1 → ‖(g.advancedPolynomial P t).value‖ ≤ 1 → r⁻¹ ≤ a ^ 2 →
    ∀ x : ℝ^2, ‖x‖ ≤ R →
      ‖q.advancedFit hs g r θ P t (x + !₂[b, 0]) -
        q.spiralFit hs g (r + b) θ (g.advancedPolynomial P t) x‖ ≤ C * (M * a ^ 3) := by
  let t := (j : ℝ) * rotationPeriod ω₀
  let b := s.phaseSpeed * t
  have hb : 0 ≤ b := mul_nonneg s.phaseSpeed_pos.le
    (mul_nonneg (Nat.cast_nonneg _) (rotationPeriod_pos _).le)
  obtain ⟨A, hA, halign⟩ := q.exists_axis_alignment hs s hb
  obtain ⟨B, hB, hrate⟩ := g.exists_scaled_rate_bound t
  obtain ⟨C, hC, hc⟩ := q.exists_frame_translation_bound hs hw R
  obtain ⟨L, hL, hl⟩ := g.exists_increment_difference_bound R
  refine ⟨C * (1 + B + A) * B + L * (A + B), by positivity,
    fun r hr θ P M a hP hv hu hra x hx ↦ ?_⟩
  let u := t * g.phaseRate P
  let z := euclideanPlaneCoordinates x
  let β := K * x 0 + (q.phase r θ + K * b) + P.value
  let γ := K * x 0 + q.phase (r + b) θ + P.value
  have hm := hP.amplitude.1
  have ha := hP.scale.1
  have ha₂ : a ^ 2 ≤ a := by nlinarith [hP.scale.2]
  have hr' := hr.trans (le_add_of_nonneg_right hb)
  have hra' := (one_div_le_one_div_of_le (zero_lt_one.trans_le hr)
    (le_add_of_nonneg_right hb))
  rw [one_div, one_div] at hra'
  obtain ⟨d, hd, he⟩ := halign r hr θ
  have hdiff : |γ - (β + d)| ≤ A * a ^ 2 := by
    rw [show γ - (β + d) = q.phase (r + b) θ - (q.phase r θ + K * b + d) by
      unfold γ β; ring]
    exact he.trans (mul_le_mul_of_nonneg_left hra hA)
  have h₀ : ‖u‖ ≤ B * (M * a ^ 2) := hrate P M a hP
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (sq_nonneg a) hP.amplitude.2) hB)
  have hf := hc (r + b) hr' θ a ha (hra'.trans hra) x hx P.value u (β + d) hv hu
  dsimp only at hf
  rw [periodic_deriv hd] at hf
  have hsum : a + ‖u‖ + |γ - (β + d)| ≤ (1 + B + A) * a :=
    (add_le_add (add_le_add le_rfl (h₁.trans (mul_le_mul_of_nonneg_left ha₂ hB)))
      (hdiff.trans (mul_le_mul_of_nonneg_left ha₂ hA))).trans_eq (by ring)
  have hf' := hf.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsum hC) h₀ (norm_nonneg _)
    (by positivity))
  have hz : ‖z‖ ≤ R := by
    rw [Prod.norm_def]
    exact (max_le (PiLp.norm_apply_le x 0) (PiLp.norm_apply_le x 1)).trans hx
  have hi := hl P (hP.norm_withoutValue.trans hP.linear_le_one) z hz (γ + u) (β + d)
  rw [g.increment_period hd] at hi
  have hsum' : |γ + u - (β + d)| ≤ (A + B) * a ^ 2 := by
    rw [add_sub_right_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hdiff (by rw [← Real.norm_eq_abs]; exact h₁))
  have hi' := hi.trans (mul_le_mul (mul_le_mul_of_nonneg_left hP.norm_withoutValue hL)
    hsum' (abs_nonneg _) (by positivity))
  have hh := (norm_add_le _ _).trans (add_le_add hf' hi')
  rw [norm_sub_rev, q.advancedFit_axis]
  dsimp only [spiralFit, BlochPhaseSplit.GradientCorrectors.advancedPolynomial]
  rw [PlanarQuadratic.value_addValue, g.increment_addValue,
    ← add_assoc (K * x 0 + q.phase (r + b) θ)]
  refine le_trans ?_ (hh.trans_eq (by ring))
  exact le_of_eq (congrArg norm (by unfold β γ u z b t; abel))
end

/-! Estimating the fitted coefficients after a fixed number of returns
from spatial control at the incoming center. -/
variable {hs : IsSmoothSpiral f D ω₀ m U K w} {hp : IsSmoothParabolic f D}
variable {hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w} {s : BlochPhaseSplit hw hp}
variable (g : s.GradientCorrectors)
variable {L Q H₀ : ℝ≥0} (hf : LipschitzWith L f) (hD : LipschitzWith Q (fderiv ℝ f))
  (hH : LipschitzWith H₀ (fderiv ℝ (fderiv ℝ f)))

/-! Second order propagation of a local modulated approximation, with
a separate linear term for a bounded input error in aligned coordinates. -/

include hD hH in
theorem exists_fit_return_bound {j : ℕ} (hj : 0 < j) (R : ℝ) :
    let t := (j : ℝ) * rotationPeriod ω₀
    let b := s.phaseSpeed * t
    ∃ C ≥ 0, ∀ v, hs.IsReturnOrbit hp hw hf v → ∀ k : ℕ, ∀ r ≥ 1, ∀ θ,
    ∀ (P : PlanarQuadratic) M a, P.Scaled M a → ‖P.value‖ ≤ 1 →
    ‖(g.advancedPolynomial P t).value‖ ≤ 1 → r⁻¹ ≤ a ^ 2 →
    ∀ e : BUC (ℝ^2) H, ∀ d ≥ 0,
    (∀ x, ‖q.fitResidual hs g (v k) r θ P x -
      e (x - !₂[b, 0] + q.offset (r + b) θ)‖ ≤ d * Real.exp (6 * ‖x‖)) →
    ∀ x : ℝ^2, ‖x‖ ≤ R →
      let E := ‖BUC.scalarAction (BUC.radialWeight zero_le_one 0) e‖
      ‖q.fitResidual hs g (v (k + j)) (r + b) θ (g.advancedPolynomial P t) x -
          hw.planarReturn hp t e (x + q.offset (r + b) θ)‖ ≤
        C * (M * a ^ 3 + d + (‖v k‖ + Real.exp (2 * Real.pi / |K|) * (q.bound / (r + b)) + E) * E) := by
  let t := (j : ℝ) * rotationPeriod ω₀
  let b := s.phaseSpeed * t
  have hb₀ : 0 ≤ b := mul_nonneg s.phaseSpeed_pos.le
    (mul_nonneg (Nat.cast_nonneg _) (rotationPeriod_pos _).le)
  obtain ⟨C, hC, hc⟩ := q.exists_advancedFit_comparison hs g j R
  obtain ⟨A, hA, ha⟩ := q.exists_advancedFit_bound hs g hf hD hH hj (R + ‖!₂[b, (0 : ℝ)]‖)
  obtain ⟨B, hB, hb⟩ := q.exists_aligned_difference_bound (hs := hs) (hp := hp) (hw := hw)
    hf hD j R
  refine ⟨A + C + B, by positivity, fun v hv k r hr θ P M a hP hval hpred hr' e d hd hi x hx ↦ ?_⟩
  let V := q.alignedState hs hw (r + b) θ (v k) - e
  let z : ℝ^2 := !₂[b, 0]
  have hpoint (y : ℝ^2) :
      rotate θ (y - z) + polarPoint (r + b) θ = rotate θ y + polarPoint r θ := by
    rw [← radialFrame_displacement, show y - z + !₂[b, 0] = y from sub_add_cancel _ _]
  have hinit (y : ℝ^2) :
      ‖V (y + (q.offset (r + b) θ - z)) - hs.radialFrame hw r θ y - q.spiralFit hs g r θ P y‖ ≤
        d * Real.exp (6 * ‖y‖) := by
    rw [show y + (q.offset (r + b) θ - z) = y - z + q.offset (r + b) θ by abel,
      show V = _ from rfl, BUC.sub_apply, q.alignedState_apply, hs.radialFrame_apply,
      hs.radialFrame_apply, hpoint]
    apply le_trans _ (hi y)
    exact le_of_eq (congrArg norm (by unfold fitResidual; abel))
  have h₁ := ha r hr θ P M a hP hval hr' d hd V _ hinit (x + z)
    ((norm_add_le _ _).trans (add_le_add hx le_rfl))
  have h₂ := hb v hv k (r + b) (hr.trans (le_add_of_nonneg_right hb₀)) θ e x hx
  dsimp only at h₁ h₂ ⊢
  rw [show x + z + (q.offset (r + b) θ - z) = x + q.offset (r + b) θ by abel,
    hs.radialFrame_apply, show rotate θ (x + z) + polarPoint r θ = _ from
      radialFrame_displacement b r θ x] at h₁
  rw [q.alignedState_apply, hs.radialFrame_apply] at h₂
  have hm := hP.amplitude.1
  have hscale := hP.scale.1
  have hq := q.bound_nonneg
  have h₃ := hc r hr θ P M a hP hval hpred hr' x hx
  have he := (norm_add_le _ _).trans (add_le_add h₁
    (h₃.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd) hC)))
  rw [← add_mul] at he
  refine le_trans ?_ (((norm_add_le _ _).trans (add_le_add he h₂)).trans ?_)
  · exact le_of_eq (congrArg norm (by unfold V fitResidual; abel))
  · rw [mul_add (A + C + B), mul_assoc B]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

/-! A return estimate in units of a positive residual scale. -/

include hD hH in
theorem exists_normalized_return_bound {j : ℕ} (hj : 0 < j) (R : ℝ) :
    let t := (j : ℝ) * rotationPeriod ω₀
    let b := s.phaseSpeed * t
    ∃ C ≥ 0, ∀ v, hs.IsReturnOrbit hp hw hf v → ∀ k : ℕ, ∀ r ≥ 1, ∀ θ,
    ∀ (P : PlanarQuadratic) M a, P.Scaled M a → ‖P.value‖ ≤ 1 →
    ‖(g.advancedPolynomial P t).value‖ ≤ 1 → r⁻¹ ≤ a ^ 2 →
    ∀ d > 0, ∀ e : BUC (ℝ^2) H, ∀ B,
    ‖BUC.scalarAction (BUC.radialWeight zero_le_one 0) e‖ ≤ B →
    (∀ x, ‖q.fitResidual hs g (v k) r θ P x - (d • e) (x - !₂[b, 0] + q.offset (r + b) θ)‖ ≤
      d * a * Real.exp (6 * ‖x‖)) →
    ∀ x : ℝ^2, ‖x‖ ≤ R →
      ‖d⁻¹ • q.fitResidual hs g (v (k + j)) (r + b) θ (g.advancedPolynomial P t) x -
          hw.planarReturn hp t e (x + q.offset (r + b) θ)‖ ≤
        C * (M * a ^ 3 / d + a +
          (‖v k‖ + Real.exp (2 * Real.pi / |K|) * (q.bound / (r + b)) + d * B) * B) := by
  obtain ⟨C, hC, hc⟩ := q.exists_fit_return_bound (hs := hs) g hf hD hH hj R
  refine ⟨C, hC, fun v hv k r hr θ P M a hP hval hpred hr' d hd e B hB hi x hx ↦ ?_⟩
  have hh := hc v hv k r hr θ P M a hP hval hpred hr' (d • e) (d * a)
    (mul_nonneg hd.le hP.scale.1) hi x hx
  dsimp only at hh ⊢
  rw [map_smul, map_smul, BUC.smul_apply, norm_smul, Real.norm_of_nonneg hd.le] at hh
  have he := mul_le_mul_of_nonneg_left hB hd.le
  have hB₀ := (norm_nonneg _).trans hB
  have hs₀ := s.phaseSpeed_pos
  have ht := rotationPeriod_pos ω₀
  have hq := q.bound_nonneg
  apply le_of_mul_le_mul_left _ hd
  conv_lhs => lhs; rw [← Real.norm_of_nonneg hd.le]
  rw [← norm_smul, smul_sub, smul_inv_smul₀ hd.ne']
  apply hh.trans
  rw [mul_left_comm d C, mul_add d, mul_add d, mul_div_cancel₀ _ hd.ne', mul_left_comm d (_ + _)]
  gcongr

include hD hH in
theorem exists_predicted_return_bound {j : ℕ} (hj : 0 < j) (R : ℝ) :
    let t := (j : ℝ) * rotationPeriod ω₀
    let b := s.phaseSpeed * t
    ∃ C ≥ 0, ∀ v, hs.IsReturnOrbit hp hw hf v → ∀ k : ℕ, ∀ r ≥ 1, ∀ θ,
    ∀ (P : PlanarQuadratic) M a, P.Scaled M a → ‖P.value‖ ≤ 1 →
    ‖(g.advancedPolynomial P t).value‖ ≤ 1 → r⁻¹ ≤ a ^ 2 → ∀ d ≥ 0,
    (∀ x, ‖q.fitResidual hs g (v k) r θ P x‖ ≤ d * (1 + ‖x‖) ^ (7 / 3 : ℝ)) →
    ∀ x : ℝ^2, ‖x‖ ≤ R →
      ‖q.fitResidual hs g (v (k + j)) (r + b) θ (g.advancedPolynomial P t) x‖ ≤
        C * (M * a ^ 3 + d) := by
  obtain ⟨A, hA, ha⟩ := q.exists_fit_return_bound (hs := hs) g hf hD hH hj R
  refine ⟨A, hA, fun v hv k r hr θ P M a hP hval hu hra d hd hi x hx ↦ ?_⟩
  have he (y : ℝ^2) : ‖q.fitResidual hs g (v k) r θ P y‖ ≤ d * Real.exp (6 * ‖y‖) := by
    apply (hi y).trans
    rw [mul_comm 6, Real.exp_mul]
    apply mul_le_mul_of_nonneg_left _ hd
    exact (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg y))
      (by norm_num : (7 / 3 : ℝ) ≤ 6)).trans (Real.rpow_le_rpow (by positivity)
        (by simpa only [add_comm] using Real.add_one_le_exp ‖y‖) (by norm_num))
  simpa only [map_zero, BUC.zero_apply, sub_zero, norm_zero, mul_zero, add_zero] using
    ha v hv k r hr θ P M a hP hval hu hra 0 d hd
      (fun y ↦ by rw [BUC.zero_apply, sub_zero]; exact he y) x hx

namespace FitChart
variable {q g} (T : q.FitChart hs g)
include hD hH in
theorem exists_coefficient_return_bound {j : ℕ} (hj : 0 < j) :
    let t := (j : ℝ) * rotationPeriod ω₀
    let b := s.phaseSpeed * t
    ∃ C ≥ 0, ∀ v, hs.IsReturnOrbit hp hw hf v → ∀ k : ℕ,
    ‖v (k + j)‖ ≤ T.threshold → ∀ r ≥ T.radius, ∀ θ,
    ∀ (P : PlanarQuadratic) M a, P.Scaled M a → ‖P‖ ≤ 1 →
    ‖g.advancedPolynomial P t‖ ≤ T.size → r⁻¹ ≤ a ^ 2 → ∀ d ≥ 0,
    (∀ x, ‖q.fitResidual hs g (v k) r θ P x‖ ≤ d * (1 + ‖x‖) ^ (7 / 3 : ℝ)) →
      ‖T.coefficients (v (k + j)) (r + b) θ - g.advancedPolynomial P t‖ ≤ C * (M * a ^ 3 + d) := by
  obtain ⟨C, hC, hc⟩ := q.exists_predicted_return_bound (hs := hs) g hf hD hH hj
    T.reconstruction.radius
  have hB := T.reconstruction.bound_nonneg
  refine ⟨2 * T.reconstruction.bound * C, by positivity,
    fun v hv k hk r hr θ P M a hP hval hu hra d hd hi ↦ ?_⟩
  have hr' := hr.trans (le_add_of_nonneg_right (mul_nonneg s.phaseSpeed_pos.le
    (mul_nonneg (Nat.cast_nonneg j) (rotationPeriod_pos ω₀).le)))
  rw [mul_assoc (2 * T.reconstruction.bound)]
  exact (T.fits_coefficients hk hr' θ).compare hr' hu
    (hc v hv k r (T.radius_ge.trans hr) θ P M a hP (P.norm_value_le.trans hval)
      ((g.advancedPolynomial P _).norm_value_le.trans (hu.trans T.size_le)) hra d hd hi)
end FitChart
end PlanarComparison

namespace PlanarComparison.FitChart
variable {q : PlanarComparison U w ω₀ m K} {hs : IsSmoothSpiral f D ω₀ m U K w}
variable {hp : IsSmoothParabolic f D}
variable {hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w}
variable {s : BlochPhaseSplit hw hp} {g : s.GradientCorrectors} (T : q.FitChart hs g)
variable {L Q H₀ : ℝ≥0} (hf : LipschitzWith L f) (hD : LipschitzWith Q (fderiv ℝ f))
  (hH : LipschitzWith H₀ (fderiv ℝ (fderiv ℝ f)))

variable {ι : Type*} {l : Filter ι} {v : ι → ℕ → BUC (ℝ^2) H} {k : ι → ℕ} {r θ d M a : ι → ℝ}
variable {P : ι → PlanarQuadratic} {j : ℕ}

/-! A family of local approximations at the incoming end of a fixed
return interval. The cubic error must be small on the residual scale. -/
structure IncomingFit (l : Filter ι) (v : ι → ℕ → BUC (ℝ^2) H) (k : ι → ℕ)
    (r θ d : ι → ℝ) (j : ℕ) (P : ι → PlanarQuadratic) (M a : ι → ℝ) : Prop where
  orbit : ∀ᶠ i in l, hs.IsReturnOrbit hp hw hf (v i)
  far : Tendsto r l atTop
  initial : Tendsto (fun i ↦ ‖v i (k i)‖) l (𝓝 0)
  terminal : Tendsto (fun i ↦ ‖v i (k i + j)‖) l (𝓝 0)
  small : Tendsto (fun i ↦ ‖P i‖) l (𝓝 0)
  amplitude : Tendsto M l (𝓝 0)
  inverseScale : Tendsto a l (𝓝 0)
  residualScale : Tendsto d l (𝓝 0)
  cubic : Tendsto (fun i ↦ M i * a i ^ 3 / d i) l (𝓝 0)
  bound : ∀ᶠ i in l, 0 < d i ∧ 0 < a i ∧ (P i).Scaled (M i) (a i) ∧ (r i)⁻¹ ≤ a i ^ 2 ∧
    ∀ x, ‖q.fitResidual hs g (v i (k i)) (r i) (θ i) (P i) x‖ ≤
      d i * (1 + ‖x‖) ^ (7 / 3 : ℝ)

namespace IncomingFit
variable {hf} (h : IncomingFit (q := q) (hs := hs) (g := g) hf l v k r θ d j P M a)
include h

theorem advanced_small (t : ℝ) : Tendsto (fun i ↦ ‖g.advancedPolynomial (P i) t‖) l (𝓝 0) := by
  obtain ⟨C, _, hc⟩ := g.exists_advancedPolynomial_bound t
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (h.bound.mono fun i hi ↦ hc (P i) (M i) (a i) hi.2.2.1) ?_
  simpa using h.small.add (h.amplitude.const_mul C)

theorem coefficient_small (b : ℝ) :
    Tendsto (fun i ↦ ‖T.coefficients (v i (k i + j)) (r i + b) (θ i)‖) l (𝓝 0) := by
  have hr := tendsto_atTop_add_const_right l b h.far
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g := fun i ↦ 2 * T.reconstruction.bound * ‖v i (k i + j)‖) ?_ ?_
  · filter_upwards [hr.eventually (eventually_ge_atTop T.radius),
      h.terminal.eventually (gt_mem_nhds T.threshold_pos)] with i hi hu
    exact T.norm_coefficients_le hu.le hi _
  · simpa only [mul_zero] using! h.terminal.const_mul (2 * T.reconstruction.bound)

include hD hH in
theorem coefficient_difference (hj : 0 < j) :
    let t := (j : ℝ) * rotationPeriod ω₀
    let b := s.phaseSpeed * t
    ∃ C ≥ 0, ∀ᶠ i in l,
      ‖g.advancedPolynomial (P i) t - T.coefficients (v i (k i + j)) (r i + b) (θ i)‖ ≤ C * d i := by
  let t := (j : ℝ) * rotationPeriod ω₀
  obtain ⟨C, hC, hc⟩ := T.exists_coefficient_return_bound hf hD hH hj
  refine ⟨C * 2, by positivity, ?_⟩
  filter_upwards [h.orbit, h.far.eventually (eventually_ge_atTop T.radius),
    h.terminal.eventually (gt_mem_nhds T.threshold_pos), h.bound,
    h.small.eventually (gt_mem_nhds zero_lt_one),
    (h.advanced_small t).eventually (gt_mem_nhds T.size_pos),
    h.cubic.eventually (gt_mem_nhds zero_lt_one)] with i hv hr hu hi hp' ht h₃
  obtain ⟨hd, _, hP, ha, he⟩ := hi
  rw [norm_sub_rev]
  apply (hc (v i) hv (k i) hu.le (r i) hr (θ i) (P i) (M i) (a i) hP hp'.le ht.le ha
    (d i) hd.le he).trans
  rw [mul_assoc C, two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add ((div_le_one hd).mp h₃.le) le_rfl) hC
end IncomingFit

/-! Transporting the incoming fitting error, normalized on its own
scale. The cutoff and incoming data are independent of the output radius. -/

namespace IncomingFit
variable {hf} (h : IncomingFit (q := q) (hs := hs) (g := g) hf l v k r θ d j P M a)
include h

theorem exists_truncation (b : ℝ) :
    ∃ e : ι → BUC (ℝ^2) H, ∀ᶠ i in l,
      ‖BUC.scalarAction (BUC.radialWeight zero_le_one 0) (e i)‖ ≤
        residualBound K * 27 * Real.exp ‖!₂[b, (0 : ℝ)]‖ ∧
      (∀ y, ‖e i y‖ ≤ residualBound K * (1 + ‖y + !₂[b, 0]‖) ^ (7 / 3 : ℝ)) ∧
      ∀ x, ‖q.fitResidual hs g (v i (k i)) (r i) (θ i) (P i) x -
          (d i • e i) (x - !₂[b, 0] + q.offset (r i + b) (θ i))‖ ≤
        d i * a i * Real.exp (6 * ‖x‖) := by
  obtain ⟨S, hS, hbound⟩ := h.bound.exists_mem
  have he := fun i (hi : i ∈ S) ↦ q.exists_truncated_residual (hs := hs) g
    (v i (k i)) (r i) (θ i) (P i) (hbound i hi).1
    (hbound i hi).2.2.2.2 b (hbound i hi).2.1
  choose! e he using he
  exact ⟨e, eventually_of_mem hS he⟩

include hD hH in
theorem exists_transported_error (hj : 0 < j) :
    let t := (j : ℝ) * rotationPeriod ω₀
    let b := s.phaseSpeed * t
    ∃ e : ι → BUC (ℝ^2) H,
      (∀ᶠ i in l, ∀ y, ‖e i y‖ ≤ residualBound K * (1 + ‖y + !₂[b, 0]‖) ^ (7 / 3 : ℝ)) ∧
      ∀ R : ℝ, ∀ ε > 0, ∀ᶠ i in l, ∀ x : ℝ^2, ‖x‖ ≤ R →
        ‖(d i)⁻¹ • q.fitResidual hs g (v i (k i + j)) (r i + b) (θ i)
            (g.advancedPolynomial (P i) t) x -
          hw.planarReturn hp t (e i) (x + q.offset (r i + b) (θ i))‖ ≤ ε := by
  let t := (j : ℝ) * rotationPeriod ω₀
  let b := s.phaseSpeed * t
  obtain ⟨e, he⟩ := h.exists_truncation b
  refine ⟨e, he.mono (fun _ hi ↦ hi.2.1), fun R ε hε ↦ ?_⟩
  obtain ⟨C, _, hc⟩ := q.exists_normalized_return_bound (hs := hs) g hf hD hH hj R
  let A := residualBound K * 27 * Real.exp ‖!₂[b, (0 : ℝ)]‖
  have hr := (tendsto_atTop_add_const_right l b h.far).const_div_atTop q.bound
  have ht := ((h.cubic.add h.inverseScale).add
    (((h.initial.add (hr.const_mul (Real.exp (2 * Real.pi / |K|)))).add
      (h.residualScale.mul_const A)).mul_const A)).const_mul C
  simp only [zero_mul, mul_zero, add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε), he, h.orbit, h.bound,
    h.far.eventually (eventually_ge_atTop 1), h.small.eventually (gt_mem_nhds zero_lt_one),
    (h.advanced_small t).eventually (gt_mem_nhds zero_lt_one)] with i hi he' hv hbound hr' hp' hQ
  intro x hx
  obtain ⟨hd, _, hP, ha, _⟩ := hbound
  exact (hc (v i) hv (k i) (r i) hr' (θ i) (P i) (M i) (a i) hP
    ((P i).norm_value_le.trans hp'.le) ((g.advancedPolynomial _ _).norm_value_le.trans hQ.le)
    ha _ hd _ _ he'.1 he'.2.2 x hx).trans hi.le
end IncomingFit
end PlanarComparison.FitChart

/-! Linearization of the difference between two nearby fits in units
of the residual scale. -/

namespace PlanarComparison
variable (q : PlanarComparison U w ω₀ m K) {hs : IsSmoothSpiral f D ω₀ m U K w}
variable {hp : IsSmoothParabolic f D} {hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w}
variable {s : BlochPhaseSplit hw hp} (g : s.GradientCorrectors)

theorem quadraticPhase_smul (β : ℝ) (P : PlanarQuadratic) (x : ℝ^2) (u : ℝ) :
    s.quadraticPhase β (u • P) x = u • s.quadraticPhase β P x := by
  dsimp only [BlochPhaseSplit.quadraticPhase, BlochPhaseSplit.phaseJet]
  rw [PlanarQuadratic.eval_smul, PlanarQuadratic.first_smul, PlanarQuadratic.smul_def]
  module

theorem normalized_spiralFit_difference {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l atTop) (θ : ι → ℝ) {P Q : ι → PlanarQuadratic}
    (hP : Tendsto (fun i ↦ ‖P i‖) l (𝓝 0)) (hQ : Tendsto (fun i ↦ ‖Q i‖) l (𝓝 0))
    {d : ι → ℝ} (hd : ∀ᶠ i in l, 0 < d i)
    (he : ∃ C ≥ 0, ∀ᶠ i in l, ‖P i - Q i‖ ≤ C * d i)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x : ℝ^2, ‖x‖ ≤ R →
      ‖(d i)⁻¹ • (q.spiralFit hs g (r i) (θ i) (P i) x - q.spiralFit hs g (r i) (θ i) (Q i) x) -
        s.quadraticPhase (q.phase (r i) (θ i)) ((d i)⁻¹ • (P i - Q i)) x‖ ≤ ε := by
  obtain ⟨C, hC, hc⟩ := he
  have hc' : 0 < ε / (C + 1) := by positivity
  obtain ⟨δ, hδ, _, h⟩ := q.eventually_spiralFit_linearization hs g R hc'
  filter_upwards [hd, hc, hr.eventually h, hP.eventually (gt_mem_nhds hδ),
    hQ.eventually (gt_mem_nhds hδ)] with i hi hi' hh hp' hq'
  intro x hx
  rw [quadraticPhase_smul, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hi.le,
    inv_mul_le_iff₀ hi]
  apply (hh (θ i) (P i) (Q i) hp'.le hq'.le x hx).trans
  have he' := hi'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hi.le)
  exact (mul_le_mul_of_nonneg_left he' hc'.le).trans_eq (by
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_comm])

namespace FitChart
variable {q g} (T : q.FitChart hs g)

def residual (u : BUC (ℝ^2) H) (r θ : ℝ) := q.fitResidual hs g u r θ (T.coefficients u r θ)

theorem read_residual {u : BUC (ℝ^2) H} (hu : ‖u‖ ≤ T.threshold)
    {r : ℝ} (hr : T.radius ≤ r) (θ : ℝ) (a : ℝ) :
    T.reconstruction.read (q.phase r θ) (a • T.residual u r θ) = 0 := by
  have he : T.reconstruction.read (q.phase r θ) (T.residual u r θ) = 0 :=
    (T.fits_coefficients hu hr θ).2
  rw [map_smul, he, smul_zero]
end FitChart
end PlanarComparison

/-! The normalized downstream residual is, up to a corrected quadratic,
a planar linear return on each fixed observation window. -/

namespace PlanarComparison.FitChart
variable {q : PlanarComparison U w ω₀ m K} {hs : IsSmoothSpiral f D ω₀ m U K w}
variable {hp : IsSmoothParabolic f D}
variable {hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w}
variable {s : BlochPhaseSplit hw hp} {g : s.GradientCorrectors} (T : q.FitChart hs g)
variable {L Q H₀ : ℝ≥0} (hf : LipschitzWith L f) (hD : LipschitzWith Q (fderiv ℝ f))
  (hH : LipschitzWith H₀ (fderiv ℝ (fderiv ℝ f)))

variable {ι : Type*} {l : Filter ι} {v : ι → ℕ → BUC (ℝ^2) H} {k : ι → ℕ} {r θ d M a : ι → ℝ}
variable {P : ι → PlanarQuadratic} {j : ℕ}

namespace IncomingFit
variable {hf} (h : IncomingFit (q := q) (hs := hs) (g := g) hf l v k r θ d j P M a)
include h

include hD hH in
theorem exists_residual_prediction (hj : 0 < j) :
    let t := (j : ℝ) * rotationPeriod ω₀
    let b := s.phaseSpeed * t
    ∃ e : ι → BUC (ℝ^2) H,
      (∀ᶠ i in l, ∀ y, ‖e i y‖ ≤ residualBound K * (1 + ‖y + !₂[b, 0]‖) ^ (7 / 3 : ℝ)) ∧
      ∀ R : ℝ, ∀ ε > 0, ∀ᶠ i in l, ∃ Q : PlanarQuadratic, ∀ x : ℝ^2, ‖x‖ ≤ R →
        ‖(d i)⁻¹ • T.residual (v i (k i + j)) (r i + b) (θ i) x -
          s.quadraticPhase (q.phase (r i + b) (θ i)) Q x -
          hw.planarReturn hp t (e i) (x + q.offset (r i + b) (θ i))‖ ≤ ε := by
  let t := (j : ℝ) * rotationPeriod ω₀
  let b := s.phaseSpeed * t
  obtain ⟨e, he, ha⟩ := h.exists_transported_error hD hH hj
  refine ⟨e, he, fun R ε hε ↦ ?_⟩
  have hε' : 0 < ε / 2 := by positivity
  have hr := tendsto_atTop_add_const_right l b h.far
  have hd := h.bound.mono fun _ hi ↦ hi.1
  have hc := q.normalized_spiralFit_difference (hs := hs) g hr θ (h.advanced_small t)
    (h.coefficient_small T b) hd (h.coefficient_difference T hD hH hj) R hε'
  filter_upwards [ha R _ hε', hc] with i hi hfit
  let Q := T.coefficients (v i (k i + j)) (r i + b) (θ i)
  refine ⟨(d i)⁻¹ • (g.advancedPolynomial (P i) t - Q), fun x hx ↦ ?_⟩
  have hh := (norm_add_le _ _).trans (add_le_add (hi x hx) (hfit x hx))
  refine le_trans ?_ (hh.trans_eq (add_halves ε))
  exact le_of_eq (congrArg norm (by
    dsimp only [residual, fitResidual, Q, b, t]
    simp only [smul_sub]
    abel))
end IncomingFit
end PlanarComparison.FitChart
end SpiralWave
