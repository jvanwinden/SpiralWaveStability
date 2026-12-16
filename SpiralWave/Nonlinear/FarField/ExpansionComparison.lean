/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Linear.FarField.QuadraticPhaseReconstruction

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {K Ω : ℝ} {w : ℝ → H}
variable {h : IsStableOutgoingWaveTrain f D K Ω w} {hp : IsSmoothParabolic f D}

/-! Differentiated corrector equations for the quadratic reaction terms. -/
theorem hasDerivAt_profileOperator (h : IsStableOutgoingWaveTrain f D K Ω w)
    (hp : IsSmoothParabolic f D) {v : ℝ → H} (hv : ContDiff ℝ ∞ v) (θ : ℝ) :
    HasDerivAt (profileOperator f D K Ω w v)
      (profileOperator f D K Ω w (deriv v) θ +
        fderiv ℝ (fderiv ℝ f) (w θ) (deriv w θ) (v θ)) θ := by
  have hd : ContDiff ℝ ∞ (deriv v) := hv.deriv'
  have hdd : ContDiff ℝ ∞ (deriv (deriv v)) := hd.deriv'
  have h₁ := (hd.differentiable (by simp) θ).hasDerivAt
  have h₂ := (hdd.differentiable (by simp) θ).hasDerivAt
  have hf : ContDiff ℝ ∞ (fderiv ℝ f) := hp.smooth.fderiv_right (by simp)
  have hc := (hf.differentiable (by simp) (w θ)).hasFDerivAt.comp_hasDerivAt θ
    (h.smooth.differentiable (by simp) θ).hasDerivAt
  have ha := ((D.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ h₂).const_smul (K ^ 2)).add
    (h₁.const_smul Ω)
  have hb := hc.clm_apply (hv.differentiable (by simp) θ).hasDerivAt
  apply (ha.add hb).congr_deriv
  dsimp only [profileOperator, Function.comp_apply]
  rw [add_assoc (_ + _), add_comm (fderiv ℝ f (w θ) (deriv v θ))]
  rfl

theorem IsStableOutgoingWaveTrain.profileOperator_second
    (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D) (θ : ℝ) :
    profileOperator f D K Ω w (deriv (deriv w)) θ =
      -fderiv ℝ (fderiv ℝ f) (w θ) (deriv w θ) (deriv w θ) := by
  have he := (hasDerivAt_profileOperator h hp (v := deriv w) h.smooth.deriv' θ).deriv
  rw [show profileOperator f D K Ω w (deriv w) = fun _ ↦ 0 from
    funext (h.profileOperator_deriv hp), deriv_const] at he
  exact eq_neg_of_add_eq_zero_left he.symm

namespace BlochPhaseSplit
variable (s : BlochPhaseSplit h hp)

theorem firstProfile_deriv_equation (θ : ℝ) :
    profileOperator f D K Ω w (deriv s.firstProfile) θ =
      -(2 * K) • D (deriv (deriv (deriv w)) θ) - s.phaseSpeed • deriv (deriv w) θ -
        fderiv ℝ (fderiv ℝ f) (w θ) (deriv w θ) (s.firstProfile θ) := by
  have hd : ContDiff ℝ ∞ (deriv w) := h.smooth.deriv'
  have hdd : ContDiff ℝ ∞ (deriv (deriv w)) := hd.deriv'
  have h₁ := (hd.differentiable (by simp) θ).hasDerivAt
  have h₂ := (hdd.differentiable (by simp) θ).hasDerivAt
  have ha := ((D.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ h₂).const_smul (-(2 * K))).sub
    (h₁.const_smul s.phaseSpeed)
  have he := (hasDerivAt_profileOperator h hp s.firstProfile_contDiff θ).deriv
  rw [show profileOperator f D K Ω w s.firstProfile = fun z ↦
    -(2 * K) • D (deriv (deriv w) z) - s.phaseSpeed • deriv w z from
    funext s.firstProfile_equation] at he
  exact eq_sub_of_add_eq (he.symm.trans ha.deriv)
end BlochPhaseSplit

/-! Quadratic corrections in the two components of the phase gradient.
The scalar coefficients come from the periodic solvability condition. -/

namespace BlochPhaseSplit
variable (s : BlochPhaseSplit h hp)

def longitudinalGradientSource (θ : ℝ) : H :=
  -D (deriv (deriv w) θ) - (2 * K) • D (deriv (deriv s.firstProfile) θ) -
    s.phaseSpeed • deriv s.firstProfile θ -
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) (w θ) (s.firstProfile θ) (s.firstProfile θ)

theorem longitudinalGradientSource_contDiff : ContDiff ℝ ∞ s.longitudinalGradientSource := by
  have hw : ContDiff ℝ ∞ (deriv w) := h.smooth.deriv'
  have hu : ContDiff ℝ ∞ (deriv s.firstProfile) := s.firstProfile_contDiff.deriv'
  have hf : ContDiff ℝ ∞ (fderiv ℝ f) := hp.smooth.fderiv_right (by simp)
  have hf' : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := hf.fderiv_right (by simp)
  exact ((((D.toContinuousLinearMap.contDiff.comp hw.deriv').neg).sub
    ((D.toContinuousLinearMap.contDiff.comp hu.deriv').const_smul (2 * K))).sub (hu.const_smul s.phaseSpeed)).sub
    ((((hf'.comp h.smooth).clm_apply s.firstProfile_contDiff).clm_apply
      s.firstProfile_contDiff).const_smul (1 / 2 : ℝ))

theorem longitudinalGradientSource_period {d : ℝ} (hd : Periodic w d) :
    Periodic s.longitudinalGradientSource d := by
  intro θ
  unfold longitudinalGradientSource
  rw [periodic_deriv (periodic_deriv hd), periodic_deriv (periodic_deriv (s.firstProfile_period hd)),
    periodic_deriv (s.firstProfile_period hd), hd, s.firstProfile_period hd]

structure GradientCorrectors where
  bxx : ℝ
  byy : ℝ
  nx : ℝ → H
  ny : ℝ → H
  smooth_x : ContDiff ℝ ∞ nx
  smooth_y : ContDiff ℝ ∞ ny
  periodic_x : Periodic nx (2 * Real.pi)
  periodic_y : Periodic ny (2 * Real.pi)
  equation_x : ∀ θ, profileOperator f D K Ω w nx θ =
    s.longitudinalGradientSource θ + bxx • deriv w θ
  equation_y : ∀ θ, profileOperator f D K Ω w ny θ =
    -D (deriv (deriv w) θ) + byy • deriv w θ

theorem exists_gradientCorrectors : Nonempty s.GradientCorrectors := by
  obtain ⟨a, nx, hnx, hpx, hx⟩ := s.exists_real_profile_solution
    s.longitudinalGradientSource_contDiff (s.longitudinalGradientSource_period h.periodic)
  have hw : ContDiff ℝ ∞ (deriv w) := h.smooth.deriv'
  have hd : ContDiff ℝ ∞ (fun θ ↦ -D (deriv (deriv w) θ)) := (D.toContinuousLinearMap.contDiff.comp hw.deriv').neg
  have hper : Periodic (fun θ ↦ -D (deriv (deriv w) θ)) (2 * Real.pi) :=
    fun θ ↦ congrArg (fun z ↦ -D z) (periodic_deriv (periodic_deriv h.periodic) θ)
  obtain ⟨b, ny, hny, hpy, hy⟩ := s.exists_real_profile_solution hd hper
  refine ⟨⟨-a, -b, nx, ny, hnx, hny, hpx, hpy, fun θ ↦ ?_, fun θ ↦ ?_⟩⟩
  · rw [hx, neg_smul, sub_eq_add_neg]
  · rw [hy, neg_smul, sub_eq_add_neg]

/-! Second variation of a phase with constant gradient in the moving frame. -/
def gradientVariation (θ l b : ℝ) : H := l • deriv w θ + b • s.firstProfile θ

theorem hessian_gradientVariation (θ l b : ℝ) :
    let H₀ := fderiv ℝ (fderiv ℝ f) (w θ)
    H₀ (s.gradientVariation θ l b) (s.gradientVariation θ l b) =
      l ^ 2 • H₀ (deriv w θ) (deriv w θ) +
      (2 * l * b) • H₀ (deriv w θ) (s.firstProfile θ) +
      b ^ 2 • H₀ (s.firstProfile θ) (s.firstProfile θ) := by
  have he := (hp.smooth.contDiffAt (x := w θ)).isSymmSndFDerivAt (by simp)
  simp only [gradientVariation, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    he.eq (s.firstProfile θ) (deriv w θ)]
  module
end BlochPhaseSplit

namespace BlochPhaseSplit.GradientCorrectors
variable {s : BlochPhaseSplit h hp} (g : s.GradientCorrectors)

def rate (P : PlanarQuadratic) : ℝ := g.bxx * P.dx ^ 2 + g.byy * P.dy ^ 2

def correction (θ : ℝ) (P : PlanarQuadratic) (l : ℝ) : H :=
  (l ^ 2 / 2) • deriv (deriv w) θ + (P.dx * l) • deriv s.firstProfile θ +
    P.dx ^ 2 • g.nx θ + P.dy ^ 2 • g.ny θ

def response (β : ℝ) (P : PlanarQuadratic) (t : ℝ) (x : ℝ^2) : H :=
  let θ := K * x 0 - Ω * t + β
  g.correction θ P (P.linearPart.eval (movingCoordinates s.phaseSpeed t x)) +
    (g.rate P * t) • deriv w θ

theorem response_eq (β : ℝ) (P : PlanarQuadratic) :
    g.response β P = fun t x ↦
      convectedProfile s.phaseSpeed K Ω β P.halfSquare 0 (deriv (deriv w)) t x +
      P.dx • convectedProfile s.phaseSpeed K Ω β P.linearPart 0 (deriv s.firstProfile) t x +
      P.dx ^ 2 • travelingProfile g.nx K Ω β t x +
      P.dy ^ 2 • travelingProfile g.ny K Ω β t x +
      convectedProfile s.phaseSpeed K Ω β 0 (g.rate P) (deriv w) t x := by
  funext t x
  simp only [response, correction, convectedProfile, travelingProfile, PlanarQuadratic.convected,
    PlanarQuadratic.eval_halfSquare, zero_mul, add_zero, smul_smul]
  simp [PlanarQuadratic.eval, PlanarQuadratic.zero_def]

theorem response_contDiff (β : ℝ) (P : PlanarQuadratic) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ^2 ↦ g.response β P z.1 z.2) := by
  rw [g.response_eq]
  have hd : ContDiff ℝ ∞ (deriv w) := h.smooth.deriv'
  have hdd : ContDiff ℝ ∞ (deriv (deriv w)) := hd.deriv'
  have hu : ContDiff ℝ ∞ (deriv s.firstProfile) := s.firstProfile_contDiff.deriv'
  exact ((((convectedProfile.contDiff hdd _ _ _ _ _ _).add
    ((convectedProfile.contDiff hu _ _ _ _ _ _).const_smul _)).add
    ((travelingProfile.contDiff g.smooth_x _ _ _).const_smul _)).add
    ((travelingProfile.contDiff g.smooth_y _ _ _).const_smul _)).add
    (convectedProfile.contDiff hd _ _ _ _ _ _)

theorem response_residual (β : ℝ) (P : PlanarQuadratic) (t : ℝ) (x : ℝ^2) :
    let θ := K * x 0 - Ω * t + β
    let l := P.linearPart.eval (movingCoordinates s.phaseSpeed t x)
    let v := s.gradientVariation θ l P.dx
    HasParabolicResidual D (fderiv ℝ f (w θ)) t x (g.response β P)
      ((-(1 / 2) : ℝ) • fderiv ℝ (fderiv ℝ f) (w θ) v v) := by
  have hd : ContDiff ℝ ∞ (deriv w) := h.smooth.deriv'
  have hdd : ContDiff ℝ ∞ (deriv (deriv w)) := hd.deriv'
  have hu : ContDiff ℝ ∞ (deriv s.firstProfile) := s.firstProfile_contDiff.deriv'
  have ha := convectedProfile.profile_residual hdd s.phaseSpeed K Ω β P.halfSquare 0 t x f D w
  have hb := convectedProfile.profile_residual hu s.phaseSpeed K Ω β P.linearPart 0 t x f D w
  have hc := travelingProfile.profile_residual g.smooth_x K Ω β t x f D w
  have he := travelingProfile.profile_residual g.smooth_y K Ω β t x f D w
  have hf := convectedProfile.profile_residual hd s.phaseSpeed K Ω β 0 (g.rate P) t x f D w
  dsimp only
  rw [g.response_eq]
  apply ((((ha.add (hb.smul P.dx)).add (hc.smul (P.dx ^ 2))).add
    (he.smul (P.dy ^ 2))).add hf).congr
  simp only [h.profileOperator_second hp, s.firstProfile_deriv_equation, g.equation_x,
    g.equation_y, h.profileOperator_deriv hp, s.hessian_gradientVariation,
    longitudinalGradientSource, rate, PlanarQuadratic.convected, PlanarQuadratic.eval_halfSquare,
    PlanarQuadratic.first_halfSquare, PlanarQuadratic.first_linearPart, smul_zero, zero_mul, add_zero]
  simp only [PlanarQuadratic.halfSquare, PlanarQuadratic.linearPart, PlanarQuadratic.zero_def,
    PlanarQuadratic.first, zero_mul, add_zero, zero_smul]
  module

/-! Local phase expansion about a translated wave. The constant phase
belongs to the base wave. The expansion accounts for the two first
derivatives and three second derivatives of the phase. -/
def phaseRate (P : PlanarQuadratic) : ℝ := s.linearPhaseRate P + g.rate P

def increment (θ : ℝ) (P : PlanarQuadratic) (z : ℝ × ℝ) : H :=
  s.phaseJet θ (P.eval z - P.value) (P.first z) P.dxx P.dyy +
    g.correction θ P (P.linearPart.eval z)

def expansion (β : ℝ) (P : PlanarQuadratic) (t : ℝ) (x : ℝ^2) : H :=
  let θ := K * x 0 - Ω * t + β
  g.increment θ P (movingCoordinates s.phaseSpeed t x) +
    (g.phaseRate P * t) • deriv w θ

theorem expansion_zero (β : ℝ) (P : PlanarQuadratic) (x : ℝ^2) :
    g.expansion β P 0 x = g.increment (K * x 0 + β) P (euclideanPlaneCoordinates x) := by
  simp [expansion, movingCoordinates]

theorem expansion_eq (β : ℝ) (P : PlanarQuadratic) :
    g.expansion β P = fun t x ↦ s.linearPhaseEvolution β P.withoutValue t x +
      g.response β P t x := by
  funext t x
  simp only [expansion, increment, phaseRate, linearPhaseEvolution, response, phaseJet,
    PlanarQuadratic.convected, PlanarQuadratic.eval_withoutValue,
    show P.withoutValue.first = P.first from rfl, show P.withoutValue.dxx = P.dxx from rfl,
    show P.withoutValue.dyy = P.dyy from rfl, linearPhaseRate]
  module

theorem expansion_contDiff (β : ℝ) (P : PlanarQuadratic) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ^2 ↦ g.expansion β P z.1 z.2) := by
  rw [g.expansion_eq]
  exact (s.linearPhaseEvolution_contDiff _ _).add (g.response_contDiff _ _)

theorem expansion_residual (β : ℝ) (P : PlanarQuadratic) (t : ℝ) (x : ℝ^2) :
    let θ := K * x 0 - Ω * t + β
    let l := P.linearPart.eval (movingCoordinates s.phaseSpeed t x)
    let v := s.gradientVariation θ l P.dx
    HasParabolicResidual D (fderiv ℝ f (w θ)) t x (g.expansion β P)
      ((-(1 / 2) : ℝ) • fderiv ℝ (fderiv ℝ f) (w θ) v v) := by
  rw [g.expansion_eq]
  exact ((s.linearPhaseEvolution_residual β P.withoutValue t x).add
    (g.response_residual β P t x)).congr (zero_add _)

/-! The phase expansion does not depend on the representative of a fitted
phase, including for a wave whose primitive period is shorter than 2π. -/

variable {d : ℝ}

theorem nx_period (hd : Periodic w d) : Periodic g.nx d := by
  apply h.period_of_profileOperator g.smooth_x g.periodic_x hd
  intro θ
  rw [g.equation_x, g.equation_x, s.longitudinalGradientSource_period hd, periodic_deriv hd]

theorem ny_period (hd : Periodic w d) : Periodic g.ny d := by
  apply h.period_of_profileOperator g.smooth_y g.periodic_y hd
  intro θ
  rw [g.equation_y, g.equation_y, periodic_deriv (periodic_deriv hd), periodic_deriv hd]

theorem increment_period (hd : Periodic w d) (θ : ℝ) (P : PlanarQuadratic) (z : ℝ × ℝ) :
    g.increment (θ + d) P z = g.increment θ P z := by
  unfold increment correction
  rw [s.phaseJet_period hd, periodic_deriv (periodic_deriv hd),
    periodic_deriv (s.firstProfile_period hd), g.nx_period hd, g.ny_period hd]

theorem expansion_at_period {t : ℝ} (ht : Function.Periodic w (Ω * t))
    (β : ℝ) (P : PlanarQuadratic) (x : ℝ^2) :
    g.expansion β P t x = g.increment (K * x 0 + β) P (movingCoordinates s.phaseSpeed t x) +
      (g.phaseRate P * t) • deriv w (K * x 0 + β) := by
  have he : K * x 0 - Ω * t + β = K * x 0 + β + -(Ω * t) := by ring
  dsimp only [expansion]
  rw [he, periodic_deriv ht.neg, g.increment_period ht.neg]

/-! Smooth dependence and homogeneity of the phase increment. -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def linearIncrement (s : BlochPhaseSplit h hp) (θ : ℝ) (P : PlanarQuadratic)
    (z : ℝ × ℝ) : H := s.phaseJet θ (P.eval z - P.value) (P.first z) P.dxx P.dyy

theorem linearIncrement_eq (s : BlochPhaseSplit h hp) (θ : ℝ) (P : PlanarQuadratic) (z : ℝ × ℝ) :
    linearIncrement s θ P z = (P.eval z - P.value) • deriv w θ +
      P.first z • s.firstProfile θ - P.dxx • s.longitudinalProfile θ -
      P.dyy • s.transverseProfile θ := rfl

theorem linearIncrement_contDiff (s : BlochPhaseSplit h hp)
    {θ : V → ℝ} {P : V → PlanarQuadratic} {z : V → ℝ × ℝ}
    (ht : ContDiff ℝ ∞ θ) (hP : ContDiff ℝ ∞ P) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun x ↦ linearIncrement s (θ x) (P x) (z x)) := by
  simp only [linearIncrement_eq]
  have hw : ContDiff ℝ ∞ (deriv w) := h.smooth.deriv'
  have := s.firstProfile_contDiff
  have := s.longitudinalProfile_contDiff
  have := s.transverseProfile_contDiff
  fun_prop

theorem correction_contDiff {θ : V → ℝ} {P : V → PlanarQuadratic} {l : V → ℝ}
    (ht : ContDiff ℝ ∞ θ) (hP : ContDiff ℝ ∞ P) (hl : ContDiff ℝ ∞ l) :
    ContDiff ℝ ∞ (fun x ↦ g.correction (θ x) (P x) (l x)) := by
  have hw : ContDiff ℝ ∞ (deriv w) := h.smooth.deriv'
  have hww : ContDiff ℝ ∞ (deriv (deriv w)) := hw.deriv'
  have hu : ContDiff ℝ ∞ (deriv s.firstProfile) := s.firstProfile_contDiff.deriv'
  have := g.smooth_x
  have := g.smooth_y
  unfold correction
  fun_prop

theorem increment_contDiff {θ : V → ℝ} {P : V → PlanarQuadratic} {z : V → ℝ × ℝ}
    (ht : ContDiff ℝ ∞ θ) (hP : ContDiff ℝ ∞ P) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun x ↦ g.increment (θ x) (P x) (z x)) :=
  (linearIncrement_contDiff s ht hP hz).add
    (g.correction_contDiff ht hP (PlanarQuadratic.contDiff_eval
      (PlanarQuadratic.contDiff_linearPart.comp hP) hz))

theorem increment_smul (θ : ℝ) (P : PlanarQuadratic) (z : ℝ × ℝ) (b : ℝ) :
    g.increment θ (b • P) z = b • linearIncrement s θ P z +
      b ^ 2 • g.correction θ P (P.linearPart.eval z) := by
  simp only [increment, linearIncrement, phaseJet, correction, PlanarQuadratic.linearPart_smul,
    PlanarQuadratic.eval_smul, PlanarQuadratic.first_smul]
  simp only [PlanarQuadratic.smul_def]
  module

@[simp] theorem increment_zero (θ : ℝ) (z : ℝ × ℝ) :
    g.increment θ 0 z = 0 := by simpa using g.increment_smul θ 0 z 0

def planarFit (θ : ℝ) (z : ℝ × ℝ) (P : PlanarQuadratic) : H :=
  w (θ + P.value) - w θ + g.increment (θ + P.value) P z

theorem planarFit_contDiff {θ : V → ℝ} {P : V → PlanarQuadratic} {z : V → ℝ × ℝ}
    (ht : ContDiff ℝ ∞ θ) (hz : ContDiff ℝ ∞ z) (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (fun x ↦ g.planarFit (θ x) (z x) (P x)) := by
  have ha := ht.add (PlanarQuadratic.contDiff_value.comp hP)
  exact ((h.smooth.comp ha).sub (h.smooth.comp ht)).add (g.increment_contDiff ha hP hz)

/-! A change of phase in the derivative corrections costs a factor of the
size of the nonconstant terms of the polynomial. -/
theorem increment_withoutValue (θ : ℝ) (P : PlanarQuadratic) (z : ℝ × ℝ) :
    g.increment θ P.withoutValue z = g.increment θ P z := by
  rw [increment, increment, PlanarQuadratic.eval_withoutValue,
    show P.withoutValue.value = 0 from rfl, sub_zero]
  rfl

theorem increment_addValue (θ : ℝ) (P : PlanarQuadratic) (z : ℝ × ℝ) (u : ℝ) :
    g.increment θ (P.addValue u) z = g.increment θ P z := by
  rw [← g.increment_withoutValue, PlanarQuadratic.withoutValue_addValue, g.increment_withoutValue]

theorem exists_increment_difference_bound (R : ℝ) :
    ∃ C ≥ 0, ∀ P : PlanarQuadratic, ‖P.withoutValue‖ ≤ 1 → ∀ z, ‖z‖ ≤ R → ∀ θ φ,
      ‖g.increment θ P z - g.increment φ P z‖ ≤ C * ‖P.withoutValue‖ * |θ - φ| := by
  let F : ℝ → ℝ × ℝ → PlanarQuadratic → H := fun θ z P ↦ g.increment θ P z
  have hc : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × PlanarQuadratic ↦ F z.1.1 z.1.2 z.2) :=
    g.increment_contDiff contDiff_fst.fst contDiff_snd contDiff_fst.snd
  obtain ⟨C, hC, h⟩ := periodic_family_difference (F := F) Real.two_pi_pos hc
    (fun z P θ ↦ g.increment_period h.periodic θ P z) (fun θ z ↦ g.increment_zero θ z)
    (isCompact_closedBall (0 : ℝ × ℝ) R)
  refine ⟨C, hC, fun P hP z hz θ φ ↦ ?_⟩
  rw [← g.increment_withoutValue θ P, ← g.increment_withoutValue φ P]
  exact h z (by rwa [Metric.mem_closedBall, dist_zero_right]) _ hP θ φ
end BlochPhaseSplit.GradientCorrectors

/-! Growth estimates for the first variation and the correction
quadratic in the phase gradient. -/

namespace BlochPhaseSplit
variable (s : BlochPhaseSplit h hp)

theorem exists_gradientVariation_bound :
    ∃ B ≥ 0, ∀ θ (P : PlanarQuadratic) (z : ℝ × ℝ) (R : ℝ), 1 ≤ R → ‖z‖ ≤ R →
      ‖s.gradientVariation θ (P.linearPart.eval z) P.dx‖ ≤ B * R * ‖P.linearPart‖ := by
  obtain ⟨B, hB, hb⟩ := s.exists_phaseJet_bound
  refine ⟨2 * B, by positivity, fun θ P z R hR hz ↦ ?_⟩
  have he := (hb θ (P.linearPart.shift z)).trans
    (mul_le_mul_of_nonneg_left (P.norm_shift_linearPart hR hz) hB)
  rw [show 2 * B * R * ‖P.linearPart‖ = B * (2 * R * ‖P.linearPart‖) by ring]
  simpa only [PlanarQuadratic.shift, PlanarQuadratic.first_linearPart, phaseJet,
    show P.linearPart.dxx = 0 from rfl, show P.linearPart.dyy = 0 from rfl,
    zero_smul, sub_zero] using! he
end BlochPhaseSplit

namespace BlochPhaseSplit.GradientCorrectors
variable {s : BlochPhaseSplit h hp} (g : s.GradientCorrectors)

theorem shifted_correction (θ : ℝ) (P : PlanarQuadratic) (z : ℝ × ℝ) :
    g.correction θ (P.linearPart.shift z) (P.linearPart.shift z).value =
      g.correction θ P (P.linearPart.eval z) := by
  simp [correction, PlanarQuadratic.shift, PlanarQuadratic.linearPart, PlanarQuadratic.first,
    PlanarQuadratic.second]

theorem exists_correction_bound :
    ∃ B ≥ 0, ∀ θ (P : PlanarQuadratic) (z : ℝ × ℝ) (R : ℝ), 1 ≤ R → ‖z‖ ≤ R →
      ‖g.correction θ P (P.linearPart.eval z)‖ ≤ B * R ^ 2 * ‖P.linearPart‖ ^ 2 := by
  have hd : ContDiff ℝ ∞ (deriv w) := h.smooth.deriv'
  let a := PeriodicMap.ofContinuous (𝕜 := ℝ) Real.two_pi_pos.ne' (deriv (deriv w))
    (hd.continuous_deriv (by simp)) (periodic_deriv (periodic_deriv h.periodic))
  let b := PeriodicMap.ofContinuous (𝕜 := ℝ) Real.two_pi_pos.ne' (deriv s.firstProfile)
    (s.firstProfile_contDiff.continuous_deriv (by simp)) (periodic_deriv s.firstProfile_periodic)
  let c := PeriodicMap.ofContinuous (𝕜 := ℝ) Real.two_pi_pos.ne' g.nx g.smooth_x.continuous g.periodic_x
  let d := PeriodicMap.ofContinuous (𝕜 := ℝ) Real.two_pi_pos.ne' g.ny g.smooth_y.continuous g.periodic_y
  refine ⟨4 * (‖a‖ / 2 + ‖b‖ + ‖c‖ + ‖d‖), by positivity, fun θ P z R hR hz ↦ ?_⟩
  obtain ⟨hl, hx, hy, _⟩ := (P.linearPart.shift z).norm_le_iff.mp (P.norm_shift_linearPart hR hz)
  rw [← g.shifted_correction, correction]
  repeat grw [norm_add_le]
  simp only [norm_smul, norm_div, norm_mul, norm_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  grw [hl, hx, hy, show ‖deriv (deriv w) θ‖ ≤ ‖a‖ from a.norm_apply_le θ,
    show ‖deriv s.firstProfile θ‖ ≤ ‖b‖ from b.norm_apply_le θ,
    show ‖g.nx θ‖ ≤ ‖c‖ from c.norm_apply_le θ, show ‖g.ny θ‖ ≤ ‖d‖ from d.norm_apply_le θ]
  exact le_of_eq (by ring)

/-! Quadratic growth of the phase expansion after removing its linear
gradient term. -/

theorem increment_sub_gradient (θ : ℝ) (P : PlanarQuadratic) (z : ℝ × ℝ) :
    g.increment θ P z - s.gradientVariation θ (P.linearPart.eval z) P.dx =
      s.phaseJet θ (P.quadraticPart.eval z) (P.quadraticPart.first z) P.dxx P.dyy +
        g.correction θ P (P.linearPart.eval z) := by
  rw [increment, P.eval_split, P.first_quadraticPart]
  unfold phaseJet gradientVariation firstProfile
  module

theorem exists_increment_remainder_bound :
    ∃ B ≥ 0, ∀ θ (P : PlanarQuadratic) (z : ℝ × ℝ) (R : ℝ), 1 ≤ R → ‖z‖ ≤ R →
      ‖g.increment θ P z - s.gradientVariation θ (P.linearPart.eval z) P.dx‖ ≤
        B * R ^ 2 * (‖P.quadraticPart‖ + ‖P.linearPart‖ ^ 2) := by
  obtain ⟨A, hA, ha⟩ := s.exists_phaseJet_bound
  obtain ⟨B, hB, hb⟩ := g.exists_correction_bound
  refine ⟨5 * A + B, by positivity, fun θ P z R hR hz ↦ ?_⟩
  have hq := (ha θ (P.quadraticPart.shift z)).trans
    (mul_le_mul_of_nonneg_left (P.quadraticPart.norm_shift_le_of_one_le hR hz) hA)
  rw [g.increment_sub_gradient, mul_add ((5 * A + B) * R ^ 2)]
  apply (norm_add_le _ _).trans
  apply (add_le_add hq (hb θ P z R hR hz)).trans
  rw [← mul_assoc A, ← mul_assoc A]
  gcongr <;> linarith

theorem exists_phaseRate_bound :
    ∃ B ≥ 0, ∀ P : PlanarQuadratic, ‖g.phaseRate P‖ ≤
      B * (‖P.quadraticPart‖ + ‖P.linearPart‖ ^ 2) := by
  refine ⟨(‖s.longitudinalDiffusion‖ + ‖s.transverseDiffusion‖) + (‖g.bxx‖ + ‖g.byy‖),
    by positivity, fun P ↦ ?_⟩
  unfold phaseRate linearPhaseRate rate
  repeat grw [norm_add_le]
  simp only [norm_mul, norm_pow, add_mul]
  have hq := le_add_of_nonneg_right (a := ‖P.quadraticPart‖) (sq_nonneg ‖P.linearPart‖)
  have hl := le_add_of_nonneg_left (a := ‖P.linearPart‖ ^ 2) (norm_nonneg P.quadraticPart)
  gcongr
  · exact P.quadraticPart.norm_dxx_le.trans hq
  · exact P.quadraticPart.norm_dyy_le.trans hq
  · exact (pow_le_pow_left₀ (norm_nonneg _) P.linearPart.norm_dx_le 2).trans hl
  · exact (pow_le_pow_left₀ (norm_nonneg _) P.linearPart.norm_dy_le 2).trans hl

/-! Uniform exponential majorants on finite time intervals. -/
theorem exists_expansion_bounds
    {T : ℝ} (hT : 0 ≤ T) : ∃ B ≥ 0, ∀ β (P : PlanarQuadratic) t, t ∈ Icc 0 T → ∀ x : ℝ^2,
      let l := s.gradientVariation (K * x 0 - Ω * t + β) (P.linearPart.eval (movingCoordinates s.phaseSpeed t x)) P.dx
      let a := ‖P.linearPart‖
      let b := ‖P.quadraticPart‖ + a ^ 2
      ‖g.expansion β P t x‖ ≤ B * (a + b) * Real.exp (2 * ‖x‖) ∧
      ‖l‖ ≤ B * (a + b) * Real.exp (2 * ‖x‖) ∧
      ‖g.expansion β P t x - l‖ ≤ B * b * Real.exp (2 * ‖x‖) := by
  obtain ⟨A, hA, ha⟩ := s.exists_gradientVariation_bound
  obtain ⟨C, hC, hc⟩ := g.exists_increment_remainder_bound
  obtain ⟨D', hD, hd⟩ := g.exists_phaseRate_bound
  let S := 1 + s.phaseSpeed * T
  have hS : 1 ≤ S := le_add_of_nonneg_right (mul_nonneg s.phaseSpeed_pos.le hT)
  have hS₀ := zero_le_one.trans hS
  let B := A * S + (C * S ^ 2 + D' * T * ‖h.phaseVector hp‖)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B, hB, fun β P t ht x ↦ ?_⟩
  let θ := K * x 0 - Ω * t + β
  let z := movingCoordinates s.phaseSpeed t x
  let l := s.gradientVariation θ (P.linearPart.eval z) P.dx
  let a := ‖P.linearPart‖
  let b := ‖P.quadraticPart‖ + a ^ 2
  let E := Real.exp ‖x‖
  have he : 1 ≤ E := Real.one_le_exp_iff.mpr (norm_nonneg x)
  have he' : E ≤ E ^ 2 := le_self_pow₀ he (by decide)
  have hz : ‖z‖ ≤ S * E := movingCoordinates_norm_le s.phaseSpeed_pos.le ht x
  have hR := one_le_mul_of_one_le_of_one_le hS he
  have ha₀ : 0 ≤ a := norm_nonneg _
  have hb₀ : 0 ≤ b := by unfold b; positivity
  have hl : ‖l‖ ≤ B * a * E ^ 2 := by
    calc
      _ ≤ A * (S * E) * a := ha θ P z _ hR hz
      _ = A * S * a * E := by ring
      _ ≤ B * a * E ^ 2 := by
        have hAB : A * S ≤ B := le_add_of_nonneg_right (by positivity)
        have hE := zero_le_one.trans he
        gcongr
  have hw : ‖deriv w θ‖ ≤ ‖h.phaseVector hp‖ := by
    simpa only [h.phaseVector_apply, norm_realToComplex] using (h.phaseVector hp).norm_apply_le θ
  have hr : ‖(g.phaseRate P * t) • deriv w θ‖ ≤ D' * b * T * ‖h.phaseVector hp‖ := by
    rw [norm_smul, norm_mul, Real.norm_of_nonneg ht.1]
    exact mul_le_mul (mul_le_mul (hd P) ht.2 ht.1 (by positivity)) hw
      (norm_nonneg _) (by positivity)
  have hd' : ‖g.expansion β P t x - l‖ ≤ B * b * E ^ 2 := by
    change ‖g.increment θ P z + (g.phaseRate P * t) • deriv w θ - l‖ ≤ _
    rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans
    apply (add_le_add (hc θ P z _ hR hz) hr).trans
    calc
      _ ≤ C * (S * E) ^ 2 * b + D' * b * T * ‖h.phaseVector hp‖ * E ^ 2 :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (he.trans he'))
      _ = (C * S ^ 2 + D' * T * ‖h.phaseVector hp‖) * b * E ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg hA hS₀)) hb₀) (sq_nonneg _)
  dsimp only
  rw [show Real.exp (2 * ‖x‖) = E ^ 2 by rw [two_mul, Real.exp_add, sq], mul_add B, add_mul]
  exact ⟨(norm_le_norm_sub_add _ l).trans ((add_le_add hd' hl).trans_eq (add_comm _ _)),
    hl.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hB hb₀) (sq_nonneg E))), hd'⟩

/-! Classical comparison with the moving phase expansion about an
exact solution close to the traveling wave. -/
variable {L Q H₀ : ℝ≥0} (hf : LipschitzWith L f) (hD : LipschitzWith Q (fderiv ℝ f))
  (hH : LipschitzWith H₀ (fderiv ℝ (fderiv ℝ f)))

include hf hD hH in
theorem exists_expansion_comparison {T : ℝ} (hT : 0 < T) (R : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ 0, ∀ β (P : PlanarQuadratic) M a, P.Scaled M a →
    ∀ d ≥ 0, ∀ u v : ℝ → ℝ^2 → H, IsRDESolution f D u → IsRDESolution f D v →
    (∀ t ∈ Ioc 0 T, ∀ x, ‖u t x - w (K * x 0 - Ω * t + β)‖ ≤
      A * a ^ 2 * Real.exp (2 * ‖x‖)) →
    (∀ x, ‖v 0 x - u 0 x - g.expansion β P 0 x‖ ≤ d * Real.exp (6 * ‖x‖)) →
    ∀ x, ‖x‖ ≤ R → ‖v T x - u T x - g.expansion β P T x‖ ≤ C * (M * a ^ 3 + d) := by
  obtain ⟨B, hB, hb⟩ := g.exists_expansion_bounds hT.le
  obtain ⟨C, hC, hc⟩ := hp.exists_second_variation_bound hT
    (by norm_num : (0 : ℝ) ≤ 2) R hf hD hH
  refine ⟨C * ((Q * A + H₀ * (B * 3) ^ 2) * (B * 3) + Q * (B * 3 + B * 3) * (B * 2) + 1),
    by positivity, fun β P M a hP d hd u v hu hv hw hi x hx ↦ ?_⟩
  let W := fun (t : ℝ) (x : ℝ^2) ↦ w (K * x 0 - Ω * t + β)
  let l := fun (t : ℝ) (x : ℝ^2) ↦ s.gradientVariation (K * x 0 - Ω * t + β)
    (P.linearPart.eval (movingCoordinates s.phaseSpeed t x)) P.dx
  let r := fun t x ↦ (-(1 / 2) : ℝ) • fderiv ℝ (fderiv ℝ f) (W t x) (l t x) (l t x)
  have hm := hP.amplitude.1
  have ha := hP.scale.1
  apply le_trans _ (second_variation_scaled Q.coe_nonneg H₀.coe_nonneg hA hB hC hP.amplitude ha hd)
  refine hc u v (g.expansion β P) W l r (A * a ^ 2) (by positivity)
    (B * (3 * M * a)) (by positivity) (B * (2 * M * a ^ 2)) (by positivity) d hd hu hv
    (g.expansion_contDiff β P).continuous.continuousOn
    ((g.expansion_contDiff β P).of_le (by simp)).contDiffOn
    (fun t _ y ↦ g.expansion_residual β P t y) ?_ ?_ ?_ hw ?_ ?_ T ⟨hT.le, le_rfl⟩ x hx
  · intro t ht y
    exact (hb β P t ht y).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hP.total hB) (Real.exp_pos _).le)
  · intro t ht y
    exact (hb β P t ⟨ht.1.le, ht.2⟩ y).2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hP.total hB) (Real.exp_pos _).le)
  · intro t ht y
    exact (hb β P t ⟨ht.1.le, ht.2⟩ y).2.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hP.remainder hB) (Real.exp_pos _).le)
  · norm_num
    exact hi
  · intro t _ y
    dsimp only [r]
    rw [neg_smul, neg_add_cancel, norm_zero]
    positivity
end BlochPhaseSplit.GradientCorrectors
end SpiralWave
