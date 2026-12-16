/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Nonlinear.FarField.PhaseReduction

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

section
variable {f : H → H} {D : H →ₗ[ℝ] H}

namespace BlochPhaseSplit.GradientCorrectors
variable {K Ω : ℝ} {w : ℝ → H} {h : IsStableOutgoingWaveTrain f D K Ω w}
variable {hp : IsSmoothParabolic f D}
variable {s : BlochPhaseSplit h hp} (g : s.GradientCorrectors)

/-! Expansion of the pointwise model with different orders assigned
to the linear and quadratic parts of the phase. -/
theorem exists_pointModel_affine_expansion :
    ∃ C ≥ 0, ∀ θ (P : PlanarQuadratic), P.dxx = 0 → P.dyy = 0 →
      ‖g.pointModel θ P - (s.phaseJet θ P.value P.dx P.dxx P.dyy +
        g.correction θ P P.value)‖ ≤ C * ‖P‖ ^ 3 := by
  obtain ⟨A, hA, ha⟩ := exists_periodic_cubic_remainder Real.two_pi_pos.ne' h.smooth h.periodic
  obtain ⟨B, hB, hb⟩ := exists_periodic_taylor_bound Real.two_pi_pos.ne'
    s.firstProfile_contDiff s.firstProfile_periodic
  obtain ⟨X, hX, hx⟩ := exists_periodic_lipschitz_bound Real.two_pi_pos.ne'
    g.smooth_x g.periodic_x
  obtain ⟨Y, hY, hy⟩ := exists_periodic_lipschitz_bound Real.two_pi_pos.ne'
    g.smooth_y g.periodic_y
  refine ⟨A + B + X + Y, by positivity, fun θ P hxx hyy ↦ ?_⟩
  let v := P.value
  have hv : ‖v‖ ≤ ‖P‖ := P.norm_value_le
  have h₁ := (ha θ v).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (norm_nonneg _) hv 3) hA)
  have h₂ : ‖P.dx • (s.firstProfile (θ + v) - s.firstProfile θ -
      v • deriv s.firstProfile θ)‖ ≤ B * ‖P‖ ^ 3 := by
    have hs := hb θ v
    rw [← sq_abs, ← Real.norm_eq_abs] at hs
    rw [norm_smul]
    exact (mul_le_mul P.norm_dx_le (hs.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hv 2) hB)) (norm_nonneg _) (norm_nonneg _)).trans_eq
      (by ring)
  have hc (z : ℝ) (hz : ‖z‖ ≤ ‖P‖) (f : ℝ → H) {L : ℝ} (hL : 0 ≤ L)
      (hl : ∀ a b, ‖f a - f b‖ ≤ L * |a - b|) : ‖z ^ 2 • (f (θ + v) - f θ)‖ ≤ L * ‖P‖ ^ 3 := by
    have hs := hl (θ + v) θ
    rw [add_sub_cancel_left, ← Real.norm_eq_abs] at hs
    rw [norm_smul, norm_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 2)
      (hs.trans (mul_le_mul_of_nonneg_left hv hL)) (norm_nonneg _) (sq_nonneg _)).trans_eq
        (by ring)
  have h₃ := hc _ P.norm_dx_le _ hX hx
  have h₄ := hc _ P.norm_dy_le _ hY hy
  have hh := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) ((norm_add_le _ _).trans (add_le_add h₃ h₄)))
  refine le_trans ?_ (hh.trans_eq (by ring))
  rw [g.pointModel_apply, phaseJet, correction, hxx, hyy]
  exact le_of_eq (congrArg norm (by unfold v firstProfile; module))

theorem exists_pointModel_expansion :
    ∃ C ≥ 0, ∀ θ (A B : PlanarQuadratic), A.dxx = 0 → A.dyy = 0 → ‖A‖ + ‖B‖ ≤ 1 →
      let P := A + B
      ‖g.pointModel θ P - (s.phaseJet θ P.value P.dx P.dxx P.dyy +
        g.correction θ A A.value)‖ ≤ C * (‖A‖ ^ 3 + (‖A‖ + ‖B‖) * ‖B‖) := by
  obtain ⟨D', hD, hd⟩ := g.exists_pointModel_affine_expansion
  obtain ⟨L, hL, hl⟩ := g.exists_pointModel_quadratic_difference
  refine ⟨max D' L, by positivity, fun θ A B hxx hyy hab ↦ ?_⟩
  have hh := (norm_add_le _ _).trans (add_le_add (hd θ A hxx hyy) (hl θ A B hab))
  refine le_trans ?_ (hh.trans ?_)
  · simp only [PlanarQuadratic.add_def, phaseJet, add_smul]
    exact le_of_eq (congrArg norm (by abel))
  · rw [mul_add (max D' L), mul_assoc L]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left D' L) (by positivity : 0 ≤ ‖A‖ ^ 3))
      (mul_le_mul_of_nonneg_right (le_max_right D' L) (by positivity : 0 ≤ (‖A‖ + ‖B‖) * ‖B‖))

/-! Re-expressing the derivative expansion by the value, gradient
and Hessian at the observation point. -/
theorem exists_shifted_pointModel_bound :
    ∃ C ≥ 0, ∀ θ (P : PlanarQuadratic) M a R, P.Scaled M a → 7 * M ≤ 1 →
    1 ≤ R → a * R ≤ 1 → ∀ z, ‖z‖ ≤ R →
      ‖g.increment θ P z - g.pointModel θ (P.withoutValue.shift z)‖ ≤
        C * (M ^ 2 * (a * R) ^ 3) := by
  obtain ⟨C, hC, hc⟩ := g.exists_pointModel_expansion
  refine ⟨C * 43, by positivity, fun θ P M a R hP hM hR ha z hz ↦ ?_⟩
  have hm := hP.amplitude.1
  have hab := (hP.shift_sum_le hR ha hz).trans
    ((mul_le_of_le_one_right (by positivity) ha).trans hM)
  have he := hc θ (P.linearPart.shift z) (P.quadraticPart.shift z) rfl rfl hab
  dsimp only at he
  rw [← PlanarQuadratic.add_shift, ← P.withoutValue_eq_sum, g.shifted_correction] at he
  rw [norm_sub_rev, increment, ← P.eval_withoutValue, mul_assoc C]
  exact he.trans (mul_le_mul_of_nonneg_left (hP.shift_remainder_le hR ha hz) hC)

theorem pointModel_shift (θ : ℝ) (P : PlanarQuadratic) (y z : ℝ × ℝ) :
    let δ := P.eval y - P.value
    g.pointModel θ (P.withoutValue.shift (y + z)) =
      w (θ + δ) - w θ + g.pointModel (θ + δ) ((P.shift y).withoutValue.shift z) := by
  dsimp only
  have he : θ + (P.withoutValue.shift (y + z)).value =
      θ + (P.eval y - P.value) + ((P.shift y).withoutValue.shift z).value := by
    change θ + P.withoutValue.eval (y + z) = _ + (P.shift y).withoutValue.eval z
    rw [P.eval_withoutValue, (P.shift y).eval_withoutValue, P.shift_eval]
    change θ + _ = _ + (_ - P.eval y)
    ring
  rw [g.pointModel_apply, g.pointModel_apply, he, ← PlanarQuadratic.shift_add]

  simp only [PlanarQuadratic.shift, PlanarQuadratic.withoutValue, PlanarQuadratic.first,
    PlanarQuadratic.second]
  abel

/-! A change of base point of the planar approximation. The spatial and
phase discrepancies of the two frames appear explicitly. -/
theorem exists_recentered_increment_bound :
    ∃ C ≥ 0, ∀ β γ (P : PlanarQuadratic) M a R, P.Scaled M a → 21 * M ≤ 1 →
    1 ≤ R → a * R ≤ 1 → ∀ y z u : ℝ × ℝ, ‖y‖ ≤ R → ‖z‖ ≤ R → ‖y + z‖ ≤ R → ‖u‖ ≤ R →
      let δ := P.eval y - P.value
      ‖g.increment β P u -
          (w (γ + δ) - w γ + g.increment (γ + δ) (P.shift y) z)‖ ≤
        C * (M ^ 2 * (a * R) ^ 3 + M * (a * R) * |β - γ| + M * a * ‖u - (y + z)‖) := by
  obtain ⟨A, hA, ha⟩ := g.exists_shifted_pointModel_bound
  obtain ⟨B, hB, hb⟩ := g.exists_pointModel_phase_bound
  obtain ⟨L, hL, hl⟩ := g.exists_pointModel_bounds
  refine ⟨10 * A + 7 * B + 6 * L, by positivity, fun β γ P M a R hP hM hR hR' y z u
    hy hz hyz hu ↦ ?_⟩
  let δ := P.eval y - P.value
  have hm := hP.amplitude.1
  have h₀ := hP.scale.1
  have hs (v : ℝ × ℝ) (hv : ‖v‖ ≤ R) : a * ‖v‖ ≤ 1 := (mul_le_mul_of_nonneg_left hv h₀).trans hR'
  have hsmall : 7 * M ≤ 1 := by linarith
  have hh (v : ℝ × ℝ) (hv : ‖v‖ ≤ R) : ‖P.withoutValue.shift v‖ ≤ 1 :=
    (hP.shift_withoutValue_le hR hR' hv).trans
      ((mul_le_of_le_one_right (by positivity) hR').trans hsmall)
  have h₁ := ha β P M a R hP hsmall hR hR' u hu
  have h₂ := (hb _ (hh u hu) β γ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hP.shift_withoutValue_le hR hR' hu) hB) (abs_nonneg _))
  have h₃ := (hl γ _ _ (hh u hu) (hh _ hyz)).trans (mul_le_mul_of_nonneg_left
    (hP.shift_difference_le (hs _ hu) (hs _ hyz)) hL)
  have h₄ := ha (γ + δ) (P.shift y) (3 * M) a R (hP.shifted (by linarith) (hs _ hy))
    (by linarith) hR hR' z hz
  rw [norm_sub_rev] at h₄
  rw [g.pointModel_shift] at h₃
  have he := (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂))
    ((norm_add_le _ _).trans (add_le_add h₃ h₄)))
  refine le_trans ?_ (he.trans ?_)
  · exact le_of_eq (congrArg norm (by unfold δ; abel))
  let D := 10 * A + 7 * B + 6 * L
  let X := M ^ 2 * (a * R) ^ 3
  let Y := M * (a * R) * |β - γ|
  let Z := M * a * ‖u - (y + z)‖
  have hx : 0 ≤ X := by unfold X; positivity
  have hy' : 0 ≤ Y := by unfold Y; positivity
  have hz' : 0 ≤ Z := by unfold Z; positivity
  calc
    _ = 10 * A * X + 7 * B * Y + 6 * L * Z := by unfold X Y Z; ring
    _ ≤ D * X + D * Y + D * Z :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by unfold D; linarith) hx)
        (mul_le_mul_of_nonneg_right (by unfold D; linarith) hy'))
        (mul_le_mul_of_nonneg_right (by unfold D; linarith) hz')
    _ = _ := by rw [← mul_add, ← mul_add]
end BlochPhaseSplit.GradientCorrectors

variable {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

/-! The derivative corrections in two radial frames. -/

namespace PlanarComparison
variable (q : PlanarComparison U w ω₀ m K) (hs : IsSmoothSpiral f D ω₀ m U K w)
variable {hp : IsSmoothParabolic f D} {hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w}
variable {s : BlochPhaseSplit hw hp} (g : s.GradientCorrectors)
include hs in
theorem exists_frame_increment_bound :
    ∃ C ≥ 0, ∀ {r θ ρ α : ℝ} {y : ℝ^2}, PolarDisplacement r θ ρ α y →
    ∀ S ≥ 1, 4 * S ≤ r → ∀ (P : PlanarQuadratic) M a, P.Scaled M a →
    21 * M ≤ 1 → a * S ≤ 1 → ∀ x : ℝ^2, ‖y‖ + ‖x‖ ≤ S →
      let u := y + rotate (-θ) (rotate α x)
      let Q := P.shift (euclideanPlaneCoordinates y)
      let φ := K * x 0 + q.phase ρ α
      ‖g.increment (K * u 0 + q.phase r θ + P.value) P (euclideanPlaneCoordinates u) -
        (w (φ + Q.value) - w (φ + P.value) +
          g.increment (φ + Q.value) Q (euclideanPlaneCoordinates x))‖ ≤
        C * (M ^ 2 * (a * S) ^ 3 + M * a * S ^ 3 / r) := by
  obtain ⟨A, hA, ha⟩ := q.exists_frame_phase_bound hs hw s.phase_function_ne_zero
  obtain ⟨C, hC, hc⟩ := g.exists_recentered_increment_bound
  refine ⟨C * (1 + (A + 2)), by positivity, fun {r θ ρ α y} h S hS hr P M a hP hm hscale x hx ↦ ?_⟩
  let u := y + rotate (-θ) (rotate α x)
  let Y := euclideanPlaneCoordinates y
  let Z := euclideanPlaneCoordinates x
  let V := euclideanPlaneCoordinates u
  let φ := K * x 0 + q.phase ρ α
  let β := K * u 0 + q.phase r θ + P.value
  let γ := φ + P.value
  have hr₀ : 0 < r := by linarith
  have hx' : ‖x‖ ≤ S := by linarith [norm_nonneg y]
  have hy : ‖y‖ ≤ S := by linarith [norm_nonneg x]
  have hY := (norm_plane_coordinates_le y).trans hy
  have hZ := (norm_plane_coordinates_le x).trans hx'
  have hYZ : ‖Y + Z‖ ≤ S := (norm_add_le Y Z).trans
    ((add_le_add (norm_plane_coordinates_le y) (norm_plane_coordinates_le x)).trans hx)
  have hV : ‖V‖ ≤ S := by
    apply (norm_plane_coordinates_le _).trans
    apply (norm_add_le _ _).trans
    rwa [norm_rotate, norm_rotate]
  obtain ⟨d, hd, he⟩ := ha h S hS hr x hx
  have he' : |β + d - γ| ≤ A * (S ^ 2 / r) := by
    unfold β γ
    rw [add_right_comm _ P.value, add_sub_add_right_eq_sub]
    exact he
  have hv : ‖V - (Y + Z)‖ ≤ 2 * S / r * S := (h.local_difference hr₀ x).trans (by gcongr)
  have hh := hc (β + d) γ P M a S hP hm hS hscale Y Z V hY hZ hYZ hV
  dsimp only at hh
  rw [g.increment_period hd, show γ + (P.eval Y - P.value) = φ + P.eval Y by unfold γ; ring] at hh
  have hM := hP.amplitude.1
  have h₀ := hP.scale.1
  apply hh.trans
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC
  apply le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left he'
    (by positivity : 0 ≤ M * (a * S)))) (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ M * a)))
  have hb : M * a * S ^ 2 / r ≤ M * a * S ^ 3 / r := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hS (by decide)) (by positivity)) hr₀.le
  have he₁ : 0 ≤ (A + 2) * (M ^ 2 * (a * S) ^ 3) := by positivity
  have he₂ : 0 ≤ M * a * S ^ 3 / r := by positivity
  simp only [div_eq_mul_inv] at hb he₂ ⊢
  linarith only [hb, he₁, he₂]
end PlanarComparison

/-! The contribution of the exact translations when a fit is moved
to a different observation center. -/
namespace PlanarComparison
variable (q : PlanarComparison U w ω₀ m K) (hs : IsSmoothSpiral f D ω₀ m U K w)
variable (hp : IsSmoothParabolic f D)
variable (hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w)
include hp in
theorem exists_recentered_translation_bound (R : ℝ) :
    ∃ C ≥ 0, ∀ {r θ ρ α : ℝ} {y : ℝ^2}, PolarDisplacement r θ ρ α y →
    ∀ S ≥ 1, 4 * S ≤ r → ‖y‖ ≤ S → R + 1 / |K| ≤ S →
    ∀ (P : PlanarQuadratic) M a, P.Scaled M a → ‖P.value‖ ≤ M →
    21 * M ≤ 1 → a * S ≤ 1 → r⁻¹ ≤ a ^ 2 → ∀ x : ℝ^2, ‖x‖ ≤ R →
      let u := y + rotate (-θ) (rotate α x)
      let Q := P.shift (euclideanPlaneCoordinates y)
      let φ := K * x 0 + q.phase ρ α
      ‖hs.radialFrame hw ρ α (x + planePhaseShift K Q.value) -
        hs.radialFrame hw r θ (u + planePhaseShift K P.value) -
        (w (φ + Q.value) - w (φ + P.value))‖ ≤
        C * (M * a * S ^ 3 / r) := by
  obtain ⟨A, hA, ha⟩ := hs.exists_frame_translation_difference hp hw
  let B := Real.exp (R + 1 / |K|) * q.bound / |K| * 14
  have hq := q.bound_nonneg
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨A + B, by positivity, fun {r θ ρ α y} h S hS hr hy hR P M a hP hv hm hscale hra x hx ↦ ?_⟩
  let Q := P.shift (euclideanPlaneCoordinates y)
  have hr₀ : 0 < r := by linarith
  have hρ := h.radius_lower (by linarith)
  have hρ' : 1 ≤ ρ := by linarith
  have hM := hP.amplitude.1
  have h₀ := hP.scale.1
  have hy' := (norm_plane_coordinates_le y).trans hy
  have hu : ‖Q.value‖ ≤ 1 := Q.norm_value_le.trans ((hP.norm_shift hv hS hscale
    hy').trans (by linarith))
  have hv' := hv.trans hP.amplitude.2
  have hh := ha h S hS hr hy x (by linarith) P.value hv'
  rw [norm_sub_rev] at hh
  have h₁ : ‖P.value‖ * S ^ 2 / r ^ 2 ≤ M * a * S ^ 3 / r := by
    have hh' := hra.trans (show a ^ 2 ≤ a by nlinarith [hP.scale.2])
    rw [show ‖P.value‖ * S ^ 2 / r ^ 2 = ‖P.value‖ * r⁻¹ * S ^ 2 / r by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul hv hh' (by positivity) hM) (pow_le_pow_right₀ hS (by decide))
      (sq_nonneg _) (by positivity)) hr₀.le
  have he := q.shifted_comparison hs hw hρ' α R x hx Q.value P.value hu hv'
  have h₂ : Real.exp (R + 1 / |K|) * (q.bound / ρ) / |K| * ‖Q.value - P.value‖ ≤
      B * (M * a * S ^ 3 / r) := by
    have hg := div_le_div_of_nonneg_left hq (by positivity : 0 < r / 2) hρ
    apply (mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le) (abs_nonneg K))
      (hP.norm_shift_value hS hscale hy') (norm_nonneg _) (by positivity)).trans
    calc
      _ = B * (M * a * S / r) := by unfold B; ring
      _ ≤ _ := by gcongr; exact le_self_pow₀ hS (by decide)
  have hb := (norm_add_le _ _).trans (add_le_add
    (hh.trans (mul_le_mul_of_nonneg_left h₁ hA)) (he.trans h₂))
  rw [add_mul]
  exact le_trans (le_of_eq (congrArg norm (by unfold Q; abel))) hb
end PlanarComparison

/-! Spatial comparison of the actual spiral fits at two centers. -/

namespace PlanarComparison
variable (q : PlanarComparison U w ω₀ m K) (hs : IsSmoothSpiral f D ω₀ m U K w)
variable {hp : IsSmoothParabolic f D} {hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w}
variable {s : BlochPhaseSplit hw hp} (g : s.GradientCorrectors)

def recenterError (M a r S : ℝ) :=
  M ^ 2 * (a * S) ^ 3 + M * a * S ^ 3 / r

theorem recenterError_nonneg {M a r S : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hS : 0 ≤ S) : 0 ≤ recenterError M a r S := by
  unfold recenterError
  positivity

theorem exists_spiralFit_recenter_bound (R : ℝ) :
    ∃ C ≥ 0, ∀ {r θ ρ α : ℝ} {y : ℝ^2}, PolarDisplacement r θ ρ α y →
    ∀ S ≥ 1, 4 * S ≤ r → ‖y‖ + R ≤ S → R + 1 / |K| ≤ S →
    ∀ (P : PlanarQuadratic) M a, P.Scaled M a → ‖P.value‖ ≤ M →
    21 * M ≤ 1 → a * S ≤ 1 → r⁻¹ ≤ a ^ 2 → ∀ x : ℝ^2, ‖x‖ ≤ R →
      let u := y + rotate (-θ) (rotate α x)
      let Q := P.shift (euclideanPlaneCoordinates y)
      ‖q.spiralFit hs g r θ P u - q.spiralFit hs g ρ α Q x‖ ≤ C * recenterError M a r S := by
  obtain ⟨A, hA, ha⟩ := q.exists_frame_increment_bound hs g
  obtain ⟨B, hB, hb⟩ := q.exists_recentered_translation_bound hs hp hw R
  refine ⟨A + B, by positivity, fun {r θ ρ α y} h S hS hr hy hR P M a hP hv hm hscale hra x hx ↦ ?_⟩
  have h₁ := ha h S hS hr P M a hP hm hscale x (by linarith)
  have h₂ := hb h S hS hr (by linarith [norm_nonneg x]) hR P M a hP hv hm hscale hra x hx
  have hh := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  have hM := hP.amplitude.1
  have h₀ := hP.scale.1
  refine le_trans ?_ (hh.trans ?_)
  · dsimp only [spiralFit]
    rw [hs.radialFrame_displaced hw h]
    exact le_of_eq (congrArg norm (by abel))
  · rw [add_mul A B]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hB)

namespace FitChart
variable {q hs g} (T : q.FitChart hs g)

def buffer : ℝ := 1 + T.reconstruction.radius + 1 / |K|

theorem radius_le_buffer : T.reconstruction.radius ≤ T.buffer := by
  unfold buffer
  linarith [show 0 ≤ 1 / |K| by positivity]

theorem buffer_ge : 1 ≤ T.buffer := by
  unfold buffer
  linarith [T.reconstruction.radius_nonneg, show 0 ≤ 1 / |K| by positivity]

theorem exists_coefficient_recenter_bound :
    ∃ C ≥ 0, ∀ {r θ ρ α : ℝ} {y : ℝ^2}, PolarDisplacement r θ ρ α y →
    T.radius ≤ ρ → ∀ S, ‖y‖ + T.buffer ≤ S → 4 * S ≤ r →
    ∀ (P : PlanarQuadratic) M a, P.Scaled M a → ‖P.value‖ ≤ M →
    21 * M ≤ 1 → 8 * M ≤ T.size → a * S ≤ 1 → r⁻¹ ≤ a ^ 2 →
    ∀ u : BUC (ℝ^2) H, ‖u‖ ≤ T.threshold → ∀ d ≥ 0,
    (∀ x, ‖x‖ ≤ S → ‖q.fitResidual hs g u r θ P x‖ ≤ d) →
      ‖T.coefficients u ρ α - P.shift (euclideanPlaneCoordinates y)‖ ≤
        C * (d + recenterError M a r S) := by
  obtain ⟨A, hA, ha⟩ := q.exists_spiralFit_recenter_bound hs g T.reconstruction.radius
  have hB := T.reconstruction.bound_nonneg
  refine ⟨2 * T.reconstruction.bound * (1 + A), by positivity,
    fun {r θ ρ α y} h hρ S hS hr P M a hP hv hm hm' hscale hra u hu d hd he ↦ ?_⟩
  have hS₀ : 1 ≤ S := by linarith [T.buffer_ge, norm_nonneg y]
  have hy : ‖y‖ + T.reconstruction.radius ≤ S := by linarith [T.radius_le_buffer]
  have hR : T.reconstruction.radius + 1 / |K| ≤ S := by
    unfold buffer at hS
    linarith [norm_nonneg y]
  have hM := hP.amplitude.1
  have hc := recenterError_nonneg hM hP.scale.1 (by linarith : 0 ≤ r) (zero_le_one.trans hS₀)
  have hQ := hP.norm_shift hv hS₀ hscale ((norm_plane_coordinates_le y).trans
    (by linarith [T.buffer_ge] : ‖y‖ ≤ S))
  rw [mul_assoc (2 * T.reconstruction.bound)]
  apply (T.fits_coefficients hu hρ α).compare hρ (hQ.trans hm')
  intro x hx
  let z := y + rotate (-θ) (rotate α x)
  have hz : ‖z‖ ≤ S := by
    apply (norm_add_le _ _).trans
    rw [norm_rotate, norm_rotate]
    linarith
  have hh := he z hz
  unfold fitResidual z at hh
  rw [h.frame] at hh
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hh (ha h S hS₀ hr hy hR P M a hP hv hm hscale hra x hx)).trans ?_)
  linarith [mul_nonneg hA hd]
end FitChart
end PlanarComparison
end

/-! Scale dependence of the spatial comparison error. -/

namespace PlanarComparison
open Topology

def recenterFactor (M a r : ℝ) := M + (r * a ^ 2)⁻¹

theorem recenterFactor_le {M a r : ℝ} (hM : M ≤ 1) (hr : 0 < r) (hra : r⁻¹ ≤ a ^ 2) :
    recenterFactor M a r ≤ 2 := by
  have hh : 1 ≤ r * a ^ 2 := by rw [mul_comm, ← inv_le_iff_one_le_mul₀ hr]; exact hra
  exact (add_le_add hM (inv_le_one_of_one_le₀ hh)).trans_eq (by norm_num)

theorem recenterError_le {M a r S : ℝ} (hM : 0 ≤ M) (ha : 0 < a) (hr : 0 < r)
    (hS : 1 ≤ S) (hs : a * S ≤ 1) :
    recenterError M a r S ≤ recenterFactor M a r * (M * (a * S) ^ (7 / 3 : ℝ)) := by
  have h₀ : a ≤ a * S := le_mul_of_one_le_right ha.le hS
  have h₁ : (a * S) ^ 3 ≤ (a * S) ^ (7 / 3 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (ha.trans_le h₀) hs (by norm_num)
  calc
    _ = recenterFactor M a r * (M * (a * S) ^ 3) := by
      unfold recenterError recenterFactor
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hM)
      (by unfold recenterFactor; positivity)
end PlanarComparison

variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

namespace PlanarComparison.FitChart
variable {q : PlanarComparison U w ω₀ m K} {hs : IsSmoothSpiral f D ω₀ m U K w}
variable {hp : IsSmoothParabolic f D}
variable {hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w}
variable {s : BlochPhaseSplit hw hp} {g : s.GradientCorrectors} (T : q.FitChart hs g)

/-! Scale dependent derivative and residual bounds on a radial window.
One such estimate controls the fits at all nearby centers. -/

structure Controlled (u : BUC (ℝ^2) H) (r θ M a : ℝ) : Prop where
  size : ‖T.coefficients u r θ‖ ≤ M
  derivatives : (T.coefficients u r θ).Scaled M a
  error : ∀ x, ‖T.residual u r θ x‖ ≤ M * a ^ (7 / 3 : ℝ) * (1 + ‖x‖) ^ (7 / 3 : ℝ)

variable {u : BUC (ℝ^2) H} {M a r θ : ℝ}

theorem Controlled.value_le {T : q.FitChart hs g} (h : T.Controlled u r θ M a) :
    ‖(T.coefficients u r θ).value‖ ≤ M := (T.coefficients u r θ).norm_value_le.trans h.size

theorem Controlled.error_on_ball {T : q.FitChart hs g} (h : T.Controlled u r θ M a)
    {S : ℝ} (hS : 1 ≤ S) (x : ℝ^2) (hx : ‖x‖ ≤ S) :
    ‖T.residual u r θ x‖ ≤ 8 * (M * (a * S) ^ (7 / 3 : ℝ)) := by
  have hm := h.derivatives.amplitude.1
  have ha := h.derivatives.scale.1
  have he : (2 : ℝ) ^ (7 / 3 : ℝ) ≤ 8 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (7 / 3 : ℝ) ≤ 3)).trans
    norm_num
  apply (h.error x).trans
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (show 1 + ‖x‖ ≤ 2 * S by linarith) (by norm_num : (0 : ℝ) ≤ 7 / 3)) (by positivity)).trans
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity), Real.mul_rpow ha (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ S ^ (7 / 3 : ℝ))) (by positivity : 0 ≤ M * a ^ (7 / 3 : ℝ))).trans_eq
    (by ring)

theorem exists_controlled_recenter :
    ∃ C ≥ 0, ∀ {u r θ M a}, T.Controlled u r θ M a → ‖u‖ ≤ T.threshold →
    21 * M ≤ 1 → 8 * M ≤ T.size → 0 < a → r⁻¹ ≤ a ^ 2 →
    ∀ {ρ α y}, PolarDisplacement r θ ρ α y → T.radius ≤ ρ →
    ∀ S, ‖y‖ + T.buffer ≤ S → 4 * S ≤ r → a * S ≤ 1 →
      ‖T.coefficients u ρ α - (T.coefficients u r θ).shift (euclideanPlaneCoordinates y)‖ ≤
        C * (M * (a * S) ^ (7 / 3 : ℝ)) := by
  obtain ⟨C, hC, hc⟩ := T.exists_coefficient_recenter_bound
  refine ⟨C * 10, by positivity, fun {u r θ M a} h hu hm hsize ha hra
    {ρ α y} hd hρ S hS hr hscale ↦ ?_⟩
  have hM := h.derivatives.amplitude.1
  have hS' : 1 ≤ S := by linarith [T.buffer_ge, norm_nonneg y]
  have hr₀ : 0 < r := by linarith
  apply (hc hd hρ S hS hr _ M a h.derivatives h.value_le hm hsize hscale hra _
    hu _ (by positivity : 0 ≤ 8 * (M * (a * S) ^ (7 / 3 : ℝ))) (h.error_on_ball hS')).trans
  have he := (recenterError_le hM ha hr₀ hS' hscale).trans
    (mul_le_mul_of_nonneg_right (recenterFactor_le h.derivatives.amplitude.2 hr₀ hra) (by positivity))
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left (by linarith only [he]) hC

theorem exists_local_coefficient_bound (R : ℝ) :
    ∃ C ≥ 0, ∃ S ≥ 1, ∀ {u r θ M a}, T.Controlled u r θ M a → ‖u‖ ≤ T.threshold →
    21 * M ≤ 1 → 8 * M ≤ T.size → 0 < a → r⁻¹ ≤ a ^ 2 → 4 * S ≤ r → a * S ≤ 1 →
    ∀ {ρ α y}, PolarDisplacement r θ ρ α y → ‖y‖ ≤ R → T.radius ≤ ρ ∧
      ‖T.coefficients u ρ α - (T.coefficients u r θ).shift (euclideanPlaneCoordinates y)‖ ≤
        C * (M * a ^ (7 / 3 : ℝ)) := by
  obtain ⟨C, hC, hc⟩ := T.exists_controlled_recenter
  let S := max 1 (max T.radius (R + T.buffer))
  have hS : 1 ≤ S := le_max_left _ _
  have hrS : T.radius ≤ S := le_max_of_le_right (le_max_left _ _)
  have hb : R + T.buffer ≤ S := le_max_of_le_right (le_max_right _ _)
  refine ⟨C * S ^ (7 / 3 : ℝ), by positivity, S, hS,
    fun {u r θ M a} h hu hm hs' ha hra hr hscale {ρ α y} hd hy ↦ ?_⟩
  have hρ := hd.radius_lower (by linarith [T.buffer_ge])
  have hρ' : T.radius ≤ ρ := by linarith
  refine ⟨hρ', (hc h hu hm hs' ha hra hd hρ' S (by linarith) hr hscale).trans_eq ?_⟩
  rw [Real.mul_rpow ha.le (by positivity)]
  ring

/-! The fitted amplitude on a Cartesian grid. Outside the region of
definition of the chart we extend the amplitude by zero. -/
def gridAmplitude (u : BUC (ℝ^2) H) (G : PolarGrid) (y : ℝ × ℝ) : ℝ :=
  if T.radius ≤ G.radius y then T.amplitude u (G.radius y) (G.angle y) else 0

def gridFit (u : BUC (ℝ^2) H) (G : PolarGrid) (y : ℝ × ℝ) :=
  T.coefficients u (G.radius y) (G.angle y)

theorem gridAmplitude_eq {G : PolarGrid} {y : ℝ × ℝ} (hy : T.radius ≤ G.radius y)
    (u : BUC (ℝ^2) H) : T.gridAmplitude u G y = (T.gridFit u G y).value := ite_eq_left hy

theorem gridAmplitude_le {u : BUC (ℝ^2) H} (hu : ‖u‖ ≤ T.threshold)
    (G : PolarGrid) (y : ℝ × ℝ) : |T.gridAmplitude u G y| ≤ 2 * T.reconstruction.bound * ‖u‖ := by
  have hb := T.reconstruction.bound_nonneg
  unfold gridAmplitude
  split_ifs with h
  · rw [← Real.norm_eq_abs]
    exact (T.coefficients _ _ _).norm_value_le.trans (T.norm_coefficients_le hu h _)
  · rw [abs_zero]; positivity

private theorem large_eval {P : PlanarQuadratic} {M a S : ℝ} (h : P.Scaled M a)
    (hv : ‖P.value‖ ≤ M) (hS : 1 ≤ S) (ha : 1 ≤ a * S) {z : ℝ × ℝ} (hz : ‖z‖ ≤ S) :
    |P.eval z| ≤ 8 * (M * (a * S) ^ (7 / 3 : ℝ)) := by
  have hm := h.amplitude.1
  have h₁ : a * S ≤ (a * S) ^ (7 / 3 : ℝ) := Real.self_le_rpow_of_one_le ha (by norm_num)
  have h₂ : (a * S) ^ 2 ≤ (a * S) ^ (7 / 3 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  rw [← Real.norm_eq_abs]
  apply (norm_le_norm_sub_add _ P.value).trans
  rw [← P.eval_withoutValue, P.withoutValue_eq_sum, PlanarQuadratic.eval_add]
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((P.linearPart.shift z).norm_value_le.trans (h.shift_linear_le hS hz))
    ((P.quadraticPart.shift z).norm_value_le.trans (h.shift_quadratic_le hS hz)))) hv).trans
  linarith only [mul_le_mul_of_nonneg_left h₁ hm, mul_le_mul_of_nonneg_left h₂ hm,
    le_mul_of_one_le_right hm (ha.trans h₁)]

theorem exists_grid_bound :
    ∃ B ≥ 0, ∀ {u : BUC (ℝ^2) H} {G : PolarGrid} {y M a},
      T.Controlled u (G.radius y) (G.angle y) M a → ‖u‖ ≤ T.threshold → ‖u‖ ≤ M →
      21 * M ≤ 1 → 8 * M ≤ T.size → 0 < a → 4 ≤ G.radius y * a ^ 2 →
      2 * T.radius ≤ G.radius y → ∀ w,
      |T.gridAmplitude u G (y + w) - (T.gridFit u G y).eval (G.transition y w)| ≤
        B * (M * a ^ (7 / 3 : ℝ)) * (1 + ‖w‖) ^ (7 / 3 : ℝ) := by
  obtain ⟨C, hC, hc⟩ := T.exists_controlled_recenter
  let L := planeFactor + T.buffer
  let A := C + (2 * T.reconstruction.bound + 8)
  have hL : 0 < L := by unfold L; linarith [planeFactor_ge, T.buffer_ge]
  have hb := T.reconstruction.bound_nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A * L ^ (7 / 3 : ℝ), by positivity,
    fun {u G y M a} h hu hu' hm ht ha hr hρ w ↦ ?_⟩
  let S := L * (1 + ‖w‖)
  have hM := h.derivatives.amplitude.1
  have hw : planeFactor * ‖w‖ + T.buffer ≤ S := by
    unfold S L
    linarith [planeFactor_ge, mul_nonneg (zero_le_one.trans T.buffer_ge) (norm_nonneg w)]
  have he := (G.norm_offset y w)
  have hS : ‖G.offset y w‖ + T.buffer ≤ S := (add_le_add he le_rfl).trans hw
  have hS₁ : 1 ≤ S := by linarith [norm_nonneg (G.offset y w), T.buffer_ge]
  have hr' : 0 < G.radius y := by linarith [T.radius_ge]
  have heq : A * L ^ (7 / 3 : ℝ) * (M * a ^ (7 / 3 : ℝ)) * (1 + ‖w‖) ^ (7 / 3 : ℝ) =
      A * (M * (a * S) ^ (7 / 3 : ℝ)) := by
    unfold S
    rw [Real.mul_rpow ha.le (by positivity), Real.mul_rpow hL.le (by positivity)]
    ring
  rw [heq]
  by_cases hs' : a * S ≤ 1
  · have h₁ : 4 * S ≤ G.radius y := by
      apply le_of_mul_le_mul_left _ ha
      have hh := mul_le_mul_of_nonneg_left (show a ^ 2 ≤ a by
        nlinarith [h.derivatives.scale.2]) hr'.le
      linarith only [hs', hr, hh]
    have hd := G.step y w
    have hρ' : T.radius ≤ G.radius (y + w) :=
      le_trans (by linarith : T.radius ≤ G.radius y / 2)
        (hd.radius_lower (by linarith [T.buffer_ge]))
    have hra : (G.radius y)⁻¹ ≤ a ^ 2 := by rw [inv_le_iff_one_le_mul₀ hr']; linarith
    have hh := hc h hu hm ht ha hra hd hρ' S hS h₁ hs'
    rw [T.gridAmplitude_eq hρ', ← Real.norm_eq_abs]
    exact (PlanarQuadratic.norm_value_le _).trans (hh.trans
      (mul_le_mul_of_nonneg_right (show C ≤ A from le_add_of_nonneg_right (by positivity))
        (by positivity)))
  · have hs₀ := le_of_not_ge hs'
    have hz := (G.transition_le y w).trans (show planeFactor * ‖w‖ ≤ S by
      linarith [T.buffer_ge])
    have hh := large_eval h.derivatives h.value_le hS₁ hs₀ hz
    have hmul := le_mul_of_one_le_right hM
      (Real.one_le_rpow hs₀ (by norm_num : (0 : ℝ) ≤ 7 / 3))
    apply (abs_sub _ _).trans
    apply (add_le_add ((T.gridAmplitude_le hu _ _).trans
      (mul_le_mul_of_nonneg_left (hu'.trans hmul) (by positivity))) hh).trans
    unfold A
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity)

/-! Quadratic growth of the residual beyond the fitting scale. -/
private theorem frame_variation (r θ : ℝ) (x y : ℝ^2) :
    ‖hs.radialFrame hw r θ (x + y) - hs.radialFrame hw r θ x‖ ≤
      ‖hs.gradientBUC hw.smooth hp‖ * ‖y‖ := by
  rw [IsSmoothSpiral.radialFrame_apply, IsSmoothSpiral.radialFrame_apply]
  have he : ‖rotate θ (x + y) + polarPoint r θ - (rotate θ x + polarPoint r θ)‖ = ‖y‖ := by
    rw [add_sub_add_right_eq_sub]
    change ‖rotationIsometry θ (x + y) - rotationIsometry θ x‖ = _
    rw [← map_sub, LinearIsometryEquiv.norm_map, add_sub_cancel_left]
  rw [← he]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hs.smooth.differentiable (by simp) z)
    (fun z _ ↦ hs.norm_fderiv_le hw.smooth hp z) (mem_univ _) (mem_univ _)

theorem exists_residual_growth :
    ∃ C ≥ 1, ∀ {u : BUC (ℝ^2) H} {r θ M a : ℝ},
    ‖u‖ ≤ M → ‖T.coefficients u r θ‖ ≤ M → (T.coefficients u r θ).Scaled M a →
    ∀ x : ℝ^2, 1 ≤ a * (1 + ‖x‖) → ‖T.residual u r θ x‖ ≤ C * M * (a * (1 + ‖x‖)) ^ 2 := by
  obtain ⟨A, hA, ha⟩ := s.exists_gradientVariation_bound
  obtain ⟨B, hB, hb⟩ := g.exists_increment_remainder_bound
  let G := ‖hs.gradientBUC hw.smooth hp‖ / |K|
  have hG : 0 ≤ G := by unfold G; positivity
  refine ⟨1 + (G + (B * 2 + A)), le_add_of_nonneg_right (by positivity),
    fun {u r θ M a} hu ht hP x hx ↦ ?_⟩
  let P := T.coefficients u r θ
  let R := 1 + ‖x‖
  let z := euclideanPlaneCoordinates x
  let β := K * x 0 + q.phase r θ + P.value
  have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hR₀ := zero_le_one.trans hR
  have hz : ‖z‖ ≤ R := (norm_plane_coordinates_le x).trans (le_add_of_nonneg_left zero_le_one)
  have hm := hP.amplitude.1
  have hl := le_self_pow₀ hx (by decide : 2 ≠ (0 : ℕ))
  have hm' : M ≤ M * (a * R) ^ 2 := le_mul_of_one_le_right hm (hx.trans hl)
  have hg : ‖hs.radialFrame hw r θ (x + planePhaseShift K P.value) -
      hs.radialFrame hw r θ x‖ ≤ G * M * (a * R) ^ 2 := by
    apply (frame_variation (hp := hp) r θ x _).trans
    rw [norm_planePhaseShift, ← mul_div_assoc, mul_div_right_comm, mul_assoc G]
    exact mul_le_mul_of_nonneg_left ((P.norm_value_le.trans ht).trans hm') hG
  have h₁ := (ha β P z R hR hz).trans (mul_le_mul_of_nonneg_left hP.linear (by positivity))
  have h₂ := (hb β P z R hR hz).trans (mul_le_mul_of_nonneg_left hP.remainder (by positivity))
  have hinc : ‖g.increment β P z‖ ≤ (B * 2 + A) * M * (a * R) ^ 2 := by
    apply (norm_le_norm_sub_add _ _).trans (le_trans (add_le_add h₂ h₁) ?_)
    calc
      _ = B * 2 * M * (a * R) ^ 2 + A * M * (a * R) := by ring
      _ ≤ B * 2 * M * (a * R) ^ 2 + A * M * (a * R) ^ 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by positivity))
      _ = _ := by ring
  unfold residual fitResidual spiralFit
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((u.norm_apply_le _).trans (hu.trans hm'))
    ((norm_add_le _ _).trans (add_le_add hg hinc))).trans_eq
  unfold R
  ring

/-! Any fixed fitting scale admits an estimate with a scale dependent
constant. A failure at unbounded constants must occur on expanding windows. -/
theorem exists_coarse_control {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) 1) :
    ∃ B₀ ≥ 1, ∀ B ≥ B₀, ∀ M ≥ 0, B * M ≤ 1 → ∀ u : BUC (ℝ^2) H,
    ‖u‖ ≤ M → ‖u‖ ≤ T.threshold → ∀ r ≥ T.radius, ∀ θ a, a ∈ Icc b 1 →
    T.Controlled u r θ (B * M) a := by
  obtain ⟨C, hC, hc⟩ := T.exists_residual_growth
  let A := 1 + 2 * T.reconstruction.bound
  have hA : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg (by norm_num)
    T.reconstruction.bound_nonneg)
  have hA' := zero_lt_one.trans_le hA
  have hC' := zero_lt_one.trans_le hC
  have hb' := hb.1
  refine ⟨max 1 (C * A / b ^ (7 / 3 : ℝ)), le_max_left _ _,
    fun B hB M hM hsmall u hu ht r hr θ a ha ↦ ?_⟩
  have hB' := zero_lt_one.trans_le ((le_max_left _ _).trans hB)
  have ha' := hb'.trans_le ha.1
  have h₀ : C * A ≤ B * a ^ (7 / 3 : ℝ) :=
    ((div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hB)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb'.le ha.1 (by norm_num)) hB'.le)
  have h₁ : a ^ (7 / 3 : ℝ) ≤ a ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ha' ha.2 (by norm_num)
  have h₂ : a ^ 2 ≤ a := by nlinarith [ha.2]
  have h₃ : A * M ≤ B * M * a ^ 2 := by
    rw [mul_right_comm B M]
    exact mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left hA'.le hC).trans
      (h₀.trans (mul_le_mul_of_nonneg_left h₁ hB'.le))) hM
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have h₅ := h₄.trans (mul_le_of_le_one_right (by positivity : 0 ≤ B * M) ha.2)
  have hP : ‖T.coefficients u r θ‖ ≤ A * M :=
    (T.norm_coefficients_le ht hr θ).trans (mul_le_mul
      (le_add_of_nonneg_left zero_le_one) hu (norm_nonneg _) hA'.le)
  have hl := (T.coefficients u r θ).norm_linearPart_le.trans hP
  have hq := (T.coefficients u r θ).norm_quadraticPart_le.trans hP
  refine ⟨hP.trans h₅, ⟨⟨by positivity, hsmall⟩, ⟨ha'.le, ha.2⟩, hl.trans h₄,
    hq.trans h₃⟩, fun x ↦ ?_⟩
  have hpx : (T.coefficients u r θ).Scaled (A * M) 1 :=
    ⟨⟨by positivity, h₅.trans hsmall⟩, ⟨zero_le_one, le_rfl⟩, by simpa using hl, by simpa using hq⟩
  have hx : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hh := hc (hu.trans (le_mul_of_one_le_left hM hA)) hP hpx x (by simp)
  rw [one_mul, ← mul_assoc] at hh
  apply hh.trans
  rw [mul_right_comm B M]
  apply mul_le_mul (mul_le_mul_of_nonneg_right h₀ hM) _ (sq_nonneg _) (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

variable {L Q H₀ : ℝ≥0} (hf : LipschitzWith L f) (hD : LipschitzWith Q (fderiv ℝ f))
  (hH : LipschitzWith H₀ (fderiv ℝ (fderiv ℝ f)))

/-! Local estimates used by the discrete scalar comparison, conditional
on scale dependent spatial bounds. -/
include hD hH in
theorem exists_controlled_step {j : ℕ} (hj : 0 < j) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ v, hs.IsReturnOrbit hp hw hf v →
    ∀ k : ℕ, ‖v (k + j)‖ ≤ T.threshold → ∀ r ≥ T.radius, ∀ θ M a,
    T.Controlled (v k) r θ M a → M ≤ δ → 0 < a → r⁻¹ ≤ a ^ 2 →
    ‖T.coefficients (v (k + j)) (r + s.phaseSpeed * (j * rotationPeriod ω₀)) θ -
        g.advancedPolynomial (T.coefficients (v k) r θ) (j * rotationPeriod ω₀)‖ ≤
      C * (M * a ^ (7 / 3 : ℝ)) := by
  obtain ⟨C, hC, hc⟩ := T.exists_coefficient_return_bound hf hD hH hj
  obtain ⟨B, hB, hb⟩ := g.exists_advancedPolynomial_bound (j * rotationPeriod ω₀)
  have ht := T.size_pos
  refine ⟨C * 2, by positivity, T.size / (1 + B), by positivity,
    fun v hv k hu r hr θ M a h hm ha hra ↦ ?_⟩
  have hM := h.derivatives.amplitude.1
  have hh : ‖g.advancedPolynomial (T.coefficients (v k) r θ) (j * rotationPeriod ω₀)‖ ≤ T.size := by
    apply (hb _ M a h.derivatives).trans
    apply (add_le_add h.size le_rfl).trans
    linarith [(le_div_iff₀ (by positivity : 0 < 1 + B)).mp hm]
  apply (hc v hv k hu r hr θ _ M a h.derivatives (h.size.trans h.derivatives.amplitude.2)
    hh hra _ (by positivity : 0 ≤ M * a ^ (7 / 3 : ℝ)) h.error).trans
  have he : a ^ 3 ≤ a ^ (7 / 3 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ha h.derivatives.scale.2 (by norm_num)
  rw [mul_assoc C, two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left he hM) le_rfl) hC

include hD hH in
theorem exists_local_dynamics {j : ℕ} (hj : 0 < j) (R : ℝ) :
    ∃ C ≥ 0, ∃ δ > 0, ∃ S ≥ 1, ∀ v, hs.IsReturnOrbit hp hw hf v →
    ∀ k N : ℕ, k ≤ N → (∀ j ≤ N, ‖v j‖ ≤ T.threshold) →
    ∀ r ≥ S, ∀ θ M a, T.Controlled (v k) r θ M a → M ≤ δ →
    0 < a → r⁻¹ ≤ a ^ 2 → a * S ≤ 1 →
      let P := T.coefficients (v k) r θ
      (∀ z : ℝ × ℝ, ‖z‖ ≤ R → ∃ ρ ≥ T.radius, ∃ α : ℝ,
        ρ ≤ r + ‖euclideanPlaneEquiv.symm.toContinuousLinearMap‖ * R ∧
        |T.amplitude (v k) ρ α - P.eval z| ≤ C * (M * a ^ (7 / 3 : ℝ))) ∧
      (k + j ≤ N → |T.amplitude (v (k + j)) (r + s.phaseSpeed * (j * rotationPeriod ω₀)) θ -
        (P.value + (j * rotationPeriod ω₀) * g.phaseRate P)| ≤ C * (M * a ^ (7 / 3 : ℝ))) := by
  let L := euclideanPlaneEquiv.symm.toContinuousLinearMap
  obtain ⟨A, hA, S, hS, hsp⟩ := T.exists_local_coefficient_bound (‖L‖ * R)
  obtain ⟨B, hB, δ, hδ, ht⟩ := T.exists_controlled_step hf hD hH hj
  have ht' := T.size_pos
  refine ⟨A + B, by positivity, min δ (min (1 / 21) (T.size / 8)), by positivity,
    max T.radius (4 * S), le_trans T.radius_ge (le_max_left _ _),
    fun v hv k N hk hu r hr θ M a h hm ha hra has ↦ ?_⟩
  have hM := h.derivatives.amplitude.1
  obtain ⟨hδ', hm'⟩ := le_min_iff.mp hm
  obtain ⟨hm₁, hm₂⟩ := le_min_iff.mp hm'
  have he : a * S ≤ 1 := (mul_le_mul_of_nonneg_left (show S ≤ max T.radius (4 * S)
    from le_max_of_le_right (by linarith)) ha.le).trans has
  constructor
  · intro z hz
    obtain ⟨ρ, α, hd⟩ := exists_polarDisplacement r θ (L z)
    obtain ⟨hρ, hdiff⟩ := hsp h (hu k hk) (by linarith) (by linarith) ha hra
      ((le_max_right _ _).trans hr) he hd
      ((L.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
    refine ⟨ρ, hρ, α, ?_, ?_⟩
    · have hdist := (hd.radius (by linarith [(le_max_right _ _).trans hr])).trans
        ((L.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
      change ρ ≤ r + ‖L‖ * R
      linarith [(abs_le.mp hdist).1]
    have hc := (PlanarQuadratic.norm_value_le _).trans hdiff
    rw [PlanarQuadratic.value_sub, Real.norm_eq_abs, show euclideanPlaneCoordinates (L z) = z
      from euclideanPlaneEquiv.apply_symm_apply z] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity))
  · intro hk'
    have hdiff := ht v hv k (hu _ hk') r ((le_max_left _ _).trans hr) θ M a h hδ' ha hra
    have hc := (PlanarQuadratic.norm_value_le _).trans hdiff
    rw [PlanarQuadratic.value_sub, Real.norm_eq_abs] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity))

/-! Reduction to spatial control at any scale whose square is small
compared with both the radius and the number of elapsed periods. -/
def HasWindowControl : Prop :=
  ∃ B ≥ 1, ∃ δ > 0, ∀ v, hs.IsReturnOrbit hp hw hf v →
    ∀ N : ℕ, ∀ M ∈ Ioc 0 δ, (∀ k ≤ N, ‖v k‖ ≤ M) →
    ∀ k ≤ N, ∀ r ≥ T.radius, ∀ θ : ℝ, ∀ a ∈ Ioc (0 : ℝ) 1,
    B ≤ (k : ℝ) * a ^ 2 → B ≤ r * a ^ 2 →
    T.Controlled (v k) r θ (B * M) a

theorem scale_identity {A t : ℝ} (hA : 0 < A) (ht : 0 < t) :
    let a := Real.sqrt (A / t)
    t * a ^ 2 = A ∧ a ^ (7 / 3 : ℝ) = A ^ (7 / 6 : ℝ) * t ^ (-(7 / 6) : ℝ) := by
  dsimp only
  constructor
  · rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ ht.ne']
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (7 / 3) = 7 / 6 by norm_num,
      Real.div_rpow hA.le ht.le, Real.rpow_neg ht.le, div_eq_mul_inv]

/-- The center error and the nonconstant coefficients are both small on a
large window. The constant term moves the spiral by an exact translation. -/
theorem exists_center_bound :
    ∃ C ≥ 1, ∀ {u r θ M a}, T.Controlled u r θ M a → 0 < a →
      ‖u (polarPoint r θ)‖ ≤ T.comparisonConstant * |T.amplitude u r θ| + C * M * a := by
  obtain ⟨C, hC, hc⟩ := g.exists_pointModel_bounds
  refine ⟨1 + C, le_add_of_nonneg_right hC, fun {u r θ M a} h ha ↦ ?_⟩
  let P := T.coefficients u r θ
  let β := q.phase r θ + P.value
  have hd := h.derivatives
  have hi := hc β P.withoutValue 0 (hd.norm_withoutValue.trans hd.linear_le_one) (by simp)
  simp only [BlochPhaseSplit.GradientCorrectors.pointModel, BlochPhaseSplit.GradientCorrectors.planarFit,
    show P.withoutValue.value = 0 from rfl, PlanarQuadratic.value_zero, add_zero, sub_self,
    zero_add, g.increment_withoutValue, g.increment_zero, sub_zero] at hi
  have he := h.error 0
  simp only [residual, fitResidual, spiralFit, map_zero, zero_add, PiLp.zero_apply, mul_zero,
    norm_zero, add_zero, Real.one_rpow, mul_one] at he
  have he' : M * a ^ (7 / 3 : ℝ) ≤ M * a := by
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one ha.le hd.scale.2
      (by norm_num)) hd.amplitude.1
  have ht := frame_variation (hp := hp) (hs := hs) (hw := hw) r θ 0 (planePhaseShift K P.value)
  rw [zero_add, norm_planePhaseShift, ← mul_div_assoc, mul_div_right_comm, Real.norm_eq_abs] at ht
  have hb := ht.trans (mul_le_mul_of_nonneg_right
    (show ‖hs.gradientBUC hw.smooth hp‖ / |K| ≤ T.comparisonConstant from
      (le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _))
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add (he.trans he') ((norm_add_le _ _).trans
    (add_le_add hb (hi.trans (mul_le_mul_of_nonneg_left hd.norm_withoutValue hC))))).trans_eq
  change M * a + (T.comparisonConstant * |P.value| + C * (M * a)) =
    T.comparisonConstant * |P.value| + (1 + C) * M * a
  ring

include hD hH in
theorem exists_phase_bounds (h : T.HasWindowControl hf)
    {j : ℕ} (hj : 0 < j) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (R : ℝ) :
    ∃ C ≥ 0, ∃ δ > 0, ∃ J : ℕ,
    ∀ v, hs.IsReturnOrbit hp hw hf v → ∀ N : ℕ, ∀ M ∈ Ioc 0 δ,
    (∀ k ≤ N, ‖v k‖ ≤ M) → ∀ l ≥ J, ∀ k ≥ l, k ≤ N →
    ∀ r ≥ c * (l : ℝ), ∀ θ : ℝ,
      let P := T.coefficients (v k) r θ
      let d := C * (l : ℝ) ^ (-(7 / 6) : ℝ) * M
      ‖v k (polarPoint r θ)‖ ≤ T.comparisonConstant * |P.value| + ε * M ∧
      (∀ z : ℝ × ℝ, ‖z‖ ≤ R → ∃ ρ ≥ T.radius, ∃ α : ℝ,
        ρ ≤ r + ‖euclideanPlaneEquiv.symm.toContinuousLinearMap‖ * R ∧
        |T.amplitude (v k) ρ α - P.eval z| ≤ d) ∧
      (k + j ≤ N → |T.amplitude (v (k + j)) (r + s.phaseSpeed * (j * rotationPeriod ω₀)) θ -
        (P.value + (j * rotationPeriod ω₀) * g.phaseRate P)| ≤ d) := by
  obtain ⟨B, hB, δ, hδ, hb⟩ := h
  obtain ⟨C, hC, η, hη, S, hS, hd⟩ := T.exists_local_dynamics hf hD hH hj R
  obtain ⟨F, hF, hcenter⟩ := T.exists_center_bound
  let A := B / min c 1
  have hB' : 0 < B := by linarith
  have hA : 0 < A := by unfold A; positivity
  have hAB : B ≤ A := le_div_self hB'.le (by positivity) (min_le_right _ _)
  have hcA : B ≤ c * A := by
    exact (mul_le_mul_of_nonneg_right (min_le_left c 1) hA.le).trans' (by
      unfold A; rw [mul_div_cancel₀ _ (by positivity : min c 1 ≠ 0)])
  have hs : 0 < S := by linarith
  have ht := T.threshold_pos
  let S' := max S (F * B / ε)
  have hs' : 0 < S' := hs.trans_le (le_max_left _ _)
  obtain ⟨J, hJ⟩ := exists_nat_gt (max (max T.radius S / c) (A * S' ^ 2))
  refine ⟨C * B * A ^ (7 / 6 : ℝ), by positivity,
    min δ (min T.threshold (η / B)), by positivity, J,
    fun v hv N M hM hu k hk i hi hn r hr θ ↦ ?_⟩
  have hbase := (le_max_left _ _).trans (hJ.le.trans (Nat.cast_le.mpr hk))
  have hk' := (le_max_right _ _).trans (hJ.le.trans (Nat.cast_le.mpr hk))
  have hk₀ : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hk'
  have hrc := (div_le_iff₀ hc).mp hbase
  rw [mul_comm] at hrc
  obtain ⟨hrt, hrs⟩ := max_le_iff.mp (hrc.trans hr)
  have hthreshold := (le_min_iff.mp (le_min_iff.mp hM.2).2).1
  have hsmall := (le_div_iff₀ hB').mp (le_min_iff.mp (le_min_iff.mp hM.2).2).2
  rw [mul_comm] at hsmall
  have huv : ∀ j ≤ N, ‖v j‖ ≤ T.threshold := fun j hj ↦ (hu j hj).trans hthreshold
  let a := Real.sqrt (A / k)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨he, he'⟩ := scale_identity hA hk₀
  have has' : a * S' ≤ 1 := by
    have hh : (a * S') ^ 2 ≤ 1 := by
      rw [mul_pow, show a ^ 2 = A / k from Real.sq_sqrt (by positivity),
        div_mul_eq_mul_div, div_le_one hk₀]
      exact hk'
    nlinarith
  have has := (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le).trans has'
  have ha₁ : a ≤ 1 := (le_mul_of_one_le_right ha.le hS).trans has
  have hra : B ≤ r * a ^ 2 := by
    apply hcA.trans
    rw [← he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
  have hu' := hb v hv N M ⟨hM.1, (le_min_iff.mp hM.2).1⟩
    hu i hn r hrt θ a ⟨ha, ha₁⟩ ((hAB.trans_eq he.symm).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (sq_nonneg _))) hra
  have hh := hd v hv i N hn huv r hrs θ _ _ hu' hsmall ha
    (by rw [inv_le_iff_one_le_mul₀ (hs.trans_le hrs), mul_comm]; exact hB.trans hra) has
  refine ⟨(hcenter hu' ha).trans (add_le_add le_rfl ?_), ?_⟩
  · have hsmall' := (mul_le_mul_of_nonneg_left (le_max_right _ _) ha.le).trans has'
    rw [← mul_div_assoc, div_le_iff₀ hε, one_mul] at hsmall'
    linarith only [mul_le_mul_of_nonneg_right hsmall' hM.1.le]
  dsimp only at hh
  rw [show C * (B * M * a ^ (7 / 3 : ℝ)) =
      C * B * A ^ (7 / 6 : ℝ) * (k : ℝ) ^ (-(7 / 6) : ℝ) * M by
    unfold a; rw [he']; ring] at hh
  exact hh

include hD hH in
theorem phaseEstimates_of_windowControl (h : T.HasWindowControl hf) : T.HasPhaseEstimates hf := by
  intro c hc R _
  obtain ⟨C, hC, δ, hδ, J, hb⟩ := T.exists_phase_bounds hf hD hH h (by decide : 0 < (1 : ℕ))
    (by norm_num : (0 : ℝ) < 1 / 4) hc R
  refine ⟨C, hC, δ, hδ, J, fun v hv N M hM hu k hk hn r hr θ ↦ ?_⟩
  obtain ⟨hx, hsp, ht⟩ := hb v hv N M hM hu k hk k le_rfl hn r hr θ
  simp only [Nat.cast_one, one_mul] at ht
  refine ⟨by rwa [show M / 4 = 1 / 4 * M by ring], fun z hz ↦ ?_, ht⟩
  obtain ⟨ρ, hρ, α, _, ha⟩ := hsp z hz
  exact ⟨ρ, hρ, α, ha⟩

/-! Selection of a failing estimate with uniform control at all
comparable radii and times. -/

/-- A window and the estimates available on its backward neighborhood. -/
structure Window where
  v : ℕ → BUC (ℝ^2) H
  orbit : hs.IsReturnOrbit hp hw hf v
  k : ℕ
  r : ℝ
  θ : ℝ
  M : ℝ
  a : ℝ
  pos : 0 < M
  scale : a ∈ Ioc (0 : ℝ) 1
  radius : T.radius ≤ r
  small : ∀ j ≤ k, ‖v j‖ ≤ T.threshold
  bound : ∀ j ≤ k, ‖v j‖ ≤ M
  control : ∀ j ≤ k, (k : ℝ) ≤ 2 * j → ∀ ρ ≥ T.radius, r ≤ 2 * ρ → ∀ α,
    T.Controlled (v j) ρ α M a

structure Window.Failure {T : q.FitChart hs g} {hf : LipschitzWith L f}
    (W : T.Window hf) (B : ℝ) : Prop where
  small : W.M ≤ B⁻¹
  scale : W.a ≤ B⁻¹
  uniform : ∀ j ≤ W.k, ‖W.v j‖ ≤ B⁻¹ * W.M
  time : B ≤ (W.k : ℝ) * W.a ^ 2
  radius : B ≤ W.r * W.a ^ 2
  failure : ¬ T.Controlled (W.v W.k) W.r W.θ W.M (W.a / 4)

/-- Pass to a failing neighbor at four times the inverse length scale until
all comparable centers are controlled. Coarse control bounds the number of steps. -/
theorem exists_failure (h : ¬ T.HasWindowControl hf) {B : ℝ} (hB : 1 ≤ B) :
    ∃ W : T.Window hf, W.Failure B := by
  have hB' := zero_lt_one.trans_le hB
  have hi := inv_le_one_of_one_le₀ hB
  obtain ⟨C, hC, hc⟩ := T.exists_coarse_control (b := B⁻¹ / 4) ⟨by positivity, by linarith⟩
  let A := max B C
  have hA : B ≤ A := le_max_left _ _
  have hA' := hB'.trans_le hA
  have ht := T.threshold_pos
  unfold HasWindowControl at h
  push Not at h
  obtain ⟨v, hv, N, M, hm, hu, k, hk, r, hr, θ, a, ha, hk', hr', hbad⟩ :=
    h A (hB.trans hA) (min T.threshold (B⁻¹ / A)) (by positivity)
  have hM := hm.1
  have hsmall : A * M ≤ B⁻¹ := by
    rw [mul_comm]
    exact (le_div_iff₀ hA').mp (le_min_iff.mp hm.2).2
  have hv' (j : ℕ) (hj : j ≤ N) := (hu j hj).trans (le_min_iff.mp hm.2).1
  have hcoarse := hc A (le_max_right _ _) M hM.le (hsmall.trans hi)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ha.1 (by norm_num : (4 : ℝ)⁻¹ < 1)
  induction n generalizing k r θ a with
  | zero => rw [pow_zero] at hn; exact (ha.2.not_gt hn).elim
  | succ n ih =>
    have ha' := ha.1
    have hscale : 4 * a ≤ B⁻¹ := by
      by_contra! hlarge
      exact hbad (hcoarse _ (hu k hk) (hv' k hk) r hr θ a ⟨by linarith, ha.2⟩)
    have h₄ : 4 * a ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, hscale.trans hi⟩
    by_cases hctrl : ∀ j ≤ k, (k : ℝ) ≤ 2 * j → ∀ ρ ≥ T.radius, r ≤ 2 * ρ → ∀ α,
        T.Controlled (v j) ρ α (A * M) (4 * a)
    · have hbound := le_mul_of_one_le_left hM.le (hB.trans hA)
      let W : T.Window hf := ⟨v, hv, k, r, θ, A * M, 4 * a, mul_pos hA' hM, h₄, hr,
        fun j hj ↦ hv' j (hj.trans hk), fun j hj ↦ (hu j (hj.trans hk)).trans hbound, hctrl⟩
      refine ⟨W, hsmall, hscale, fun j hj ↦ (hu j (hj.trans hk)).trans ?_, ?_, ?_, ?_⟩
      · rw [le_inv_mul_iff₀ hB']
        exact mul_le_mul_of_nonneg_right hA hM.le
      · change B ≤ (k : ℝ) * (4 * a) ^ 2
        linarith only [hk', hA, hB']
      · change B ≤ r * (4 * a) ^ 2
        linarith only [hr', hA, hB']
      · change ¬ T.Controlled (v k) r θ (A * M) (4 * a / 4)
        rwa [show 4 * a / 4 = a by ring]
    · push Not at hctrl
      obtain ⟨j, hj, hj', ρ, hρ, hρ', α, hfail⟩ := hctrl
      rw [pow_succ, ← div_eq_mul_inv, div_lt_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm a] at hn
      refine ih (k := j) (r := ρ) (θ := α) (a := 4 * a) (hj.trans hk) hρ h₄ ?_ ?_ hfail hn
      · linarith only [hk', hA', mul_le_mul_of_nonneg_right hj' (sq_nonneg a)]
      · linarith only [hr', hA', mul_le_mul_of_nonneg_right hρ' (sq_nonneg a)]

/-! Compactness formulation of the window estimate. The normalization
may dominate the orbit by a factor tending to infinity. -/
variable {T : q.FitChart hs g} {hf : LipschitzWith L f} {ι : Type*} {l : Filter ι}
variable {W : ι → T.Window hf}

namespace Window
variable (V : T.Window hf)

def d : ℝ := V.M * V.a ^ (7 / 3 : ℝ)

theorem d_pos : 0 < V.d := mul_pos V.pos (Real.rpow_pos_of_pos V.scale.1 _)

theorem r_pos : 0 < V.r := zero_lt_one.trans_le (T.radius_ge.trans V.radius)

theorem a_sq : V.a ^ 2 ≤ 1 := by nlinarith [V.scale.1, V.scale.2]

theorem center : T.Controlled (V.v V.k) V.r V.θ V.M V.a :=
  V.control V.k le_rfl (by linarith [(Nat.cast_nonneg (α := ℝ) V.k)])
    V.r V.radius (by linarith [V.r_pos]) _

def Improved : Prop := T.Controlled (V.v V.k) V.r V.θ V.M (V.a / 4)
end Window

structure Expanding (l : Filter ι) (W : ι → T.Window hf) : Prop where
  small : Tendsto (fun i ↦ (W i).M) l (𝓝 0)
  scale : Tendsto (fun i ↦ (W i).a) l (𝓝 0)
  time : Tendsto (fun i ↦ ((W i).k : ℝ) * (W i).a ^ 2) l atTop
  radius : Tendsto (fun i ↦ (W i).r * (W i).a ^ 2) l atTop
  uniform : ∀ ε > 0, ∀ᶠ i in l, ∀ j ≤ (W i).k, ‖(W i).v j‖ ≤ ε * (W i).M

namespace Expanding
theorem of_failure {B : ι → ℝ} (hb : Tendsto B l atTop)
    (h : ∀ᶠ i in l, (W i).Failure (B i)) : Expanding l W := by
  have hi := hb.inv_tendsto_atTop
  refine ⟨squeeze_zero' (.of_forall fun i ↦ (W i).pos.le) (h.mono fun _ hw ↦ hw.small) hi,
    squeeze_zero' (.of_forall fun i ↦ (W i).scale.1.le) (h.mono fun _ hw ↦ hw.scale) hi,
    tendsto_atTop_mono' _ (h.mono fun _ hw ↦ hw.time) hb,
    tendsto_atTop_mono' _ (h.mono fun _ hw ↦ hw.radius) hb, ?_⟩
  · intro ε hε
    filter_upwards [h, hi.eventually (gt_mem_nhds hε)] with i hi he
    exact fun j hj ↦ (hi.uniform j hj).trans (mul_le_mul_of_nonneg_right he.le (W i).pos.le)

variable (h : Expanding l W)
include h

theorem mono {l' : Filter ι} (hl : l' ≤ l) : Expanding l' W :=
  ⟨h.small.mono_left hl, h.scale.mono_left hl, h.time.mono_left hl, h.radius.mono_left hl,
    fun ε hε ↦ (h.uniform ε hε).filter_mono hl⟩

theorem far : Tendsto (fun i ↦ (W i).r) l atTop :=
  tendsto_atTop_mono (fun i ↦ mul_le_of_le_one_right (W i).r_pos.le (W i).a_sq) h.radius

theorem late : Tendsto (fun i ↦ (W i).k) l atTop := by
  have ht := tendsto_atTop_mono (fun i ↦ mul_le_of_le_one_right (Nat.cast_nonneg _)
    (W i).a_sq) h.time
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [ht.eventually (eventually_ge_atTop (b : ℝ))] with i hi
  exact Nat.cast_le.mp hi

theorem d_small : Tendsto (fun i ↦ (W i).d) l (𝓝 0) := by
  exact squeeze_zero (fun i ↦ (W i).d_pos.le) (fun i ↦ mul_le_of_le_one_right
    (W i).pos.le (Real.rpow_le_one (W i).scale.1.le (W i).scale.2 (by norm_num))) h.small
end Expanding

theorem windowControl_of_improvement
    (hi : ∀ V : ℝ → T.Window hf, Expanding atTop V → ∀ᶠ i in atTop, (V i).Improved) :
    T.HasWindowControl hf := by
  by_contra h
  choose V hV using fun i : ℝ ↦ T.exists_failure hf h (le_max_right i 1)
  have ht : Tendsto (fun i : ℝ ↦ max i 1) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ le_max_left i 1) tendsto_id
  obtain ⟨i, hh⟩ := (hi V (Expanding.of_failure ht (.of_forall hV))).exists
  exact (hV i).failure hh
end PlanarComparison.FitChart
end SpiralWave
