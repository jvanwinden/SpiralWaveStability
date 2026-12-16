/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Nonlinear.FarField.ExpandingWindows

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function InnerProductSpace Set
open scoped ContDiff NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {ω₀ K : ℝ} {m : ℤ} {U : ℝ^2 → H} {w : ℝ → H}

namespace PlanarComparison.FitChart
variable {q : PlanarComparison U w ω₀ m K} {hs : IsSmoothSpiral f D ω₀ m U K w}
variable {hp : IsSmoothParabolic f D}
variable {hw : IsStableOutgoingWaveTrain f D K (m * ω₀) w}
variable {s : BlochPhaseSplit hw hp} {g : s.GradientCorrectors} (T : q.FitChart hs g)
variable {L Q H₀ : ℝ≥0} (hf : LipschitzWith L f) (hD : LipschitzWith Q (fderiv ℝ f))
  (hH : LipschitzWith H₀ (fderiv ℝ (fderiv ℝ f)))

/-! A Cartesian grid moving at group velocity. The index counts
returns backwards from the selected observation time. -/

section
variable {T : q.FitChart hs g} {hf : LipschitzWith L f} {ι : Type*} {l : Filter ι}
variable {W : ι → T.Window hf}

namespace Window
variable (V : T.Window hf)

def drift : ℝ := s.phaseSpeed * rotationPeriod ω₀

theorem drift_pos : 0 < drift (s := s) := mul_pos s.phaseSpeed_pos (rotationPeriod_pos ω₀)

def grid (j : ℕ) : PolarGrid := ⟨V.r - j * drift (s := s), V.θ⟩

theorem advance_grid (j : ℕ) : (V.grid (j + 1)).advance (drift (s := s)) = V.grid j := by
  simp only [PolarGrid.advance, grid, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  congr 1
  ring

@[simp] theorem grid_zero : V.grid 0 = ⟨V.r, V.θ⟩ := by simp [grid]

def A (j : ℕ) : ℝ × ℝ → ℝ := T.gridAmplitude (V.v (V.k - j)) (V.grid j)

def P (j : ℕ) : ℝ × ℝ → PlanarQuadratic := T.gridFit (V.v (V.k - j)) (V.grid j)

def centerP := T.coefficients (V.v V.k) V.r V.θ

theorem P_zero : V.P 0 0 = V.centerP := by
  have hr : 0 ≤ (V.grid 0).r := by rw [grid_zero]; exact V.r_pos.le
  rw [P, gridFit, PolarGrid.radius_zero _ hr, PolarGrid.angle_zero _ hr, grid_zero, Nat.sub_zero]
  rfl

theorem A_zero : V.A 0 0 = V.centerP.value := by
  rw [← V.P_zero]
  apply T.gridAmplitude_eq
  rw [grid_zero, PolarGrid.radius_zero _ V.r_pos.le]
  exact V.radius

theorem A_bound (j : ℕ) (y : ℝ × ℝ) : |V.A j y| ≤ 2 * T.reconstruction.bound * ‖V.v (V.k - j)‖ :=
  T.gridAmplitude_le (V.small _ (Nat.sub_le _ _)) _ _

structure Valid : Prop where
  small : 21 * V.M ≤ 1
  size : 8 * V.M ≤ T.size
  far : 4 * T.radius ≤ V.r
  scale : 8 ≤ V.r * V.a ^ 2

structure Ready (j : ℕ) (y : ℝ × ℝ) : Prop where
  time : 2 * j ≤ V.k
  origin : V.r / 2 ≤ (V.grid j).r
  site : V.r / 2 ≤ (V.grid j).radius y

theorem ready_zero : V.Ready 0 0 := by
  have hh : V.r / 2 ≤ V.r := by linarith [V.r_pos]
  constructor
  · simp
  · rwa [grid_zero]
  · rw [grid_zero, PolarGrid.radius_zero _ V.r_pos.le]; exact hh

variable {V} {j : ℕ} {y : ℝ × ℝ} {r : ℝ}

theorem Valid.far_site (h : V.Valid) (hr : V.r / 2 ≤ r) : 2 * T.radius ≤ r := by linarith [h.far]

theorem Valid.radius (h : V.Valid) (hr : V.r / 2 ≤ r) : T.radius ≤ r := by
  linarith [h.far_site hr, T.radius_ge]

theorem Valid.large (h : V.Valid) (hr : V.r / 2 ≤ r) : 4 ≤ r * V.a ^ 2 := by
  linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg V.a), h.scale]

theorem Valid.inv (h : V.Valid) (hr : V.r / 2 ≤ r) : r⁻¹ ≤ V.a ^ 2 := by
  rw [inv_le_iff_one_le_mul₀ (by linarith [V.r_pos] : 0 < r)]
  linarith [h.large hr]

theorem Valid.control (h : V.Valid) (hj : 2 * j ≤ V.k) (hr : V.r / 2 ≤ r) (θ : ℝ) :
    T.Controlled (V.v (V.k - j)) r θ V.M V.a :=
  V.control _ (Nat.sub_le _ _) (by exact_mod_cast (show V.k ≤ 2 * (V.k - j) by omega))
    _ (h.radius hr) (by linarith) _

theorem Ready.control (hy : V.Ready j y) (h : V.Valid) :
    T.Controlled (V.v (V.k - j)) ((V.grid j).radius y) ((V.grid j).angle y) V.M V.a :=
  h.control hy.time hy.site _

theorem Ready.origin_pos (hy : V.Ready j y) : 0 < (V.grid j).r :=
  (half_pos V.r_pos).trans_le hy.origin
end Window

theorem Expanding.valid (h : Expanding l W) : ∀ᶠ i in l, (W i).Valid := by
  have ht := T.size_pos
  filter_upwards [h.small.eventually (gt_mem_nhds (by positivity : 0 < min (1 / 21) (T.size / 8))),
    h.far.eventually (eventually_ge_atTop (4 * T.radius)),
    h.radius.eventually (eventually_ge_atTop 8)] with i hi hr ha
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hi
  exact ⟨by linarith, by linarith, hr, ha⟩
end

/-! Interpolation between a uniform amplitude estimate and the spatial
Taylor estimate on the moving grid. -/

section
def GridEstimate (B : ℝ) : Prop :=
  ∀ V : T.Window hf, V.Valid → ∀ j y, V.Ready j y → ∀ w,
    |V.A j (y + w) - (V.P j y).eval ((V.grid j).transition y w)| ≤
      B * V.d * (1 + ‖w‖) ^ (7 / 3 : ℝ)

theorem exists_gridEstimate : ∃ B ≥ 0, T.GridEstimate hf B := by
  obtain ⟨B, hb, h⟩ := T.exists_grid_bound
  exact ⟨B, hb, fun V hv j y hy ↦ h (hy.control hv) (V.small _ (Nat.sub_le _ _))
    (V.bound _ (Nat.sub_le _ _)) hv.small hv.size V.scale.1 (hv.large hy.site)
    (hv.far_site hy.site)⟩

variable {T : q.FitChart hs g} {hf : LipschitzWith L f} {ι : Type*} {l : Filter ι}
variable {W : ι → T.Window hf}

theorem GridEstimate.center {B : ℝ} (h : T.GridEstimate hf B)
    {V : T.Window hf} (hv : V.Valid) (w : ℝ × ℝ) :
    |V.A 0 w - V.centerP.eval w| ≤ B * V.d * (1 + ‖w‖) ^ (7 / 3 : ℝ) := by
  have hh := h V hv _ _ V.ready_zero w
  rwa [zero_add, V.P_zero, PolarGrid.transition_zero _ V.ready_zero.origin_pos.le] at hh

namespace Expanding
private theorem exists_fraction (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, B * (2 * δ) ^ (7 / 3 : ℝ) ≤ ε * δ ^ 2 / 8 := by
  have ht : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hh := (ht.rpow_const (p := (1 / 3 : ℝ)) (by right; norm_num)).const_mul
    (B * 2 ^ (7 / 3 : ℝ))
  rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), mul_zero] at hh
  obtain ⟨δ, hδ, he⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    (hh.eventually (gt_mem_nhds (by positivity : 0 < ε / 8)))).exists
  refine ⟨δ, hδ, ?_⟩
  have hδ₀ := hδ.1
  change B * 2 ^ (7 / 3 : ℝ) * δ ^ (1 / 3 : ℝ) < ε / 8 at he
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hδ₀.le,
    show δ ^ (7 / 3 : ℝ) = δ ^ (1 / 3 : ℝ) * δ ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_add hδ₀]; norm_num]
  linarith only [mul_le_mul_of_nonneg_right he.le (sq_nonneg δ)]

variable (h : Expanding l W)
include h

theorem amplitude {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ∀ j y, |(W i).A j y| ≤ ε * (W i).M := by
  let C := 2 * T.reconstruction.bound
  have hc : 0 ≤ C := mul_nonneg (by norm_num) T.reconstruction.bound_nonneg
  filter_upwards [h.uniform (ε / (1 + C)) (by positivity)] with i hi
  intro j y
  apply ((W i).A_bound j y).trans
  apply (mul_le_mul_of_nonneg_left (hi _ (Nat.sub_le _ _)) hc).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (W i).pos.le
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

/-- The spatial Taylor error has order strictly above two, so interpolation
with the vanishing amplitude controls every coefficient at its natural scale. -/
theorem coefficients_small {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ i in l, ‖(W i).centerP‖ ≤ ε * (W i).M ∧
      (W i).centerP.Scaled (ε * (W i).M) (W i).a := by
  obtain ⟨B, hB, hb⟩ := T.exists_gridEstimate hf
  obtain ⟨δ, hδ, hd⟩ := exists_fraction B hε
  have hδ' := hδ.1
  filter_upwards [h.valid, h.amplitude (by positivity : 0 < ε * δ ^ 2 / 8),
    h.scale.eventually (gt_mem_nhds hδ')] with i hv hu ha
  let V := W i
  have ha₀ := V.scale.1
  have hm := V.pos
  have hr : 0 < δ / V.a := by positivity
  have hval : ∀ z, ‖z‖ ≤ δ / V.a → |V.centerP.eval z| ≤ ε * δ ^ 2 / 4 * V.M := by
    intro z hz
    have hh := hb.center hv z
    have h₀ : V.a * (1 + ‖z‖) ≤ 2 * δ := by
      change V.a < δ at ha
      linarith [(le_div_iff₀ ha₀).mp hz]
    have h₁ : B * V.d * (1 + ‖z‖) ^ (7 / 3 : ℝ) ≤ ε * δ ^ 2 / 8 * V.M := by
      rw [Window.d, show B * (V.M * V.a ^ (7 / 3 : ℝ)) * (1 + ‖z‖) ^ (7 / 3 : ℝ) =
          B * (V.a * (1 + ‖z‖)) ^ (7 / 3 : ℝ) * V.M by
        rw [Real.mul_rpow ha₀.le (by positivity)]; ring]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) h₀ (by norm_num)) hB).trans hd) hm.le
    rw [abs_sub_comm] at hh
    have he := norm_le_norm_sub_add (V.centerP.eval z) (V.A 0 z)
    simp only [Real.norm_eq_abs] at he
    exact he.trans ((add_le_add (hh.trans h₁) (hu 0 z)).trans_eq (by ring))
  obtain ⟨hl, hq⟩ := V.centerP.parts_le_of_eval hr hval
  have hδ₂ : δ ^ 2 ≤ δ := pow_le_of_le_one hδ'.le hδ.2 (by decide)
  have he := mul_pos hε hm
  refine ⟨?_, ⟨he.le, (mul_le_of_le_one_left hm.le hε').trans V.center.derivatives.amplitude.2⟩,
    V.center.derivatives.scale, ?_, ?_⟩
  · have h₁ : 1 ≤ δ / V.a := (one_le_div ha₀).mpr (le_of_lt ha)
    apply (V.centerP.norm_le_of_eval fun z hz ↦ hval z (hz.trans h₁)).trans
    linarith only [mul_le_of_le_one_right he.le (hδ₂.trans hδ.2)]
  · apply le_of_mul_le_mul_right _ hr
    apply hl.trans
    rw [mul_assoc (ε * V.M), mul_div_cancel₀ _ ha₀.ne']
    linarith only [mul_le_mul_of_nonneg_left hδ₂ he.le, mul_pos he hδ']
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    exact hq.trans_eq (by field_simp; ring)

theorem derivatives : ∀ᶠ i in l, (W i).centerP.Scaled (W i).M ((W i).a / 4) := by
  filter_upwards [h.coefficients_small (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num)] with i hi
  let V := W i
  have ha := V.scale.1
  refine ⟨V.center.derivatives.amplitude, ⟨by positivity, by linarith [V.scale.2]⟩,
    hi.2.linear.trans ?_, hi.2.quadratic.trans_eq ?_⟩
  · change 1 / 16 * V.M * V.a ≤ _
    linarith [mul_pos V.pos ha]
  · ring
end Expanding
end

variable {T : q.FitChart hs g} {hf : LipschitzWith L f} {ι : Type*} {l : Filter ι}
variable {W : ι → T.Window hf}

/-! Local improvement of the residual for expanding windows. -/

namespace Expanding
variable (h : Expanding l W)
include h

theorem cubic : Tendsto (fun i ↦ (W i).M * (W i).a ^ 3 / (W i).d) l (𝓝 0) := by
  have ht := h.scale.rpow_const (p := (2 / 3 : ℝ)) (by right; norm_num)
  rw [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] at ht
  apply ht.congr'
  filter_upwards with i
  rw [Window.d, mul_div_mul_left _ _ (W i).pos.ne', ← Real.rpow_natCast,
    ← Real.rpow_sub (W i).scale.1]
  norm_num

theorem upstream (j : ℕ) (b : ℝ) :
    ∀ᶠ i in l, ((W i).r - b)⁻¹ ≤ (W i).a ^ 2 ∧
      T.Controlled ((W i).v ((W i).k - j)) ((W i).r - b) (W i).θ (W i).M (W i).a := by
  filter_upwards [h.late.eventually (eventually_ge_atTop (2 * j)),
    h.far.eventually (eventually_ge_atTop (2 * b)),
    h.far.eventually (eventually_ge_atTop (T.radius + b)),
    h.radius.eventually (eventually_ge_atTop 2)] with i hi hr hr' hscale
  have hr₀ : T.radius ≤ (W i).r - b := by linarith
  have hr₁ : (W i).r ≤ 2 * ((W i).r - b) := by linarith
  constructor
  · rw [inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le (T.radius_ge.trans hr₀))]
    linarith only [hscale, mul_le_mul_of_nonneg_right hr₁ (sq_nonneg (W i).a)]
  · exact (W i).control _ (Nat.sub_le _ _) (by exact_mod_cast
      (show (W i).k ≤ 2 * ((W i).k - j) by omega)) _ hr₀ hr₁ _

theorem incoming (j : ℕ) :
    let b := s.phaseSpeed * (j * rotationPeriod ω₀)
    ∃ P, IncomingFit (q := q) (hs := hs) (g := g) hf l (fun i ↦ (W i).v)
      (fun i ↦ (W i).k - j) (fun i ↦ (W i).r - b) (fun i ↦ (W i).θ) (fun i ↦ (W i).d)
      j P (fun i ↦ (W i).M) (fun i ↦ (W i).a) := by
  let b := s.phaseSpeed * (j * rotationPeriod ω₀)
  let P := fun i ↦ T.coefficients ((W i).v ((W i).k - j)) ((W i).r - b) (W i).θ
  have hu := h.upstream j b
  refine ⟨P, .of_forall fun i ↦ (W i).orbit, ?_,
    ?_, ?_, ?_, h.small, h.scale, h.d_small, h.cubic, ?_⟩
  · exact tendsto_atTop_add_const_right l (-b) h.far
  · exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ (W i).bound _ (Nat.sub_le _ _)) h.small
  · refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h.small
    filter_upwards [h.late.eventually (eventually_ge_atTop j)] with i hi
    exact (W i).bound _ (Nat.sub_add_cancel hi).le
  · exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (hu.mono fun _ hh ↦ hh.2.size) h.small
  · filter_upwards [hu] with i hi
    exact ⟨(W i).d_pos, (W i).scale.1, hi.2.derivatives, hi.1, hi.2.error⟩

include hD hH in
/-- Choose one sufficiently long return before passing to the limit in the
windows. The transported error has subcubic growth on the whole plane. -/
theorem local_approximation (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ P : PlanarQuadratic, ∀ x : ℝ^2, ‖x‖ ≤ R →
      ‖((W i).d)⁻¹ • T.residual ((W i).v (W i).k) (W i).r (W i).θ x -
        s.quadraticPhase (q.phase (W i).r (W i).θ) P x‖ ≤ ε := by
  have ht : Tendsto (fun j : ℕ ↦ (j : ℝ) * rotationPeriod ω₀) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (rotationPeriod_pos ω₀)
  have ha := s.eventually_planarReturn_model (R := R + 2 * Real.pi / |K|)
    (residualBound_nonneg K) (half_pos hε)
  obtain ⟨j, hj, hj'⟩ := ((eventually_gt_atTop 0).and (ht.eventually ha)).exists
  obtain ⟨_, hfit⟩ := h.incoming j
  obtain ⟨e, he, hpredict⟩ := hfit.exists_residual_prediction T hD hH hj
  filter_upwards [he, hpredict R _ (half_pos hε), h.late.eventually (eventually_ge_atTop j)]
    with i hi hv hk
  let d := q.offset (W i).r (W i).θ
  obtain ⟨P, hP⟩ := hv
  obtain ⟨Q, hQ⟩ := hj' (e i) hi
  refine ⟨P + Q.shift (euclideanPlaneCoordinates d), fun x hx ↦ ?_⟩
  have h₁ := hP x hx
  rw [Nat.sub_add_cancel hk, sub_add_cancel] at h₁
  have h₂ := hQ (x + d) ((norm_add_le _ _).trans (add_le_add hx (q.norm_offset_le _ _)))
  rw [s.quadraticPhase_translate, add_zero, show K * d 0 = q.phase (W i).r (W i).θ by
    unfold d; rw [offset, planePhaseShift_zero, mul_div_cancel₀ _ hw.wavenumber]] at h₂
  rw [s.quadraticPhase_add, ← sub_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans_eq (add_halves ε))

include hD hH in
theorem local_improvement (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x : ℝ^2, ‖x‖ ≤ R →
      ‖T.residual ((W i).v (W i).k) (W i).r (W i).θ x‖ ≤ ε * (W i).d := by
  let S := max R T.reconstruction.radius
  obtain ⟨δ, hδ, hc⟩ := T.reconstruction.small_of_approximation
    (show T.reconstruction.radius ≤ S from le_max_right _ _) hε
  filter_upwards [h.local_approximation hD hH S hδ] with i hi
  obtain ⟨P, hP⟩ := hi
  intro x hx
  have hh := hc _ _ P (T.read_residual ((W i).small _ le_rfl) (W i).radius _ ((W i).d)⁻¹)
    hP x (hx.trans (le_max_left _ _))
  rw [Pi.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg (W i).d_pos.le,
    inv_mul_le_iff₀ (W i).d_pos, mul_comm (W i).d] at hh
  exact hh
end Expanding

/-! Any remaining obstruction is a residual at a distance tending
to infinity inside the fitting window. -/
def Window.Miss (V : T.Window hf) (x : ℝ^2) : Prop :=
  V.M * (V.a / 4) ^ (7 / 3 : ℝ) * (1 + ‖x‖) ^ (7 / 3 : ℝ) <
    ‖T.residual (V.v V.k) V.r V.θ x‖

def fraction := (4 : ℝ)⁻¹ ^ (7 / 3 : ℝ)

theorem fraction_pos : 0 < fraction := by unfold fraction; positivity

theorem Window.miss_iff (V : T.Window hf) (x : ℝ^2) :
    V.Miss x ↔ fraction * V.d * (1 + ‖x‖) ^ (7 / 3 : ℝ) <
      ‖T.residual (V.v V.k) V.r V.θ x‖ := by
  unfold Miss fraction d
  rw [div_eq_mul_inv, Real.mul_rpow V.scale.1.le (by positivity)]
  ring_nf

/-- Beyond the fitting window, the quadratic growth estimate with small
coefficients is dominated by the target error of order 7/3. -/
theorem Expanding.miss_bound (h : Expanding l W) :
    ∀ᶠ i in l, ∀ x, (W i).Miss x → (W i).a * ‖x‖ ≤ 1 := by
  obtain ⟨B, hB, hb⟩ := T.exists_residual_growth
  have hB₀ := zero_lt_one.trans_le hB
  let ε := min 1 (fraction / B)
  have hε := lt_min zero_lt_one (div_pos fraction_pos hB₀)
  have hc : B * ε ≤ fraction := by rw [mul_comm]; exact (le_div_iff₀ hB₀).mp (min_le_right _ _)
  filter_upwards [h.coefficients_small hε (min_le_left _ _), h.uniform ε hε] with i hi hu
  let V := W i
  intro x hx
  by_contra! hlarge
  have hr : 1 ≤ V.a * (1 + ‖x‖) := by
    rw [mul_add, mul_one]
    exact le_add_of_nonneg_of_le V.scale.1.le hlarge.le
  apply ((V.miss_iff x).mp hx).not_ge
  apply (hb (hu _ le_rfl) hi.1 hi.2 x hr).trans
  rw [← mul_assoc, Window.d, mul_assoc fraction, mul_assoc V.M,
    ← Real.mul_rpow V.scale.1.le (by positivity), ← mul_assoc, ← Real.rpow_natCast]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hc V.pos.le)
    (Real.rpow_le_rpow_of_exponent_le hr (by norm_num)) (by positivity) (mul_nonneg fraction_pos.le V.pos.le)

/-- Diverging observation scales inside the fitting window. -/
structure Observation (l : Filter ι) (W : ι → T.Window hf) (E : ι → ℝ) : Prop
    extends Expanding l W where
  large : Tendsto E l atTop
  bounded : ∀ᶠ i in l, (W i).a * E i ≤ 1

include hD hH in
theorem Expanding.observation (h : Expanding l W) {x : ι → ℝ^2} (hx : ∀ᶠ i in l, (W i).Miss (x i)) :
    Observation l W (fun i ↦ ‖x i‖) := by
  refine ⟨h, tendsto_atTop.mpr ?_, (h.miss_bound.and hx).mono fun i hi ↦ hi.1 _ hi.2⟩
  intro R
  filter_upwards [h.local_improvement hD hH R fraction_pos, hx] with i hi hi'
  by_contra! hh
  exact ((W i).miss_iff _ |>.mp hi').not_ge ((hi _ hh.le).trans (le_mul_of_one_le_right
    (mul_pos fraction_pos (W i).d_pos).le (Real.one_le_rpow (le_add_of_nonneg_right
      (norm_nonneg _)) (by norm_num))))

include hD hH in
theorem windowControl_of_observation
    (improve : ∀ (l : Filter ℝ) (W : ℝ → T.Window hf) (x : ℝ → ℝ^2),
      Observation l W (fun i ↦ ‖x i‖) →
      ∀ᶠ i in l, ‖T.residual ((W i).v (W i).k) (W i).r (W i).θ (x i)‖ ≤
        fraction * (W i).d * ‖x i‖ ^ (7 / 3 : ℝ)) : T.HasWindowControl hf := by
  apply windowControl_of_improvement
  intro V hv
  let S := {i | ∃ x, (V i).Miss x}
  choose! x hx using (show ∀ i ∈ S, ∃ x, (V i).Miss x from fun _ hi ↦ hi)
  have he : ∀ᶠ i in atTop ⊓ 𝓟 S, (V i).Miss (x i) := eventually_inf_principal.mpr (.of_forall hx)
  have ho := (hv.mono inf_le_left).observation hD hH he
  filter_upwards [hv.derivatives, eventually_inf_principal.mp (improve _ _ _ ho)] with i hi hb
  refine ⟨(V i).center.size, hi, fun y ↦ ?_⟩
  by_contra! hh
  have hi' : i ∈ S := ⟨y, hh⟩
  exact ((V i).miss_iff _ |>.mp (hx i hi')).not_ge ((hb hi').trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      (le_add_of_nonneg_left zero_le_one) (by norm_num)) (mul_pos fraction_pos (V i).d_pos).le))

/-! Every fixed parabolic cylinder on the observation scale stays
within the region of uniform estimates. -/

namespace Window
variable (V : T.Window hf)

def Covers (S : ℝ) : Prop := ∀ j : ℕ, (j : ℝ) ≤ S ^ 2 + 1 → ∀ y, ‖y‖ ≤ S → V.Ready j y

theorem covers_of_large {S : ℝ} (hS : 1 ≤ S) (ht : 4 * S ^ 2 ≤ V.k)
    (hr : 2 * (2 * drift (s := s) + planeFactor) * S ^ 2 ≤ V.r) : V.Covers S := by
  intro j hj y hy
  have hb := drift_pos (s := s)
  have hc := planeFactor_pos
  have hs : S ≤ S ^ 2 := le_self_pow₀ hS (by decide)
  have hj' : (j : ℝ) ≤ 2 * S ^ 2 := by linarith
  have h₁ : ‖planeVector y‖ ≤ planeFactor * S ^ 2 :=
    (norm_planeVector_le _).trans (mul_le_mul_of_nonneg_left (hy.trans hs) hc.le)
  have h₂ : V.r / 2 + ‖planeVector y‖ ≤ (V.grid j).r := by
    change _ ≤ V.r - j * drift (s := s)
    linarith only [hr, h₁, mul_le_mul_of_nonneg_right hj' hb.le]
  have h₃ : V.r / 2 ≤ (V.grid j).r := by linarith [norm_nonneg (planeVector y)]
  have he := ((V.grid j).site y).radius ((half_pos V.r_pos).le.trans h₃)
  refine ⟨?_, h₃, by linarith [(abs_le.mp he).2]⟩
  exact_mod_cast (show 2 * (j : ℝ) ≤ (V.k : ℝ) by linarith)
end Window

namespace Observation
variable {E : ι → ℝ} (h : Observation l W E)
include h

theorem covers {R : ℝ} (hR : 1 ≤ R) : ∀ᶠ i in l, (W i).Covers (R * E i) := by
  let A := 2 * (2 * Window.drift (s := s) + planeFactor)
  have h₀ := Window.drift_pos (s := s)
  have h₁ := planeFactor_pos
  have hA : 0 ≤ A := by unfold A; positivity
  filter_upwards [h.large.eventually (eventually_ge_atTop 1), h.bounded,
    h.time.eventually (eventually_ge_atTop (4 * R ^ 2)),
    h.radius.eventually (eventually_ge_atTop (A * R ^ 2))] with i he ha ht hr
  have hh := (W i).scale.1
  have hsq : (R * E i) ^ 2 * (W i).a ^ 2 ≤ R ^ 2 := by
    rw [← mul_pow, mul_assoc, mul_comm (E i)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity) ha) _
  apply Window.covers_of_large _ (one_le_mul_of_one_le_of_one_le hR he)
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hh)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)).trans ht
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hh)
    rw [mul_assoc _ ((R * E i) ^ 2)]
    exact (mul_le_mul_of_nonneg_left hsq hA).trans hr
end Observation

/-! Uniform fixed-size comparisons on the selected windows. -/

namespace Window
variable (V : T.Window hf)

def Comparisons (R C : ℝ) : Prop :=
  ∀ j : ℕ, 2 * j ≤ V.k → ∀ r ≥ V.r / 2, ∀ θ ρ α x, PolarDisplacement r θ ρ α x →
    ‖x‖ ≤ R → T.radius ≤ ρ ∧
    ‖T.coefficients (V.v (V.k - j)) ρ α -
      (T.coefficients (V.v (V.k - j)) r θ).shift (euclideanPlaneCoordinates x)‖ ≤ C * V.d

def Evolution (C : ℝ) : Prop :=
  ∀ j : ℕ, 2 * (j + 1) ≤ V.k → ∀ r ≥ V.r / 2, ∀ θ : ℝ,
    ‖T.coefficients (V.v (V.k - j)) (r + drift (s := s)) θ -
      g.advancedPolynomial (T.coefficients (V.v (V.k - (j + 1))) r θ)
        (rotationPeriod ω₀)‖ ≤ C * V.d
end Window

namespace Expanding
variable (h : Expanding l W)
include h

theorem comparisons (R : ℝ) : ∃ C ≥ 0, ∀ᶠ i in l, (W i).Comparisons R C := by
  obtain ⟨C, hC, S, hS, hc⟩ := T.exists_local_coefficient_bound R
  have hs : 0 < S := by linarith
  refine ⟨C, hC, ?_⟩
  filter_upwards [h.valid, h.far.eventually (eventually_ge_atTop (8 * S)),
    h.scale.eventually (gt_mem_nhds (by positivity : 0 < 1 / S))] with i hv hr ha
  intro j hj r hr' θ ρ α x hd hx
  exact hc (hv.control hj hr' θ) ((W i).small _ (Nat.sub_le _ _)) hv.small hv.size
    (W i).scale.1 (hv.inv hr') (by linarith) ((le_div_iff₀ hs).mp ha.le) hd hx

include hD hH in
theorem evolution : ∃ C ≥ 0, ∀ᶠ i in l, (W i).Evolution C := by
  obtain ⟨C, hC, δ, hδ, hc⟩ := T.exists_controlled_step hf hD hH (by decide : 0 < (1 : ℕ))
  simp only [Nat.cast_one, one_mul] at hc
  refine ⟨C, hC, ?_⟩
  filter_upwards [h.valid, h.small.eventually (gt_mem_nhds hδ)] with i hv hm
  intro j hj r hr θ
  rw [show (W i).k - j = (W i).k - (j + 1) + 1 by omega]
  exact hc (W i).v (W i).orbit _ ((W i).small _ (by omega)) r (hv.radius hr) θ _ _
    (hv.control hj hr θ) hm.le (W i).scale.1 (hv.inv hr)
end Expanding

/-! Local Taylor estimates in the fixed orientation of the moving grid.
We retain the gain from the angular error explicitly. -/

namespace Window
variable (V : T.Window hf)

def angular (S : ℝ) : ℝ := V.M * V.a * (S / V.r)

theorem angular_nonneg {S : ℝ} (hS : 0 ≤ S) : 0 ≤ V.angular S :=
  mul_nonneg (mul_pos V.pos V.scale.1).le (div_nonneg hS V.r_pos.le)

variable {V} {y : ℝ × ℝ} {j : ℕ} {S : ℝ}

theorem Ready.direction (hy : V.Ready j y) (hs : ‖y‖ ≤ S) :
    2 * ‖planeVector y‖ / (V.grid j).r ≤ 4 * planeFactor * (S / V.r) := by
  apply (div_le_div₀
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (mul_nonneg planeFactor_pos.le ((norm_nonneg y).trans hs)))
    (mul_le_mul_of_nonneg_left ((norm_planeVector_le _).trans
    (mul_le_mul_of_nonneg_left hs planeFactor_pos.le)) (by norm_num : (0 : ℝ) ≤ 2))
    (half_pos V.r_pos) hy.origin).trans_eq
  ring
end Window

theorem GridEstimate.unrotated {B : ℝ} (h : T.GridEstimate hf B) (hB : 0 ≤ B)
    {V : T.Window hf} (hv : V.Valid) {j : ℕ} {y : ℝ × ℝ} (hy : V.Ready j y)
    {S R : ℝ} (hs : ‖y‖ ≤ S) (hr : V.a * (planeFactor * R) ≤ 1) (w : ℝ × ℝ) (hw : ‖w‖ ≤ R) :
    |V.A j (y + w) - (V.P j y).eval w| ≤
      B * (1 + R) ^ (7 / 3 : ℝ) * V.d + 24 * planeFactor ^ 2 * R * V.angular S := by
  have ha := V.scale.1
  have hm := V.pos
  have hr' := planeFactor_pos
  have hs' := (norm_nonneg y).trans hs
  have hp := V.r_pos
  let G := V.grid j
  have hh := h V hv j y hy w
  have h₁ : |V.A j (y + w) - (V.P j y).eval (G.transition y w)| ≤
      B * (1 + R) ^ (7 / 3 : ℝ) * V.d := by
    rw [mul_right_comm B]
    exact hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (add_le_add le_rfl hw) (by norm_num)) (mul_nonneg hB V.d_pos.le))
  have hR := mul_le_mul_of_nonneg_left hw hr'.le
  have h₂ := (hy.control hv).derivatives.eval_difference_le
    ((mul_le_mul_of_nonneg_left ((G.transition_le y w).trans hR) ha.le).trans hr)
    ((mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (norm_nonneg w) planeFactor_ge).trans
      hR) ha.le).trans hr)
  change ‖(V.P j y).eval (G.transition y w) - (V.P j y).eval w‖ ≤ _ at h₂
  rw [Real.norm_eq_abs] at h₂
  apply (abs_sub_le _ ((V.P j y).eval (G.transition y w)) _).trans
  refine add_le_add h₁ (h₂.trans ?_)
  apply (mul_le_mul_of_nonneg_left ((G.transition_error hy.origin_pos y w).trans
    (mul_le_mul (hy.direction hs) ((norm_planeVector_le _).trans hR)
      (norm_nonneg _) (by positivity))) (by positivity : 0 ≤ 6 * V.M * V.a)).trans_eq
  unfold Window.angular
  ring

theorem Expanding.unrotated (h : Expanding l W) {R : ℝ} (hR : 0 < R) :
    ∃ C ≥ 0, ∀ᶠ i in l, ∀ j y, (W i).Ready j y → ∀ S ≥ ‖y‖, ∀ w, ‖w‖ ≤ R →
      |(W i).A j (y + w) - ((W i).P j y).eval w| ≤ C * ((W i).d + (W i).angular S) := by
  obtain ⟨B, hB, hb⟩ := T.exists_gridEstimate hf
  have ht := planeFactor_pos
  let C := B * (1 + R) ^ (7 / 3 : ℝ) + 24 * planeFactor ^ 2 * R
  refine ⟨C, by unfold C; positivity, ?_⟩
  filter_upwards [h.valid, h.scale.eventually (gt_mem_nhds
    (by positivity : 0 < 1 / (planeFactor * R)))] with i hv hi
  intro j y hy S hs w hw
  apply (hb.unrotated hB hv hy hs ((le_div_iff₀ (by positivity)).mp hi.le) w hw).trans
  rw [mul_add C]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (W i).d_pos.le)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      ((W i).angular_nonneg ((norm_nonneg _).trans hs)))

/-! The radial advance of each fit and the translation of the grid
agree up to a small angular correction. -/

namespace Window
variable {V : T.Window hf} {C B : ℝ} {j : ℕ} {S : ℝ} {y : ℝ × ℝ}

theorem evolution_error (hv : V.Valid) (he : V.Evolution C)
    (hc : V.Comparisons (2 * drift (s := s)) B)
    (ha : V.a * (2 * drift (s := s)) ≤ 1) (hy : V.Ready (j + 1) y) (hs : ‖y‖ ≤ S) :
    |V.A j y - ((V.P (j + 1) y).value + rotationPeriod ω₀ * g.phaseRate (V.P (j + 1) y))| ≤
      (C + B) * V.d + 24 * drift (s := s) * planeFactor * V.angular S := by
  let G := V.grid (j + 1)
  let b := drift (s := s)
  let r := G.radius y
  let θ := G.angle y
  let P := T.coefficients (V.v (V.k - j)) (r + b) θ
  have hb : 0 < b := drift_pos
  obtain ⟨x, hd, hx, hx'⟩ := G.advance_displacement hb.le hy.origin_pos y
  rw [show G.advance b = V.grid j from V.advance_grid j] at hd
  have h₀ : V.r / 2 ≤ r := hy.site
  have h₁ := h₀.trans (le_add_of_nonneg_right hb.le)
  have hj : 2 * j ≤ V.k := by have := hy.time; omega
  have hP : P.Scaled V.M V.a := (hv.control hj h₁ θ).derivatives
  obtain ⟨hr, hh⟩ := hc _ hj _ h₁ _ _ _ _ hd hx
  have hm := V.pos
  have ha₀ := V.scale.1
  have hs₀ := (norm_nonneg _).trans hs
  have hr₀ := V.r_pos
  have hp := planeFactor_pos
  have h₂ : ‖P.eval (euclideanPlaneCoordinates x) - P.value‖ ≤
      24 * b * planeFactor * V.angular S := by
    have hz := (norm_plane_coordinates_le x).trans hx
    have ht := hP.eval_difference_le ((mul_le_mul_of_nonneg_left hz ha₀.le).trans ha)
      (z := euclideanPlaneCoordinates x) (y := 0) (by simp)
    rw [PlanarQuadratic.eval_zero, sub_zero] at ht
    apply ht.trans
    have h₃ := (norm_plane_coordinates_le x).trans (hx'.trans
      (mul_le_mul_of_nonneg_left (hy.direction hs) hb.le))
    apply (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 6 * V.M * V.a)).trans_eq
    unfold angular
    ring
  have h₃ := he _ hy.time _ hy.site θ
  have h₄ : ‖V.A j y - P.eval (euclideanPlaneCoordinates x)‖ ≤ B * V.d := by
    rw [A, T.gridAmplitude_eq hr]
    exact (PlanarQuadratic.norm_value_le _).trans hh
  rw [← Real.norm_eq_abs]
  apply (norm_sub_le_norm_sub_add_norm_sub _ P.value _).trans
  apply (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₄ h₂))
    ((PlanarQuadratic.norm_value_le _).trans h₃)).trans_eq
  unfold b
  ring
end Window

include hD hH in
theorem Expanding.grid_evolution (h : Expanding l W) :
    ∃ C ≥ 0, ∀ᶠ i in l, ∀ j y, (W i).Ready (j + 1) y → ∀ S ≥ ‖y‖,
      |(W i).A j y - (((W i).P (j + 1) y).value +
        rotationPeriod ω₀ * g.phaseRate ((W i).P (j + 1) y))| ≤
          C * ((W i).d + (W i).angular S) := by
  let b := Window.drift (s := s)
  have hb : 0 < b := Window.drift_pos
  have hp := planeFactor_pos
  obtain ⟨C, hC, hc⟩ := h.evolution hD hH
  obtain ⟨B, hB, he⟩ := h.comparisons (2 * b)
  refine ⟨C + B + 24 * b * planeFactor, by positivity, ?_⟩
  filter_upwards [h.valid, hc, he, h.scale.eventually
    (gt_mem_nhds (by positivity : 0 < 1 / (2 * b)))] with i hv hi hi' ha
  intro j y hy S hs
  apply (Window.evolution_error hv hi hi' ((le_div_iff₀ (by positivity)).mp ha.le) hy hs).trans
  rw [mul_add _ (W i).d]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (W i).d_pos.le)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      ((W i).angular_nonneg ((norm_nonneg _).trans hs)))

/-! Spatial variation of the nonlinear part of the predicted phase
speed. The estimate gains one derivative from the quadratic fit. -/
private theorem sq_difference {M a C x y : ℝ}
    (hx : ‖x‖ ≤ M * a) (hy : ‖y‖ ≤ M * a) (hd : ‖x - y‖ ≤ C * (M * a ^ 2)) :
    ‖x ^ 2 - y ^ 2‖ ≤ 2 * C * (M ^ 2 * a ^ 3) := by
  rw [sq_sub_sq, norm_mul]
  exact (mul_le_mul ((norm_add_le _ _).trans (add_le_add hx hy)) hd (norm_nonneg _)
    (add_nonneg ((norm_nonneg _).trans hx) ((norm_nonneg _).trans hy))).trans_eq (by ring)

private theorem rate_difference {P Q : PlanarQuadratic} {M a C : ℝ} (hC : 0 ≤ C)
    (hp' : P.Scaled M a) (hq : Q.Scaled M a) {z : ℝ × ℝ} (hz : ‖z‖ ≤ planeFactor)
    (hd : ‖Q - P.shift z‖ ≤ C * (M * a ^ (7 / 3 : ℝ))) (ha : 0 < a) :
    ‖g.rate Q - g.rate P‖ ≤ (‖g.bxx‖ + ‖g.byy‖) * (2 * (C + 2 * planeFactor)) *
      (M ^ 2 * a ^ 3) := by
  have hc := planeFactor_pos
  have hm := hp'.amplitude.1
  have h₁ : a ^ (7 / 3 : ℝ) ≤ a ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ha hp'.scale.2 (by norm_num)
  have he := hd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hm) hC)
  have h₂ : 2 * ‖P.quadraticPart‖ * ‖z‖ ≤ 2 * (M * a ^ 2) * planeFactor :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp'.quadratic (by norm_num)) hz
      (norm_nonneg _) (by positivity)
  obtain ⟨hl, hr⟩ := P.norm_gradient_sub z 0
  rw [PlanarQuadratic.first_zero, sub_zero] at hl
  rw [PlanarQuadratic.second_zero, sub_zero] at hr
  have h₃ : C * (M * a ^ 2) + 2 * (M * a ^ 2) * planeFactor =
      (C + 2 * planeFactor) * (M * a ^ 2) := by ring
  have hx := (norm_sub_le_norm_sub_add_norm_sub Q.dx (P.first z) P.dx).trans
    ((add_le_add ((Q - P.shift z).norm_dx_le.trans he) (hl.trans h₂)).trans_eq h₃)
  have hy := (norm_sub_le_norm_sub_add_norm_sub Q.dy (P.second z) P.dy).trans
    ((add_le_add ((Q - P.shift z).norm_dy_le.trans he) (hr.trans h₂)).trans_eq h₃)
  have hx' := sq_difference (Q.linearPart.norm_dx_le.trans hq.linear)
    (P.linearPart.norm_dx_le.trans hp'.linear) hx
  have hy' := sq_difference (Q.linearPart.norm_dy_le.trans hq.linear)
    (P.linearPart.norm_dy_le.trans hp'.linear) hy
  unfold BlochPhaseSplit.GradientCorrectors.rate
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx' (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hy' (norm_nonneg _))).trans_eq (by ring)

def Window.RateBound (V : T.Window hf) (C : ℝ) : Prop :=
  ∀ S ≥ 1, V.Covers S → ∀ j : ℕ, (j : ℝ) ≤ S ^ 2 + 1 → ∀ y, ‖y‖ ≤ S →
    ‖g.rate (V.P j y) - g.rate (V.P j 0)‖ ≤ C * (V.M ^ 2 * V.a ^ 3 * S)

theorem Expanding.rate_bound (h : Expanding l W) : ∃ C ≥ 0, ∀ᶠ i in l, (W i).RateBound C := by
  obtain ⟨C, hC, hc⟩ := h.comparisons planeFactor
  let B := (‖g.bxx‖ + ‖g.byy‖) * (2 * (C + 2 * planeFactor))
  have he := planeFactor_pos
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B * 2, by positivity, ?_⟩
  filter_upwards [h.valid, hc] with i hv hi
  intro S hS hs j hj y hy
  let V := W i
  have ha := V.scale.1
  have ht (z) (hz : ‖z‖ ≤ S) (w : ℝ × ℝ) (hw : ‖w‖ ≤ 1) (hw' : ‖z + w‖ ≤ S) :
      ‖g.rate (V.P j (z + w)) - g.rate (V.P j z)‖ ≤ B * (V.M ^ 2 * V.a ^ 3) := by
    have hz' := hs j hj z hz
    have h₁ := ((V.grid j).norm_offset z w).trans (mul_le_of_le_one_right he.le hw)
    have h₂ := (hi _ hz'.time _ hz'.site _ _ _ _ ((V.grid j).step z w) h₁).2
    exact rate_difference hC (hz'.control hv).derivatives
      ((hs j hj _ hw').control hv).derivatives ((norm_plane_coordinates_le _).trans h₁) h₂ ha
  have hh := norm_sub_le_of_unit_increment (u := fun z ↦ g.rate (V.P j z))
    (convex_closedBall 0 S) (by positivity : 0 ≤ B * (V.M ^ 2 * V.a ^ 3))
    (fun x hx z hz hd ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right] at hx hz
      simpa using ht z hz (x - z) hd (by simpa using hx))
    (show y ∈ Metric.closedBall 0 S by simpa) (Metric.mem_closedBall_self (by positivity))
  rw [sub_zero] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (by linarith : 1 + ‖y‖ ≤ 2 * S)
    (by positivity : 0 ≤ B * (V.M ^ 2 * V.a ^ 3))).trans_eq (by ring))

/-! Approximate discrete heat evolution. The spatially constant part
of the nonlinear rate will cancel upon taking differences. -/

namespace Window
variable (V : T.Window hf)

def X := rotationPeriod ω₀ * s.longitudinalDiffusion

def Y := rotationPeriod ω₀ * s.transverseDiffusion

theorem X_pos : 0 < X (s := s) := mul_pos (rotationPeriod_pos ω₀) s.longitudinalDiffusion_pos

theorem Y_pos : 0 < Y (s := s) := mul_pos (rotationPeriod_pos ω₀) s.transverseDiffusion_pos

def heatError (S : ℝ) := V.d + V.angular S + V.M ^ 2 * V.a ^ 3 * S

def forcing (j : ℕ) := rotationPeriod ω₀ * g.rate (V.P (j + 1) 0)

def HeatStep (R C : ℝ) : Prop :=
  ∀ S ≥ 1, V.Covers S → ∀ j : ℕ, (j : ℝ) ≤ S ^ 2 → ∀ y, ‖y‖ ≤ S →
    ∀ h ∈ Icc R (3 * R),
    |V.A j y - DiscreteHeat.average (X (s := s)) (Y (s := s)) h (V.A (j + 1)) y -
      V.forcing j| ≤ C * V.heatError S
end Window

namespace Expanding
open Window

variable (h : Expanding l W)
include h

theorem average_bound {R : ℝ} (hR : 1 ≤ R) (hw' : 2 * (X (s := s) + Y (s := s)) ≤ R ^ 2) :
    ∃ C ≥ 0, ∀ᶠ i in l, ∀ j y, (W i).Ready j y → ∀ S ≥ ‖y‖, ∀ t ∈ Icc R (3 * R),
    |DiscreteHeat.average (X (s := s)) (Y (s := s)) t ((W i).A j) y -
      (((W i).P j y).value + rotationPeriod ω₀ * s.linearPhaseRate ((W i).P j y))| ≤
        C * ((W i).d + (W i).angular S) := by
  obtain ⟨C, hC, hc⟩ := h.unrotated (by linarith : 0 < 3 * R)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc] with i hi
  intro j y hy S hs t ht
  have ht₀ := zero_lt_one.trans_le (hR.trans ht.1)
  have he := hw'.trans (pow_le_pow_left₀ (zero_le_one.trans hR) ht.1 2)
  have hh := DiscreteHeat.average_estimate (X_pos (s := s)).le (Y_pos (s := s)).le ht₀ he
    (u := (W i).A j) (y := y) ((W i).P j y) (d := C * ((W i).d + (W i).angular S))
    (fun z hz ↦ hi j y hy S hs z (hz.trans ht.2))
  unfold X Y at hh
  unfold BlochPhaseSplit.linearPhaseRate
  rw [mul_add (rotationPeriod ω₀), ← add_assoc, ← mul_assoc, ← mul_assoc]
  exact hh

include hD hH in
theorem heat_step {R : ℝ} (hR : 1 ≤ R) (hw' : 2 * (X (s := s) + Y (s := s)) ≤ R ^ 2) :
    ∃ C ≥ 0, ∀ᶠ i in l, (W i).HeatStep R C := by
  obtain ⟨A, hA, ha⟩ := h.average_bound hR hw'
  obtain ⟨B, hB, hb⟩ := h.grid_evolution hD hH
  obtain ⟨C, hC, hc⟩ := h.rate_bound
  have ht := rotationPeriod_pos ω₀
  refine ⟨B + A + rotationPeriod ω₀ * C, by positivity, ?_⟩
  filter_upwards [ha, hb, hc] with i h₁ h₂ h₃
  intro S hS hs j hj y hy t hh
  have hj' : ((j + 1 : ℕ) : ℝ) ≤ S ^ 2 + 1 := by push_cast; linarith
  have hready := hs _ hj' y hy
  let V := W i
  let P := V.P (j + 1) y
  let a := DiscreteHeat.average (X (s := s)) (Y (s := s)) t (V.A (j + 1)) y
  have h₄ := h₁ _ y hready S hy t hh
  have h₅ := h₂ j y hready S hy
  have h₆ := h₃ S hS hs _ hj' y hy
  rw [Real.norm_eq_abs] at h₆
  have he : V.A j y - a - V.forcing j =
      (V.A j y - (P.value + rotationPeriod ω₀ * g.phaseRate P)) -
      (a - (P.value + rotationPeriod ω₀ * s.linearPhaseRate P)) +
      rotationPeriod ω₀ * (g.rate P - g.rate (V.P (j + 1) 0)) := by
    unfold forcing BlochPhaseSplit.GradientCorrectors.phaseRate
    ring
  change |V.A j y - a - V.forcing j| ≤ _
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos ht]
  apply (add_le_add ((abs_sub _ _).trans (add_le_add h₅ h₄))
    (mul_le_mul_of_nonneg_left h₆ ht.le)).trans
  have hd := V.d_pos
  have hm := V.pos
  have hscale := V.scale.1
  have he' := V.angular_nonneg (zero_le_one.trans hS)
  change B * (V.d + V.angular S) + A * (V.d + V.angular S) +
    rotationPeriod ω₀ * (C * (V.M ^ 2 * V.a ^ 3 * S)) ≤
    (B + A + rotationPeriod ω₀ * C) * V.heatError S
  rw [← add_mul, ← mul_assoc (rotationPeriod ω₀), heatError, mul_add _ (V.d + V.angular S)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
end Expanding

/-! After spatial and parabolic time rescaling the entire one-step
error is small relative to the inverse time scale. -/

namespace Window
variable (V : T.Window hf)

def weight (E : ℝ) : ℝ := V.d * E ^ (7 / 3 : ℝ)

theorem weight_pos {E : ℝ} (he : 0 < E) : 0 < V.weight E :=
  mul_pos V.d_pos (Real.rpow_pos_of_pos he _)

theorem recenter_le {E : ℝ} (he : 1 ≤ E) (hc : V.a * E ≤ 1) :
    recenterError V.M V.a V.r E ≤ recenterFactor V.M V.a V.r * V.weight E := by
  have hh := recenterError_le V.pos.le V.scale.1 V.r_pos he hc
  rwa [Real.mul_rpow V.scale.1.le (zero_le_one.trans he), ← mul_assoc V.M] at hh

/-- On the parabolic time scale the spatial terms are exactly the recentering
error, multiplied by the relative radius of the comparison cylinder. -/
theorem heatError_le {E R : ℝ} (he : 1 ≤ E) (hc : V.a * E ≤ 1) (hR : 0 ≤ R) :
    V.heatError (R * E) * E ^ 2 ≤ V.weight E *
      ((E ^ (1 / 3 : ℝ))⁻¹ + R * ((V.r * V.a ^ 2)⁻¹ + V.M)) := by
  have he₀ := zero_lt_one.trans_le he
  have hd : V.weight E * (E ^ (1 / 3 : ℝ))⁻¹ = V.d * E ^ 2 := by
    rw [weight, show E ^ (7 / 3 : ℝ) = E ^ 2 * E ^ (1 / 3 : ℝ) by
      rw [← Real.rpow_natCast, ← Real.rpow_add he₀]; norm_num,
      ← mul_assoc, mul_inv_cancel_right₀ (by positivity)]
  rw [mul_add (V.weight E), hd, mul_left_comm (V.weight E) R,
    mul_comm (V.weight E), add_comm _ V.M]
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (mul_le_mul_of_nonneg_left (V.recenter_le he hc) hR))
  unfold heatError angular recenterError
  ring
end Window

namespace Observation
variable {E : ι → ℝ} (h : Observation l W E)
include h

theorem error_small {R B ε : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ i in l, B * (W i).heatError (R * E i) * (E i) ^ 2 ≤ ε * (W i).weight (E i) := by
  have he := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp h.large).inv_tendsto_atTop
  have ht := (he.add ((h.radius.inv_tendsto_atTop.add h.small).const_mul R)).const_mul B
  simp only [add_zero, mul_zero] at ht
  filter_upwards [h.large.eventually (eventually_ge_atTop 1), h.bounded,
    ht.eventually (gt_mem_nhds hε)] with i hi hi' hh
  rw [mul_assoc B]
  have hb := (W i).heatError_le hi hi' hR
  apply (mul_le_mul_of_nonneg_left hb hB).trans
  rw [mul_left_comm B, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hh.le ((W i).weight_pos (zero_lt_one.trans_le hi)).le

theorem orientation_small {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ i in l, B * ((W i).d + (W i).angular (E i)) ≤ ε * (W i).weight (E i) := by
  filter_upwards [h.large.eventually (eventually_ge_atTop 1),
    h.error_small zero_le_one hB hε] with i hi hh
  rw [one_mul] at hh
  have he := (W i).angular_nonneg (zero_le_one.trans hi)
  have hd := (W i).d_pos
  have ha := (W i).scale.1
  apply le_trans _ hh
  apply le_trans _ (le_mul_of_one_le_right _ (one_le_pow₀ hi))
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hB
  · unfold Window.heatError
    positivity
end Observation

/-! The normalized grid amplitude satisfies the hypotheses of the
quadratic discrete heat estimate. -/

namespace Window
variable (V : T.Window hf)

def normalized (E : ℝ) (j : ℕ) (y : ℝ × ℝ) : ℝ := (V.weight E)⁻¹ * V.A j y

def normalizedFit (E : ℝ) : PlanarQuadratic := (V.weight E)⁻¹ • V.centerP

theorem normalized_bound {E B x z : ℝ} (he : 0 < E) (w : ℝ × ℝ)
    (hx : |x - z| ≤ B * V.d * (1 + ‖w‖) ^ (7 / 3 : ℝ)) :
    |(V.weight E)⁻¹ * x - (V.weight E)⁻¹ * z| ≤ B * ((1 + ‖w‖) / E) ^ (7 / 3 : ℝ) := by
  have hp := V.weight_pos he
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
  apply hx.trans_eq
  rw [weight, Real.div_rpow (by positivity) he.le]
  have h₀ : 0 < E ^ (7 / 3 : ℝ) := by positivity
  field_simp
end Window

theorem GridEstimate.normalized_center {B : ℝ} (hb : T.GridEstimate hf B) {V : T.Window hf}
    (hv : V.Valid) {E : ℝ} (he : 0 < E) (w : ℝ × ℝ) :
    |V.normalized E 0 w - (V.normalizedFit E).eval w| ≤ B * ((1 + ‖w‖) / E) ^ (7 / 3 : ℝ) := by
  rw [Window.normalizedFit, PlanarQuadratic.eval_smul]
  exact V.normalized_bound he _ (hb.center hv w)

theorem GridEstimate.normalized_spatial {B : ℝ} (hb : T.GridEstimate hf B) {V : T.Window hf}
    (hv : V.Valid) {E : ℝ} (he : 0 < E) {j : ℕ} {y : ℝ × ℝ} (hy : V.Ready j y) :
    ∃ P : PlanarQuadratic, ∀ w,
      |V.normalized E j (y + w) - P.eval w| ≤ B * ((1 + ‖w‖) / E) ^ (7 / 3 : ℝ) := by
  refine ⟨(V.weight E)⁻¹ • (V.P j y).precompose ((V.grid j).transition y), fun w ↦ ?_⟩
  rw [PlanarQuadratic.eval_smul, PlanarQuadratic.precompose_eval]
  exact V.normalized_bound he _ (hb V hv j y hy w)

namespace Observation
open Window

variable {E : ι → ℝ} (h : Observation l W E)
include h
include hD hH in
theorem heat {B : ℝ} (hB : 0 ≤ B) (hb : T.GridEstimate hf B) :
    ∃ R, DiscreteHeat.QuadraticHeat l E (X (s := s)) (Y (s := s)) R B
      (fun i ↦ (W i).normalized (E i)) := by
  let R := max 1 (2 * (X (s := s) + Y (s := s)))
  have hR : 1 ≤ R := le_max_left _ _
  have h₂ : 2 * (X (s := s) + Y (s := s)) ≤ R ^ 2 :=
    (le_max_right _ _).trans (le_self_pow₀ hR (by decide))
  obtain ⟨C, hC, hc⟩ := h.toExpanding.heat_step hD hH hR h₂
  refine ⟨R, h.large, X_pos, Y_pos, hR, h₂, hB, ?_, ?_⟩
  · intro S hS
    filter_upwards [h.large.eventually (eventually_gt_atTop 0), h.covers hS,
      h.toExpanding.valid] with i hi hs hv
    intro j hj y hy
    exact hb.normalized_spatial hv hi (hs j (by linarith) y hy)
  · intro S hS ε hε
    filter_upwards [h.large.eventually (eventually_ge_atTop 1), h.covers hS, hc,
      h.error_small (zero_le_one.trans hS) hC hε] with i he hs ht hh
    intro j hj
    refine ⟨((W i).weight (E i))⁻¹ * (W i).forcing j, fun y hy t ht' ↦ ?_⟩
    have hu := ht _ (one_le_mul_of_one_le_of_one_le hS he) hs j hj y hy t ht'
    have h₀ := zero_lt_one.trans_le he
    have hp := (W i).weight_pos h₀
    unfold normalized
    rw [DiscreteHeat.average_mul, ← mul_sub, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hp),
      inv_mul_le_iff₀ hp, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos h₀), mul_comm _ ε]
    exact (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans hh

include hD hH in
theorem improvement {z : ι → ℝ × ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hz : ∀ᶠ i in l, ‖z i‖ ≤ A * E i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, |(W i).A 0 (z i) - (W i).centerP.eval (z i)| ≤ ε * (W i).weight (E i) := by
  obtain ⟨B, hB, hb⟩ := T.exists_gridEstimate hf
  obtain ⟨R, hr⟩ := h.heat hD hH hB hb
  have ht := hr.improvement (P := fun i ↦ (W i).normalizedFit (E i)) hA hz
    (.of_forall fun i ↦ by rw [normalized, (W i).A_zero, normalizedFit, PlanarQuadratic.value_smul])
    (by
      filter_upwards [h.toExpanding.valid, h.large.eventually (eventually_gt_atTop 0)] with i hv hi
      exact hb.normalized_center hv hi)
  filter_upwards [h.large.eventually (eventually_gt_atTop 0),
    (Metric.tendsto_nhds.mp ht) ε hε] with i he hi
  have hp := (W i).weight_pos he
  rw [Real.dist_eq, sub_zero, normalized, normalizedFit, PlanarQuadratic.eval_smul, ← mul_sub,
    abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_lt_iff₀ hp, mul_comm _ ε] at hi
  exact hi.le
end Observation

/-! Applying the scalar estimate on a fixed neighborhood of an
observation point controls all coefficients at that point. -/

namespace Observation
variable {E : ι → ℝ} (h : Observation l W E)
include h
include hD hH in
theorem uniform_improvement {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z, ‖z‖ ≤ 2 * E i →
      |(W i).A 0 z - (W i).centerP.eval z| ≤ ε * (W i).weight (E i) := by
  let P (i : ι) (z : ℝ × ℝ) := |(W i).A 0 z - (W i).centerP.eval z| ≤ ε * (W i).weight (E i)
  have he (i : ι) : ∃ z, (0 ≤ E i → ‖z‖ ≤ 2 * E i) ∧ (P i z → ∀ w, ‖w‖ ≤ 2 * E i → P i w) := by
    by_cases hc : ∀ w, ‖w‖ ≤ 2 * E i → P i w
    · exact ⟨0, fun hi ↦ by rw [norm_zero]; positivity, fun _ ↦ hc⟩
    push Not at hc
    obtain ⟨w, hw, hw'⟩ := hc
    exact ⟨w, fun _ ↦ hw, fun hh ↦ (hw' hh).elim⟩
  choose z hz using he
  have hh : ∀ᶠ i in l, ‖z i‖ ≤ 2 * E i :=
    (h.large.eventually (eventually_ge_atTop 0)).mono fun i hi ↦ (hz i).1 hi
  exact (h.improvement hD hH (by norm_num) hh hε).mono fun i hi ↦ (hz i).2 hi

include hD hH in
theorem fit_improvement {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ y, ‖y‖ ≤ E i → ‖(W i).P 0 y - (W i).centerP.shift y‖ ≤ ε * (W i).weight (E i) := by
  obtain ⟨B, hB, hb⟩ := h.toExpanding.unrotated zero_lt_one
  have hε' : 0 < ε / 8 := by positivity
  filter_upwards [h.uniform_improvement hD hH hε', h.covers (R := 1) le_rfl, hb,
    h.orientation_small hB hε', h.large.eventually (eventually_ge_atTop 1)]
    with i hi hc hu ho he
  rw [one_mul] at hc
  intro y hy
  have hy' := hc 0 (by simp; positivity) y hy
  rw [show ε * (W i).weight (E i) =
    4 * (ε / 8 * (W i).weight (E i) + ε / 8 * (W i).weight (E i)) by ring]
  apply PlanarQuadratic.norm_le_of_eval
  intro z hz
  have hh := hu _ y hy' _ hy z hz
  rw [abs_sub_comm] at hh
  rw [PlanarQuadratic.eval_sub, PlanarQuadratic.shift_eval]
  exact (abs_sub_le _ ((W i).A 0 (y + z)) _).trans
    (add_le_add (hh.trans ho) (hi _ ((norm_add_le _ _).trans (by linarith))))
end Observation

/-! Recenter the spiral model over an entire observation window.
The observation lies inside the original fitting window. -/

namespace Observation
variable {E : ι → ℝ} (h : Observation l W E)
include h

theorem recenter_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ {ρ α : ℝ} {x : ℝ^2}, PolarDisplacement (W i).r (W i).θ ρ α x → ‖x‖ ≤ E i →
      let P := (W i).centerP
      let Q := P.shift (euclideanPlaneCoordinates x)
      ‖Q‖ ≤ T.size ∧ ‖q.spiralFit hs g (W i).r (W i).θ P x - q.spiralFit hs g ρ α Q 0‖ ≤
        ε * (W i).weight (E i) := by
  obtain ⟨A, hA, ha⟩ := q.exists_spiralFit_recenter_bound hs g 0
  have ht := (h.small.add h.radius.inv_tendsto_atTop).const_mul A
  rw [zero_add, mul_zero] at ht
  filter_upwards [h.large.eventually (eventually_ge_atTop (max 1 (1 / |K|))), h.bounded,
    h.valid, ht.eventually (gt_mem_nhds hε)] with i he ha' hv he'
  intro ρ α x hd hx
  let V := W i
  have hE := (max_le_iff.mp he).1
  have h₁ := V.scale.1
  have h₂ := V.r_pos
  have hsmall : 21 * V.M ≤ 1 := hv.small
  have hfar : 4 * E i ≤ V.r := by
    apply le_of_mul_le_mul_left _ h₁
    have hh := pow_le_of_le_one h₁.le V.scale.2 (by decide : 2 ≠ (0 : ℕ))
    linarith only [ha', hv.scale, mul_le_mul_of_nonneg_left hh h₂.le]
  have hP := V.center.derivatives
  have hval := V.center.value_le
  refine ⟨(hP.norm_shift hval hE ha' ((norm_plane_coordinates_le _).trans hx)).trans
    hv.size, ?_⟩
  have hh := ha hd _ hE hfar (by simpa using hx) (by simpa using (max_le_iff.mp he).2)
    _ _ _ hP hval hsmall ha' (hv.inv (by linarith)) 0 (by simp)
  simp only [map_zero, add_zero] at hh
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left (V.recenter_le hE ha') hA).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he'.le (V.weight_pos (by linarith : 0 < E i)).le
end Observation

/-! Transfer the improvement for the scalar grid back to the full
spiral residual and conclude the spatial estimate. -/

namespace Observation
variable {E : ι → ℝ} (h : Observation l W E)
include h

theorem residual_at_site {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ {y : ℝ × ℝ}, ‖y‖ ≤ E i →
      let V := W i
      let G := V.grid 0
      ‖V.v V.k (polarPoint (G.radius y) (G.angle y)) -
        q.spiralFit hs g (G.radius y) (G.angle y) (V.P 0 y) 0‖ ≤ ε * V.weight (E i) := by
  filter_upwards [h.toExpanding.valid, h.covers (R := 1) le_rfl, h.orientation_small
    zero_le_one hε] with i hv hc he
  rw [one_mul] at hc he
  intro y hy
  have hr := hc 0 (by simp; positivity) y hy
  have hh := (hr.control hv).error 0
  simp only [residual, fitResidual, Nat.sub_zero, map_zero, zero_add, norm_zero,
    add_zero, Real.one_rpow, mul_one] at hh
  exact hh.trans ((le_add_of_nonneg_right ((W i).angular_nonneg
    ((norm_nonneg y).trans hy))).trans he)

include hD hH in
theorem residual_improvement {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x : ℝ^2, ‖x‖ ≤ E i →
      ‖T.residual ((W i).v (W i).k) (W i).r (W i).θ x‖ ≤ ε * (W i).weight (E i) := by
  obtain ⟨B, hB, hb⟩ := s.exists_norm_quadraticPhase_le (R := 0) le_rfl
  have ht := add_pos_of_pos_of_nonneg T.reconstruction.tolerance_pos hB
  have h₃ : 0 < ε / 3 := by positivity
  filter_upwards [h.residual_at_site h₃, h.recenter_small h₃,
    h.fit_improvement hD hH (by positivity : 0 < ε / 3 / (T.reconstruction.tolerance + B)),
    h.covers (R := 1) le_rfl, h.valid] with i hi hre hfit hc hv
  rw [one_mul] at hc
  intro x hx
  let V := W i
  let G := V.grid 0
  let y := euclideanPlaneCoordinates x
  let ρ := G.radius y
  let α := G.angle y
  let Q := V.centerP.shift y
  let P := V.P 0 y
  let b := ε / 3 * V.weight (E i)
  have hy : ‖y‖ ≤ E i := (norm_plane_coordinates_le x).trans hx
  have hd : PolarDisplacement V.r V.θ ρ α x := by
    have hh := G.site y
    rw [show G.r = V.r by rw [show G = V.grid 0 from rfl, V.grid_zero],
      show G.θ = V.θ from rfl, show planeVector y = x from planeVector_coordinates x] at hh
    exact hh
  have hy' := hc 0 (by simp; positivity) y hy
  have hρ : T.radius ≤ ρ := hv.radius hy'.site
  obtain ⟨hQ, he⟩ := hre hd hx
  have hP : ‖P‖ ≤ T.size := (T.fits_coefficients (V.small _ le_rfl) hρ α).1
  have hh := T.close ρ hρ α P Q hP hQ 0 (by simpa using T.reconstruction.radius_nonneg)
  have hd' : ‖q.spiralFit hs g ρ α P 0 - q.spiralFit hs g ρ α Q 0‖ ≤ b := by
    apply (norm_le_norm_sub_add _ _).trans ((add_le_add hh (hb _ _ _ (by simp))).trans ?_)
    rw [← add_mul]
    apply (mul_le_mul_of_nonneg_left (hfit _ hy) ht.le).trans_eq
    rw [← mul_assoc, mul_div_cancel₀ _ ht.ne']
  change ‖V.v V.k (rotate V.θ x + polarPoint V.r V.θ) -
    q.spiralFit hs g V.r V.θ V.centerP x‖ ≤ ε * V.weight (E i)
  rw [hd.point]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (q.spiralFit hs g ρ α P 0) _).trans
  apply (add_le_add (hi hy) ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hd' (by rw [norm_sub_rev]; exact he : ‖q.spiralFit hs g ρ α Q 0 -
      q.spiralFit hs g V.r V.θ V.centerP x‖ ≤ b)))).trans_eq
  change b + (b + b) = _
  unfold b
  ring
end Observation

include hD hH in
theorem spatial_control (T : q.FitChart hs g) (hf : LipschitzWith L f) : T.HasWindowControl hf := by
  apply windowControl_of_observation hD hH
  intro l V x h
  filter_upwards [h.residual_improvement hD hH fraction_pos] with i hi
  simpa only [Window.weight, mul_assoc] using hi (x i) le_rfl
end PlanarComparison.FitChart
end SpiralWave
