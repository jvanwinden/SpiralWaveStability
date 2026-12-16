/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Geometry.PolarGeometry

@[expose] public noncomputable section

namespace SpiralWave
open Filter InnerProductSpace Set
open scoped ContDiff Laplacian

def planarDifferential (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem planarDifferential_apply (a b : ℝ) (x : ℝ × ℝ) :
    planarDifferential a b x = x.1 • a + x.2 • b := by
  simp [planarDifferential, mul_comm]

section
/-! Quadratic Taylor polynomials on the plane, with an error bound for
the polynomial and its first and second partial derivatives. -/

section
open Metric

@[ext] structure PlanarQuadratic where
  value : ℝ
  dx : ℝ
  dy : ℝ
  dxx : ℝ
  dxy : ℝ
  dyy : ℝ

namespace PlanarQuadratic
variable (P : PlanarQuadratic)

def eval (z : ℝ × ℝ) : ℝ :=
  P.value + P.dx * z.1 + P.dy * z.2 +
    P.dxx * z.1 ^ 2 / 2 + P.dxy * z.1 * z.2 + P.dyy * z.2 ^ 2 / 2

def first (z : ℝ × ℝ) : ℝ := P.dx + P.dxx * z.1 + P.dxy * z.2

def second (z : ℝ × ℝ) : ℝ := P.dy + P.dxy * z.1 + P.dyy * z.2

def shift (z : ℝ × ℝ) : PlanarQuadratic := ⟨P.eval z, P.first z, P.second z, P.dxx, P.dxy, P.dyy⟩

@[simp] theorem eval_zero : P.eval 0 = P.value := by simp [eval]

@[simp] theorem first_zero : P.first 0 = P.dx := by simp [first]

@[simp] theorem second_zero : P.second 0 = P.dy := by simp [second]

theorem shift_eval (z y : ℝ × ℝ) : (P.shift z).eval y = P.eval (z + y) := by
  simp only [shift, eval, first, second, Prod.fst_add, Prod.snd_add]
  ring

theorem shift_add (z y : ℝ × ℝ) : (P.shift z).shift y = P.shift (z + y) := by
  ext
  · exact P.shift_eval _ _
  all_goals simp [shift, first, second]
  all_goals ring

theorem hasFDerivAt_first (z : ℝ × ℝ) : HasFDerivAt P.first (planarDifferential P.dxx P.dxy) z := by
  exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul P.dxx).const_add P.dx).add
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul P.dxy)

theorem hasFDerivAt_second (z : ℝ × ℝ) :
    HasFDerivAt P.second (planarDifferential P.dxy P.dyy) z := by
  exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul P.dxy).const_add P.dy).add
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul P.dyy)

theorem hasFDerivAt_eval (z : ℝ × ℝ) :
    HasFDerivAt P.eval (planarDifferential (P.first z) (P.second z)) z := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)
  have hl := ((hx.const_mul P.dx).const_add P.value).add (hy.const_mul P.dy)
  have hxx := ((hx.pow 2).const_mul P.dxx).mul_const (2⁻¹ : ℝ)
  have hyy := ((hy.pow 2).const_mul P.dyy).mul_const (2⁻¹ : ℝ)
  unfold eval
  simp only [div_eq_mul_inv]
  convert! (((hl.add hxx).add ((hx.const_mul P.dxy).mul hy)).add hyy) using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [first, second]
  ring
end PlanarQuadratic
end

namespace PlanarQuadratic
/-! The coefficient norm and translation action on planar quadratic polynomials. -/

def coefficients : PlanarQuadratic ≃ ℝ × ℝ × ℝ × ℝ × ℝ × ℝ where
  toFun P := (P.value, P.dx, P.dy, P.dxx, P.dxy, P.dyy)
  invFun v := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : NormedAddCommGroup PlanarQuadratic := coefficients.normedAddCommGroup

instance : NormedSpace ℝ PlanarQuadratic := coefficients.addEquiv.normedSpace ℝ

instance : FiniteDimensional ℝ PlanarQuadratic := (coefficients.addEquiv.linearEquiv ℝ).symm.finiteDimensional

instance : ProperSpace PlanarQuadratic := FiniteDimensional.proper ℝ _

variable (P Q : PlanarQuadratic)

theorem norm_le_iff {M : ℝ} : ‖P‖ ≤ M ↔
    ‖P.value‖ ≤ M ∧ ‖P.dx‖ ≤ M ∧ ‖P.dy‖ ≤ M ∧ ‖P.dxx‖ ≤ M ∧ ‖P.dxy‖ ≤ M ∧ ‖P.dyy‖ ≤ M := by
  change ‖coefficients P‖ ≤ M ↔ _
  simp only [coefficients, Equiv.coe_fn_mk, Prod.norm_def, max_le_iff]

@[local simp] theorem zero_def : (0 : PlanarQuadratic) = ⟨0, 0, 0, 0, 0, 0⟩ := rfl

@[local simp] theorem add_def : P + Q =
    ⟨P.value + Q.value, P.dx + Q.dx, P.dy + Q.dy, P.dxx + Q.dxx, P.dxy + Q.dxy, P.dyy + Q.dyy⟩ :=
  rfl

@[local simp] theorem sub_def : P - Q =
    ⟨P.value - Q.value, P.dx - Q.dx, P.dy - Q.dy, P.dxx - Q.dxx, P.dxy - Q.dxy, P.dyy - Q.dyy⟩ :=
  rfl

@[local simp] theorem smul_def (b : ℝ) : b • P =
    ⟨b * P.value, b * P.dx, b * P.dy, b * P.dxx, b * P.dxy, b * P.dyy⟩ := rfl

@[simp] theorem value_smul (b : ℝ) : (b • P).value = b * P.value := rfl

@[simp] theorem value_sub : (P - Q).value = P.value - Q.value := rfl

@[simp] theorem value_zero : (0 : PlanarQuadratic).value = 0 := rfl

theorem norm_value_le : ‖P.value‖ ≤ ‖P‖ := ((P.norm_le_iff).mp le_rfl).1

theorem norm_dx_le : ‖P.dx‖ ≤ ‖P‖ := ((P.norm_le_iff).mp le_rfl).2.1

theorem norm_dy_le : ‖P.dy‖ ≤ ‖P‖ := ((P.norm_le_iff).mp le_rfl).2.2.1

theorem norm_dxx_le : ‖P.dxx‖ ≤ ‖P‖ := ((P.norm_le_iff).mp le_rfl).2.2.2.1

theorem norm_dxy_le : ‖P.dxy‖ ≤ ‖P‖ := ((P.norm_le_iff).mp le_rfl).2.2.2.2.1

theorem norm_dyy_le : ‖P.dyy‖ ≤ ‖P‖ := ((P.norm_le_iff).mp le_rfl).2.2.2.2.2

@[simp] theorem shift_zero : P.shift 0 = P := by ext <;> simp [shift]

theorem add_shift (z : ℝ × ℝ) : (P + Q).shift z = P.shift z + Q.shift z := by
  ext <;> simp [shift, eval, first, second] <;> ring

theorem smul_shift (b : ℝ) (z : ℝ × ℝ) : (b • P).shift z = b • P.shift z := by
  ext <;> simp [shift, eval, first, second] <;> ring

def shiftL (z : ℝ × ℝ) : PlanarQuadratic →L[ℝ] PlanarQuadratic :=
  LinearMap.toContinuousLinearMap {
    toFun := fun P ↦ P.shift z
    map_add' := fun P Q ↦ P.add_shift Q z
    map_smul' := fun b P ↦ P.smul_shift b z }

@[simp] theorem shiftL_apply (z : ℝ × ℝ) : shiftL z P = P.shift z := rfl

theorem norm_shift_le (z : ℝ × ℝ) {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖P.shift z‖ ≤ (1 + 2 * R + 2 * R ^ 2) * ‖P‖ := by
  have hr := (norm_nonneg z).trans hz
  have h₁ := (norm_fst_le z).trans hz
  have h₂ := (norm_snd_le z).trans hz
  obtain ⟨h0, hx, hy, hxx, hxy, hyy⟩ := P.norm_le_iff.mp le_rfl
  rw [norm_le_iff]
  simp only [shift, eval, first, second]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat grw [norm_add_le]
    simp only [norm_div, norm_mul, norm_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    grw [h0, hx, hy, hxx, hxy, hyy, h₁, h₂]
    ring_nf
    exact le_rfl
  · grw [norm_add_le, norm_add_le, norm_mul, norm_mul, hx, hxx, hxy, h₁, h₂]
    nlinarith [show 0 ≤ R ^ 2 * ‖P‖ by positivity]
  · grw [norm_add_le, norm_add_le, norm_mul, norm_mul, hy, hxy, hyy, h₁, h₂]
    nlinarith [show 0 ≤ R ^ 2 * ‖P‖ by positivity]
  all_goals
    apply le_trans (b := ‖P‖) (by assumption)
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [sq_nonneg R])

/-! Reconstruction of a quadratic polynomial from scalar observations on a grid.
The observations may include fixed first and second derivative terms. -/
def grid (L : ℝ) (i : Fin 3 × Fin 3) : ℝ × ℝ := (i.1.val * L, i.2.val * L)

def corrected (a b c : ℝ) (P : PlanarQuadratic) (z : ℝ × ℝ) : ℝ :=
  P.eval z + a * P.first z + b * P.dxx + c * P.dyy

theorem corrected_shift (a b c : ℝ) (P : PlanarQuadratic) (z y : ℝ × ℝ) :
    corrected a b c (P.shift z) y = corrected a b c P (z + y) := by
  simp only [corrected, shift_eval]
  simp only [shift, first, Prod.fst_add, Prod.snd_add]
  ring

def samples (L a b c : ℝ) : PlanarQuadratic →ₗ[ℝ] (Fin 3 × Fin 3 → ℝ) where
  toFun P i := corrected a b c P (grid L i)
  map_add' P Q := by
    funext i
    simp [corrected, eval, first]
    ring
  map_smul' t P := by
    funext i
    simp [corrected, eval, first]
    ring

theorem samples_ker {L : ℝ} (hL : L ≠ 0) (a b c : ℝ) : (samples L a b c).ker = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro P hP
  have he (i j : Fin 3) : corrected a b c P (grid L (i, j)) = 0 := congrFun hP (i, j)
  have h₀ := he 0 0
  have h₁ := he 1 0
  have h₂ := he 2 0
  have h₃ := he 0 1
  have h₄ := he 0 2
  have h₅ := he 1 1
  norm_num [corrected, eval, first, grid] at h₀ h₁ h₂ h₃ h₄ h₅
  have hxx : P.dxx = 0 := by
    apply (mul_eq_zero.mp (show P.dxx * L ^ 2 = 0 by
      linear_combination h₂ - 2 * h₁ + h₀)).resolve_right (pow_ne_zero _ hL)
  have hyy : P.dyy = 0 := by
    apply (mul_eq_zero.mp (show P.dyy * L ^ 2 = 0 by
      linear_combination h₄ - 2 * h₃ + h₀)).resolve_right (pow_ne_zero _ hL)
  have hxy : P.dxy = 0 := by
    apply (mul_eq_zero.mp (show P.dxy * L ^ 2 = 0 by
      linear_combination h₅ - h₁ - h₃ + h₀)).resolve_right (pow_ne_zero _ hL)
  simp only [hxx, hyy, hxy, zero_mul, mul_zero, zero_div, add_zero] at h₀ h₁ h₃
  have hx : P.dx = 0 :=
    (mul_eq_zero.mp (show P.dx * L = 0 by linear_combination h₁ - h₀)).resolve_right hL
  have hy : P.dy = 0 :=
    (mul_eq_zero.mp (show P.dy * L = 0 by linear_combination h₃ - h₀)).resolve_right hL
  have hv : P.value = 0 := by simpa [hx] using h₀
  ext <;> simp [hv, hx, hy, hxx, hxy, hyy]

theorem exists_reconstruction {L : ℝ} (hL : L ≠ 0) (a b c : ℝ) :
    ∃ T : (Fin 3 × Fin 3 → ℝ) →L[ℝ] PlanarQuadratic, ∀ P : PlanarQuadratic,
      T (fun i ↦ corrected a b c P (grid L i)) = P := by
  obtain ⟨S, hS⟩ := LinearMap.exists_leftInverse_of_injective _ (samples_ker hL a b c)
  exact ⟨LinearMap.toContinuousLinearMap S, fun P ↦ DFunLike.congr_fun hS P⟩
end PlanarQuadratic

/-! A function with a uniform power bound and an asymptotically exact
scaling law of strictly different order must vanish. -/

section
open Topology

variable {ι : Type*} {l : Filter ι} {F : ℝ → ι → ℝ} {a b : ℝ}

/-- At each fixed depth the accumulated scaling error tends to zero.
The rescaled remainder decays geometrically in the depth. -/
theorem tendsto_zero_of_scaling {p C : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : b * a ^ p < 1)
    (hbound : ∀ t > 0, ∀ᶠ i in l, |F t i| ≤ C * t ^ p)
    (h : ∀ t > 0, Tendsto (fun i ↦ F t i - b * F (a * t) i) l (𝓝 0))
    (t : ℝ) (ht : 0 < t) : Tendsto (F t) l (𝓝 0) := by
  have iterate (n : ℕ) :
      Tendsto (fun i ↦ F t i - b ^ n * F (a ^ n * t) i) l (𝓝 0) := by
    induction n with
    | zero => simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := l))
    | succ n ih =>
      have hh := ih.add ((h (a ^ n * t) (by positivity)).const_mul (b ^ n))
      simpa only [mul_zero, add_zero, mul_sub, sub_add_sub_cancel, pow_succ' a,
        pow_succ b, mul_assoc] using hh
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hab).mul_const (C * t ^ p)
  rw [zero_mul] at he
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := (he.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [hbound (a ^ n * t) (by positivity),
    Metric.tendsto_nhds.mp (iterate n) _ (half_pos hε)] with i hi hd
  rw [Real.dist_eq, sub_zero] at hd ⊢
  apply (norm_le_norm_sub_add (F t i) (b ^ n * F (a ^ n * t) i)).trans_lt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hb n)]
  refine (add_lt_add hd ((mul_le_mul_of_nonneg_left hi (pow_nonneg hb n)).trans_lt ?_)).trans_eq
    (add_halves ε)
  rw [Real.mul_rpow (by positivity) ht.le, ← Real.rpow_natCast_mul ha.le, mul_comm (n : ℝ),
    Real.rpow_mul_natCast ha.le]
  rw [mul_pow] at hn
  exact lt_of_eq_of_lt (by ring) hn
end

/-! Dyadic differences adapted to a power strictly between two and
three. The two operators respectively kill linear and quadratic terms. -/

namespace DyadicDifferences
open Topology

variable {ι : Type*} {l : Filter ι} {F : ℝ → ι → ℝ} {p b : ℝ}

def diff (b : ℝ) (F : ℝ → ι → ℝ) (t : ℝ) (i : ι) := F (2 * t) i - b * F t i

def PowerBound (l : Filter ι) (p : ℝ) (F : ℝ → ι → ℝ) :=
  ∃ C ≥ 0, ∀ t > 0, ∀ᶠ i in l, |F t i| ≤ C * t ^ p

theorem PowerBound.diff_bound (h : PowerBound l p F) (b : ℝ) : PowerBound l p (diff b F) := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C * (2 : ℝ) ^ p + |b| * C, by positivity, fun t ht ↦ ?_⟩
  filter_upwards [hc (2 * t) (by positivity), hc t ht] with i h₂ h₁
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact (add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ (abs_nonneg b))).trans_eq
    (by rw [Real.mul_rpow (by norm_num) ht.le]; ring)

theorem PowerBound.vanishes_of_double (h : PowerBound l p F) (hp : 2 < p)
    (hb : b ∈ Icc (0 : ℝ) 4) (hd : ∀ t > 0, Tendsto (diff b F t) l (𝓝 0)) :
    ∀ t > 0, Tendsto (F t) l (𝓝 0) := by
  obtain ⟨C, _, hc⟩ := h
  have he : b * (1 / 2 : ℝ) ^ p < 1 := by
    have hh := Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) hp
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb.2 (by positivity))
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left hh (by norm_num : (0 : ℝ) < 4))
    norm_num
  apply tendsto_zero_of_scaling (by norm_num) hb.1 he hc
  intro t ht
  have hh := hd (1 / 2 * t) (by positivity)
  unfold diff at hh
  rwa [show 2 * (1 / 2 * t) = t by ring] at hh

theorem PowerBound.vanishes_of_eight (h : PowerBound l p F) (hp : p < 3)
    (hd : ∀ t > 0, Tendsto (diff 8 F t) l (𝓝 0)) : ∀ t > 0, Tendsto (F t) l (𝓝 0) := by
  obtain ⟨C, _, hc⟩ := h
  have he : 1 / 8 * (2 : ℝ) ^ p < 1 := by
    have hh := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left hh (by norm_num : (0 : ℝ) < 1 / 8))
    norm_num
  apply tendsto_zero_of_scaling (by norm_num) (by norm_num) he hc
  intro t ht
  have hh := (hd t ht).const_mul (-(1 / 8) : ℝ)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards with i
  unfold diff
  ring

theorem PowerBound.vanishes (h : PowerBound l p F) (hp : p ∈ Ioo (2 : ℝ) 3)
    (hd : ∀ t > 0, Tendsto (diff 8 (diff 4 (diff 2 F)) t) l (𝓝 0)) :
    ∀ t > 0, Tendsto (F t) l (𝓝 0) := by
  apply h.vanishes_of_double hp.1 (show (2 : ℝ) ∈ Icc 0 4 by norm_num)
  apply (h.diff_bound 2).vanishes_of_double hp.1 (show (4 : ℝ) ∈ Icc 0 4 by norm_num)
  exact ((h.diff_bound 2).diff_bound 4).vanishes_of_eight hp.2 hd
end DyadicDifferences
open Topology

/-! Recovering a function with subcubic growth along a ray from
oscillation of third differences. -/

variable {ι : Type*} {l : Filter ι} {F : ℝ → ι → ℝ} {p : ℝ}

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def thirdDifference (u : V → ℝ) (z y : V) :=
  u (y + (3 : ℝ) • z) - 3 * u (y + (2 : ℝ) • z) + 3 * u (y + z) - u y

open DyadicDifferences in
private theorem difference_identity (u : ι → V → ℝ) (z : ι → V) (t : ℝ) (i : ι)
    (h : u i 0 = 0) :
    let d := fun s : ℝ ↦ thirdDifference (u i) (t • z i) (s • t • z i) -
      thirdDifference (u i) (t • z i) 0
    diff 8 (diff 4 (diff 2 (fun a j ↦ u j (a • z j)))) t i =
      d 5 + 3 * d 4 + 6 * d 3 + 10 * d 2 + d 1 := by
  simp only [diff, thirdDifference, zero_add, h, ← add_smul, smul_smul]
  ring_nf

theorem tendsto_zero_of_third_difference {u : ι → V → ℝ} {z : ι → V}
    (hb : DyadicDifferences.PowerBound l p (fun t i ↦ u i (t • z i)))
    (hp : p ∈ Ioo (2 : ℝ) 3) (h₀ : ∀ᶠ i in l, u i 0 = 0)
    (h : ∀ t : ℝ, 0 < t → ∀ s : ℝ, Tendsto (fun i ↦
      thirdDifference (u i) (t • z i) (s • t • z i) - thirdDifference (u i) (t • z i) 0)
        l (𝓝 0)) : Tendsto (fun i ↦ u i (z i)) l (𝓝 0) := by
  suffices hh : ∀ t : ℝ, 0 < t → Tendsto (fun i ↦ u i (t • z i)) l (𝓝 0) by
    simpa only [one_smul] using hh 1 zero_lt_one
  refine hb.vanishes hp ?_
  intro t ht
  have hh := ((((h t ht 5).add ((h t ht 4).const_mul 3)).add
    ((h t ht 3).const_mul 6)).add ((h t ht 2).const_mul 10)).add (h t ht 1)
  simp only [mul_zero, add_zero] at hh
  exact hh.congr' (h₀.mono fun i hi ↦ (difference_identity u z t i hi).symm)

/-! Third differences annihilate quadratics. Uniform local quadratic
approximation controls the size of these differences. -/
theorem thirdDifference_sub {V : Type*} [AddCommGroup V] [Module ℝ V] (u v : V → ℝ) (z y : V) :
    thirdDifference (u - v) z y = thirdDifference u z y - thirdDifference v z y := by
  simp only [thirdDifference, Pi.sub_apply]
  ring

theorem PlanarQuadratic.thirdDifference_eval (P : PlanarQuadratic) (z y : ℝ × ℝ) :
    thirdDifference P.eval z y = 0 := by
  simp only [thirdDifference, eval, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

theorem abs_thirdDifference_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : V → ℝ} (z y : V) {B : ℝ}
    (hu : ∀ w, ‖w‖ ≤ 3 * ‖z‖ → |u (y + w)| ≤ B) : |thirdDifference u z y| ≤ 8 * B := by
  have h₀ : |u y| ≤ B := by simpa using hu 0 (by rw [norm_zero]; positivity)
  have h₁ := hu z (by linarith [norm_nonneg z])
  have h₂ := hu ((2 : ℝ) • z) (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [norm_nonneg z])
  have h₃ := hu ((3 : ℝ) • z) (by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)])
  rw [thirdDifference, abs_le]
  constructor <;> linarith [(abs_le.mp h₀).1, (abs_le.mp h₀).2, (abs_le.mp h₁).1,
    (abs_le.mp h₁).2, (abs_le.mp h₂).1, (abs_le.mp h₂).2, (abs_le.mp h₃).1, (abs_le.mp h₃).2]

theorem abs_thirdDifference_le_of_quadratic {u : ℝ × ℝ → ℝ} (z y : ℝ × ℝ)
    (P : PlanarQuadratic) {B : ℝ}
    (hu : ∀ w, ‖w‖ ≤ 3 * ‖z‖ → |u (y + w) - P.eval w| ≤ B) : |thirdDifference u z y| ≤ 8 * B := by
  let v := fun w ↦ u (y + w)
  have hh := abs_thirdDifference_le (u := v - P.eval) z 0 (B := B) (fun w hw ↦ by
    rw [zero_add]; exact hu w hw)
  rw [thirdDifference_sub, P.thirdDifference_eval, sub_zero] at hh
  simpa only [thirdDifference, v, zero_add, add_zero] using hh

theorem abs_thirdDifference_le_of_power {u : ℝ × ℝ → ℝ} (z y : ℝ × ℝ)
    (P : PlanarQuadratic) {C D A : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D)
    (hu : ∀ w, |u (y + w) - P.eval w| ≤ C * ((1 + ‖w‖) / D) ^ (7 / 3 : ℝ))
    (hz : ‖z‖ ≤ A * D) : |thirdDifference u z y| ≤ 8 * (C * (1 + 3 * A) ^ (7 / 3 : ℝ)) := by
  apply abs_thirdDifference_le_of_quadratic _ _ P
  intro w hw
  apply (hu w).trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact Real.rpow_le_rpow (by positivity)
    ((div_le_iff₀ (zero_lt_one.trans_le hD)).mpr (by linarith)) (by norm_num)
end

/-! Convected quadratic polynomials with a constant rate of change. -/
def movingCoordinates (c t : ℝ) (x : ℝ^2) : ℝ × ℝ := (x 0 - c * t, x 1)

namespace PlanarQuadratic
variable (P : PlanarQuadratic) (c a t : ℝ) (x : ℝ^2)

def convected (t : ℝ) (x : ℝ^2) : ℝ := P.eval (movingCoordinates c t x) + a * t

theorem convected_contDiff : ContDiff ℝ ∞ (fun z : ℝ × ℝ^2 ↦ P.convected c a z.1 z.2) := by
  unfold convected eval movingCoordinates
  fun_prop

theorem convected_smooth : ContDiff ℝ 2 (P.convected c a t) :=
  ((P.convected_contDiff c a).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)

theorem convected_time :
    HasDerivAt (fun s ↦ P.convected c a s x)
      (a - c * P.first (movingCoordinates c t x)) t := by
  have hz : HasDerivAt (fun s ↦ movingCoordinates c s x) (-c, 0) t := by
    simpa only [mul_one] using!
      ((((hasDerivAt_id' t).const_mul c).const_sub (x 0)).prodMk (hasDerivAt_const t (x 1)))
  have he := ((P.hasFDerivAt_eval _).comp_hasDerivAt t hz).add ((hasDerivAt_id' t).const_mul a)
  convert! he using 1
  simp only [planarDifferential_apply, smul_eq_mul]
  ring

theorem movingCoordinates_space : HasFDerivAt (movingCoordinates c t) euclideanPlaneCoordinates x :=
  (euclideanPlaneCoordinates.hasFDerivAt.sub_const (c * t, 0) (x := x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by
      simp only [movingCoordinates, euclideanPlaneCoordinates_apply, Prod.mk_sub_mk, sub_zero])

theorem convected_space :
    HasFDerivAt (P.convected c a t)
      ((planarDifferential (P.first (movingCoordinates c t x))
        (P.second (movingCoordinates c t x))).comp euclideanPlaneCoordinates) x :=
  ((P.hasFDerivAt_eval _).comp x (movingCoordinates_space c t x)).add_const _

theorem convected_dx :
    fderiv ℝ (P.convected c a t) x (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      P.first (movingCoordinates c t x) := by
  rw [(P.convected_space c a t x).fderiv, ContinuousLinearMap.comp_apply,
    euclideanPlaneCoordinates_basis_zero, planarDifferential_apply, one_smul, zero_smul, add_zero]

theorem convected_dy :
    fderiv ℝ (P.convected c a t) x (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      P.second (movingCoordinates c t x) := by
  rw [(P.convected_space c a t x).fderiv, ContinuousLinearMap.comp_apply,
    euclideanPlaneCoordinates_basis_one, planarDifferential_apply, one_smul, zero_smul, zero_add]

theorem convected_laplacian : Δ (P.convected c a t) x = P.dxx + P.dyy := by
  have hx := (P.hasFDerivAt_first _).comp x (movingCoordinates_space c t x)
  have hy := (P.hasFDerivAt_second _).comp x (movingCoordinates_space c t x)
  rw [← BUC.hessianTrace_fderiv, BUC.hessianTrace_apply, Fin.sum_univ_two,
    ← fderiv_direction_apply (P.convected_smooth c a t),
    ← fderiv_direction_apply (P.convected_smooth c a t)]
  simp only [convected_dx, convected_dy]
  change fderiv ℝ (P.first ∘ movingCoordinates c t) x _ +
      fderiv ℝ (P.second ∘ movingCoordinates c t) x _ = _
  rw [hx.fderiv, hy.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    euclideanPlaneCoordinates_basis_zero, euclideanPlaneCoordinates_basis_one,
    planarDifferential_apply, planarDifferential_apply, one_smul, zero_smul, one_smul,
    add_zero, zero_add]
end PlanarQuadratic

/-! Linear and homogeneous quadratic parts of a planar polynomial. -/

namespace PlanarQuadratic
variable (P : PlanarQuadratic)

def xDerivative : PlanarQuadratic := ⟨P.dx, P.dxx, P.dxy, 0, 0, 0⟩

def linearPart : PlanarQuadratic := ⟨0, P.dx, P.dy, 0, 0, 0⟩

def quadraticPart : PlanarQuadratic := ⟨0, 0, 0, P.dxx, P.dxy, P.dyy⟩

def withoutValue : PlanarQuadratic := ⟨0, P.dx, P.dy, P.dxx, P.dxy, P.dyy⟩

def halfSquare : PlanarQuadratic := ⟨0, 0, 0, P.dx ^ 2, P.dx * P.dy, P.dy ^ 2⟩

@[simp] theorem eval_xDerivative (z : ℝ × ℝ) : P.xDerivative.eval z = P.first z := by
  simp [xDerivative, eval, first]

@[simp] theorem first_xDerivative (z : ℝ × ℝ) : P.xDerivative.first z = P.dxx := by
  simp [xDerivative, first]

@[simp] theorem eval_linearPart (z : ℝ × ℝ) :
    P.linearPart.eval z = P.dx * z.1 + P.dy * z.2 := by simp [linearPart, eval]

@[simp] theorem first_linearPart (z : ℝ × ℝ) :
    P.linearPart.first z = P.dx := by simp [linearPart, first]

theorem eval_halfSquare (z : ℝ × ℝ) : P.halfSquare.eval z = P.linearPart.eval z ^ 2 / 2 := by
  rw [eval_linearPart]
  simp only [halfSquare, eval]
  ring

theorem first_halfSquare (z : ℝ × ℝ) : P.halfSquare.first z = P.dx * P.linearPart.eval z := by
  rw [eval_linearPart]
  simp only [halfSquare, first]
  ring

theorem eval_withoutValue (z : ℝ × ℝ) : P.withoutValue.eval z = P.eval z - P.value := by
  simp only [withoutValue, eval]
  ring

theorem eval_split (z : ℝ × ℝ) :
    P.eval z = P.value + P.linearPart.eval z + P.quadraticPart.eval z := by
  simp only [linearPart, quadraticPart, eval]
  ring

theorem eval_add (Q : PlanarQuadratic) (z : ℝ × ℝ) : (P + Q).eval z = P.eval z + Q.eval z :=
  congrArg value (P.add_shift Q z)

theorem eval_sub (Q : PlanarQuadratic) (z : ℝ × ℝ) : (P - Q).eval z = P.eval z - Q.eval z :=
  congrArg value ((shiftL z).map_sub P Q)

@[simp] theorem xDerivative_convected (c t : ℝ) (x : ℝ^2) :
    P.xDerivative.convected c 0 t x = P.first (movingCoordinates c t x) := by simp [convected]

/-! Separate bounds for homogeneous linear and quadratic terms. -/
theorem norm_linearPart_le : ‖P.linearPart‖ ≤ ‖P‖ := by
  rw [norm_le_iff]
  exact ⟨by simp [linearPart], P.norm_dx_le, P.norm_dy_le, by simp [linearPart],
    by simp [linearPart], by simp [linearPart]⟩

theorem norm_quadraticPart_le : ‖P.quadraticPart‖ ≤ ‖P‖ := by
  rw [norm_le_iff]
  exact ⟨by simp [quadraticPart], by simp [quadraticPart], by simp [quadraticPart],
    P.norm_dxx_le, P.norm_dxy_le, P.norm_dyy_le⟩

private theorem norm_pairing_le {x y M : ℝ} (z : ℝ × ℝ) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖x * z.1 + y * z.2‖ ≤ 2 * M * ‖z‖ := by
  have hm := (norm_nonneg _).trans hx
  grw [norm_add_le, norm_mul, norm_mul, hx, hy, norm_fst_le, norm_snd_le]
  exact le_of_eq (by ring)

theorem norm_linearPart_eval_le (z : ℝ × ℝ) : ‖P.linearPart.eval z‖ ≤ 2 * ‖z‖ * ‖P.linearPart‖ := by
  rw [eval_linearPart, mul_right_comm]
  exact norm_pairing_le z P.linearPart.norm_dx_le P.linearPart.norm_dy_le

theorem first_quadraticPart (z : ℝ × ℝ) : P.quadraticPart.first z = P.first z - P.dx := by
  simp only [first, quadraticPart]
  ring

theorem norm_shift_le_of_one_le {R : ℝ} (hR : 1 ≤ R) {z : ℝ × ℝ} (hz : ‖z‖ ≤ R) :
    ‖P.shift z‖ ≤ 5 * R ^ 2 * ‖P‖ := by
  apply (P.norm_shift_le _ hz).trans
  exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg P)
end PlanarQuadratic

theorem movingCoordinates_norm_le {T t c : ℝ} (hc : 0 ≤ c) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (x : ℝ^2) : ‖movingCoordinates c t x‖ ≤ (1 + c * T) * Real.exp ‖x‖ := by
  have he := Real.add_one_le_exp ‖x‖
  have h₀ := mul_nonneg hc (ht.1.trans ht.2)
  have he' : ‖x‖ + c * T ≤ (1 + c * T) * Real.exp ‖x‖ := by
    nlinarith [mul_nonneg h₀ (norm_nonneg x)]
  rw [Prod.norm_def]
  apply le_trans _ he'
  refine max_le ?_ ((PiLp.norm_apply_le x 1).trans (le_add_of_nonneg_right h₀))
  apply (norm_sub_le _ _).trans
  rw [Real.norm_of_nonneg (mul_nonneg hc ht.1)]
  exact add_le_add (PiLp.norm_apply_le x 0) (mul_le_mul_of_nonneg_left ht.2 hc)

/-! Scale dependent derivative bounds for quadratic polynomials. -/

/-- Bounds for the nonconstant terms of the quadratic at spatial scale
`a⁻¹` and amplitude `M`. -/
structure PlanarQuadratic.Scaled (P : PlanarQuadratic) (M a : ℝ) : Prop where
  amplitude : M ∈ Icc (0 : ℝ) 1
  scale : a ∈ Icc (0 : ℝ) 1
  linear : ‖P.linearPart‖ ≤ M * a
  quadratic : ‖P.quadraticPart‖ ≤ M * a ^ 2

namespace PlanarQuadratic.Scaled
variable {P : PlanarQuadratic} {M a : ℝ} (h : P.Scaled M a)
include h

theorem remainder : ‖P.quadraticPart‖ + ‖P.linearPart‖ ^ 2 ≤ 2 * M * a ^ 2 := by
  apply (add_le_add h.quadratic (pow_le_pow_left₀ (norm_nonneg _) h.linear 2)).trans
  rw [mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_right
    (show M ^ 2 ≤ M by nlinarith [h.amplitude.1, h.amplitude.2]) (sq_nonneg a)]

theorem total : ‖P.linearPart‖ + (‖P.quadraticPart‖ + ‖P.linearPart‖ ^ 2) ≤ 3 * M * a := by
  apply (add_le_add h.linear h.remainder).trans
  nlinarith only [mul_le_mul_of_nonneg_left (show a ^ 2 ≤ a by nlinarith [h.scale.1, h.scale.2]) h.amplitude.1]
end PlanarQuadratic.Scaled

namespace PlanarQuadratic
/-! Changing the value at the base point of a quadratic. -/

section
def addValue (P : PlanarQuadratic) (u : ℝ) : PlanarQuadratic := { P with value := P.value + u }

variable (P : PlanarQuadratic) (u : ℝ)

@[simp] theorem value_addValue : (P.addValue u).value = P.value + u := rfl

@[simp] theorem withoutValue_addValue : (P.addValue u).withoutValue = P.withoutValue := rfl

theorem norm_addValue_sub_le : ‖P.addValue u - P‖ ≤ ‖u‖ := by
  rw [norm_le_iff]
  simp [addValue, sub_def]

theorem norm_addValue_le : ‖P.addValue u‖ ≤ ‖P‖ + ‖u‖ := by
  apply (norm_le_norm_sub_add _ P).trans
  rw [add_comm ‖P‖]
  exact add_le_add (P.norm_addValue_sub_le u) le_rfl

theorem norm_le_of_value {a b : ℝ} (ha : ‖P.value‖ ≤ a) (hb : ‖P.withoutValue‖ ≤ b) :
    ‖P‖ ≤ max a b := by
  obtain ⟨_, hx, hy, hxx, hxy, hyy⟩ := P.withoutValue.norm_le_iff.mp hb
  rw [norm_le_iff]
  exact ⟨le_max_of_le_left ha, le_max_of_le_right hx, le_max_of_le_right hy,
    le_max_of_le_right hxx, le_max_of_le_right hxy, le_max_of_le_right hyy⟩

theorem Scaled.norm_withoutValue {P : PlanarQuadratic} {M a : ℝ} (h : P.Scaled M a) :
    ‖P.withoutValue‖ ≤ M * a := by
  have hh : ‖P.quadraticPart‖ ≤ M * a := h.quadratic.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [h.scale.1, h.scale.2]) h.amplitude.1)
  rw [norm_le_iff]
  exact ⟨by simpa only [withoutValue, norm_zero] using mul_nonneg h.amplitude.1 h.scale.1,
    P.linearPart.norm_dx_le.trans h.linear, P.linearPart.norm_dy_le.trans h.linear,
    P.quadraticPart.norm_dxx_le.trans hh, P.quadraticPart.norm_dxy_le.trans hh,
    P.quadraticPart.norm_dyy_le.trans hh⟩

theorem Scaled.linear_le_one {P : PlanarQuadratic} {M a : ℝ} (h : P.Scaled M a) : M * a ≤ 1 :=
  (mul_le_of_le_one_left h.scale.1 h.amplitude.2).trans h.scale.2
end

/-! Smooth dependence on all polynomial coefficients and on the evaluation point. -/
private theorem contDiff_coefficients {m : WithTop ℕ∞} : ContDiff ℝ m coefficients :=
  (coefficients.addEquiv.linearEquiv ℝ).toContinuousLinearEquiv.contDiff

@[fun_prop] theorem contDiff_value {m : WithTop ℕ∞} : ContDiff ℝ m value :=
  contDiff_coefficients.fst

@[fun_prop] theorem contDiff_dx {m : WithTop ℕ∞} : ContDiff ℝ m dx :=
  contDiff_coefficients.snd.fst

@[fun_prop] theorem contDiff_dy {m : WithTop ℕ∞} : ContDiff ℝ m dy :=
  contDiff_coefficients.snd.snd.fst

@[fun_prop] theorem contDiff_dxx {m : WithTop ℕ∞} : ContDiff ℝ m dxx :=
  contDiff_coefficients.snd.snd.snd.fst

@[fun_prop] theorem contDiff_dxy {m : WithTop ℕ∞} : ContDiff ℝ m dxy :=
  contDiff_coefficients.snd.snd.snd.snd.fst

@[fun_prop] theorem contDiff_dyy {m : WithTop ℕ∞} : ContDiff ℝ m dyy :=
  contDiff_coefficients.snd.snd.snd.snd.snd

@[fun_prop] theorem contDiff_linearPart {m : WithTop ℕ∞} : ContDiff ℝ m linearPart := by
  let L : PlanarQuadratic →ₗ[ℝ] PlanarQuadratic := {
    toFun := linearPart
    map_add' := fun P Q ↦ by ext <;> simp [linearPart, add_def]
    map_smul' := fun a P ↦ by ext <;> simp [linearPart, smul_def] }
  exact (LinearMap.toContinuousLinearMap L).contDiff

@[fun_prop] theorem contDiff_eval {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : WithTop ℕ∞} {P : V → PlanarQuadratic} {z : V → ℝ × ℝ}
    (hP : ContDiff ℝ m P) (hz : ContDiff ℝ m z) : ContDiff ℝ m (fun x ↦ (P x).eval (z x)) := by
  unfold eval
  fun_prop

@[fun_prop] theorem contDiff_first {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : WithTop ℕ∞} {P : V → PlanarQuadratic} {z : V → ℝ × ℝ}
    (hP : ContDiff ℝ m P) (hz : ContDiff ℝ m z) : ContDiff ℝ m (fun x ↦ (P x).first (z x)) := by
  unfold first
  fun_prop

theorem eval_smul (P : PlanarQuadratic) (z : ℝ × ℝ) (b : ℝ) : (b • P).eval z = b * P.eval z :=
  congrArg value (P.smul_shift b z)

theorem first_smul (P : PlanarQuadratic) (z : ℝ × ℝ) (b : ℝ) : (b • P).first z = b * P.first z :=
  congrArg dx (P.smul_shift b z)

theorem linearPart_smul (P : PlanarQuadratic) (b : ℝ) :
    (b • P).linearPart = b • P.linearPart := by ext <;> simp [linearPart, smul_def]

/-! Estimates for a planar polynomial from its values on a square,
and change of coordinates by a linear map. -/

variable (P : PlanarQuadratic)

theorem parts_le_of_eval {R B : ℝ} (hR : 0 < R) (h : ∀ z, ‖z‖ ≤ R → |P.eval z| ≤ B) :
    ‖P.linearPart‖ * R ≤ B ∧ ‖P.quadraticPart‖ * R ^ 2 ≤ 4 * B := by
  have h₀ := h 0 (by simpa using hR.le)
  have hB := (abs_nonneg _).trans h₀
  rw [eval_zero] at h₀
  have hx := h (R, 0) (by simp [Prod.norm_def, abs_of_pos hR, hR.le])
  have hx' := h (-R, 0) (by simp [Prod.norm_def, abs_of_pos hR, hR.le])
  have hy := h (0, R) (by simp [Prod.norm_def, abs_of_pos hR, hR.le])
  have hy' := h (0, -R) (by simp [Prod.norm_def, abs_of_pos hR, hR.le])
  have hxy := h (R, R) (by simp [Prod.norm_def, abs_of_pos hR])
  simp only [abs_le, eval] at h₀ hx hx' hy hy' hxy
  rw [← le_div_iff₀ hR, ← le_div_iff₀ (sq_pos_of_pos hR), norm_le_iff, norm_le_iff]
  have hb₁ : 0 ≤ B / R := by positivity
  have hb₂ : 0 ≤ 4 * B / R ^ 2 := by positivity
  simp only [linearPart, quadraticPart, norm_zero, hb₁, hb₂, true_and, and_true,
    Real.norm_eq_abs, le_div_iff₀ hR, le_div_iff₀ (sq_pos_of_pos hR)]
  have he (x : ℝ) : |x| * R = |x * R| := by rw [abs_mul, abs_of_pos hR]
  have he' (x : ℝ) : |x| * R ^ 2 = |x * R ^ 2| := by rw [abs_mul, abs_of_nonneg (sq_nonneg R)]
  simp only [he, he', abs_le]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> linarith

theorem norm_le_of_eval {B : ℝ} (h : ∀ z, ‖z‖ ≤ 1 → |P.eval z| ≤ B) : ‖P‖ ≤ 4 * B := by
  obtain ⟨hl, hq⟩ := P.parts_le_of_eval zero_lt_one h
  rw [mul_one] at hl
  rw [one_pow, mul_one] at hq
  have hl' : ‖P.linearPart‖ ≤ 4 * B := by linarith [norm_nonneg P.linearPart]
  have hv := h 0 (by simp)
  rw [eval_zero, ← Real.norm_eq_abs] at hv
  exact P.norm_le_iff.mpr ⟨by linarith [norm_nonneg P.value],
    P.linearPart.norm_dx_le.trans hl', P.linearPart.norm_dy_le.trans hl',
    P.quadraticPart.norm_dxx_le.trans hq, P.quadraticPart.norm_dxy_le.trans hq,
    P.quadraticPart.norm_dyy_le.trans hq⟩

def precompose (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) : PlanarQuadratic :=
  let u := L (1, 0)
  let v := L (0, 1)
  let H := fun x y : ℝ × ℝ ↦
    P.dxx * x.1 * y.1 + P.dxy * (x.1 * y.2 + x.2 * y.1) + P.dyy * x.2 * y.2
  ⟨P.value, P.dx * u.1 + P.dy * u.2, P.dx * v.1 + P.dy * v.2, H u u, H u v, H v v⟩

theorem precompose_eval (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (z : ℝ × ℝ) :
    (P.precompose L).eval z = P.eval (L z) := by
  have he : L z = z.1 • L (1, 0) + z.2 • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [he]
  simp only [eval, precompose, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring
open Topology

variable {M a R : ℝ} {z : ℝ × ℝ}

/-! Scale dependent coefficient estimates after shifting a polynomial
on a ball shorter than the inverse scale. -/
theorem withoutValue_eq_sum (P : PlanarQuadratic) : P.withoutValue =
    P.linearPart + P.quadraticPart := by
  ext <;> simp [withoutValue, linearPart, quadraticPart, add_def]

theorem norm_shift_linearPart (P : PlanarQuadratic) (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖P.linearPart.shift z‖ ≤ 2 * R * ‖P.linearPart‖ := by
  have hh : ‖P.linearPart‖ ≤ 2 * R * ‖P.linearPart‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  refine ((P.linearPart.shift z).norm_le_of_value ?_ ?_).trans (max_le le_rfl le_rfl)
  · exact (P.norm_linearPart_eval_le z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz (by norm_num)) (norm_nonneg _))
  · have he : (P.linearPart.shift z).withoutValue = P.linearPart := by
      ext <;> simp [withoutValue, linearPart, shift, first, second]
    rwa [he]

namespace Scaled
variable {P : PlanarQuadratic} (h : P.Scaled M a)
include h

theorem shift_linear_le (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) : ‖P.linearPart.shift z‖ ≤ 2 * M * (a * R) :=
  (P.norm_shift_linearPart hR hz).trans ((mul_le_mul_of_nonneg_left h.linear
    (by positivity : 0 ≤ 2 * R)).trans_eq (by ring))

theorem shift_quadratic_le (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖P.quadraticPart.shift z‖ ≤ 5 * M * (a * R) ^ 2 :=
  (P.quadraticPart.norm_shift_le_of_one_le hR hz).trans
    ((mul_le_mul_of_nonneg_left h.quadratic (by positivity : 0 ≤ 5 * R ^ 2)).trans_eq (by ring))

theorem shift_sum_le (hR : 1 ≤ R) (ha : a * R ≤ 1) (hz : ‖z‖ ≤ R) :
    ‖P.linearPart.shift z‖ + ‖P.quadraticPart.shift z‖ ≤ 7 * M * (a * R) := by
  apply (add_le_add (h.shift_linear_le hR hz) (h.shift_quadratic_le hR hz)).trans
  have h₀ := mul_nonneg h.scale.1 (zero_le_one.trans hR)
  have he : (a * R) ^ 2 ≤ a * R := by nlinarith
  linarith [mul_le_mul_of_nonneg_left he h.amplitude.1]

theorem shift_withoutValue_le (hR : 1 ≤ R) (ha : a * R ≤ 1) (hz : ‖z‖ ≤ R) :
    ‖P.withoutValue.shift z‖ ≤ 7 * M * (a * R) := by
  rw [P.withoutValue_eq_sum, add_shift]
  exact (norm_add_le _ _).trans (h.shift_sum_le hR ha hz)

theorem norm_shift_value (hR : 1 ≤ R) (ha : a * R ≤ 1) (hz : ‖z‖ ≤ R) :
    ‖(P.shift z).value - P.value‖ ≤ 7 * M * (a * R) := by
  change ‖P.eval z - P.value‖ ≤ _
  rw [← P.eval_withoutValue]
  exact (P.withoutValue.shift z).norm_value_le.trans (h.shift_withoutValue_le hR ha hz)

theorem norm_shift (hv : ‖P.value‖ ≤ M) (hR : 1 ≤ R) (ha : a * R ≤ 1) (hz : ‖z‖ ≤ R) :
    ‖P.shift z‖ ≤ 8 * M := by
  have he : P.shift z = (P.withoutValue.shift z).addValue P.value := by
    ext <;> simp [shift, addValue, first, second, withoutValue, eval]
    ring
  rw [he]
  apply ((P.withoutValue.shift z).norm_addValue_le _).trans
  have hM := h.amplitude.1
  grw [h.shift_withoutValue_le hR ha hz, hv, ha]
  exact le_of_eq (by ring)

theorem shift_remainder_le (hR : 1 ≤ R) (ha : a * R ≤ 1) (hz : ‖z‖ ≤ R) :
    let A := P.linearPart.shift z
    let B := P.quadraticPart.shift z
    ‖A‖ ^ 3 + (‖A‖ + ‖B‖) * ‖B‖ ≤ 43 * (M ^ 2 * (a * R) ^ 3) := by
  have hM := h.amplitude.1
  have h₀ := h.scale.1
  apply (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h.shift_linear_le hR hz) 3)
    (mul_le_mul (h.shift_sum_le hR ha hz) (h.shift_quadratic_le hR hz)
      (norm_nonneg _) (by positivity))).trans
  have hh := mul_le_mul_of_nonneg_left h.amplitude.2
    (by positivity : 0 ≤ M ^ 2 * (a * R) ^ 3)
  linarith
end Scaled

/-! Scale dependent changes of the gradient and the full coefficient
vector under translation. -/

theorem norm_gradient_sub (z y : ℝ × ℝ) :
    ‖P.first z - P.first y‖ ≤ 2 * ‖P.quadraticPart‖ * ‖z - y‖ ∧
    ‖P.second z - P.second y‖ ≤ 2 * ‖P.quadraticPart‖ * ‖z - y‖ := by
  rw [show P.first z - P.first y = P.dxx * (z.1 - y.1) + P.dxy * (z.2 - y.2) by
        unfold first; ring,
    show P.second z - P.second y = P.dxy * (z.1 - y.1) + P.dyy * (z.2 - y.2) by
        unfold second; ring]
  exact ⟨norm_pairing_le (z - y) P.quadraticPart.norm_dxx_le P.quadraticPart.norm_dxy_le,
    norm_pairing_le (z - y) P.quadraticPart.norm_dxy_le P.quadraticPart.norm_dyy_le⟩

namespace Scaled
variable {P : PlanarQuadratic} (h : P.Scaled M a)
include h

theorem gradient_le (hz : a * ‖z‖ ≤ 1) : ‖P.first z‖ ≤ 3 * M * a ∧ ‖P.second z‖ ≤ 3 * M * a := by
  have hM := h.amplitude.1
  have ha := h.scale.1
  obtain ⟨hx, hy⟩ := P.norm_gradient_sub z 0
  rw [first_zero, sub_zero] at hx
  rw [second_zero, sub_zero] at hy
  have hh : 2 * ‖P.quadraticPart‖ * ‖z‖ + M * a ≤ 3 * M * a := by
    grw [h.quadratic]
    linarith [mul_le_mul_of_nonneg_left hz (mul_nonneg hM ha)]
  exact ⟨(norm_le_norm_sub_add _ P.dx).trans ((add_le_add hx
    (P.linearPart.norm_dx_le.trans h.linear)).trans hh),
    (norm_le_norm_sub_add _ P.dy).trans ((add_le_add hy
      (P.linearPart.norm_dy_le.trans h.linear)).trans hh)⟩

theorem shifted (hM : 3 * M ≤ 1) (hz : a * ‖z‖ ≤ 1) : (P.shift z).Scaled (3 * M) a := by
  have hm := h.amplitude.1
  have ha := h.scale.1
  obtain ⟨hx, hy⟩ := h.gradient_le hz
  refine ⟨⟨by positivity, hM⟩, h.scale, ?_, ?_⟩
  · rw [norm_le_iff]
    simp only [linearPart, shift, norm_zero]
    exact ⟨by positivity, hx, hy, by positivity, by positivity, by positivity⟩
  · exact h.quadratic.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

theorem eval_difference_le {y : ℝ × ℝ} (hz : a * ‖z‖ ≤ 1) (hy : a * ‖y‖ ≤ 1) :
    ‖P.eval z - P.eval y‖ ≤ 6 * M * a * ‖z - y‖ := by
  let v := (1 / 2 : ℝ) • (z + y)
  have ha := h.scale.1
  have hv : a * ‖v‖ ≤ 1 := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [mul_le_mul_of_nonneg_left (norm_add_le z y) ha]
  obtain ⟨h₁, h₂⟩ := h.gradient_le hv
  rw [show P.eval z - P.eval y = P.first v * (z.1 - y.1) + P.second v * (z.2 - y.2) by
    simp only [v, eval, first, second, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul]; ring]
  rw [show 6 * M * a = 2 * (3 * M * a) by ring]
  exact norm_pairing_le (z - y) h₁ h₂

theorem shift_difference_le {y : ℝ × ℝ} (hz : a * ‖z‖ ≤ 1) (hy : a * ‖y‖ ≤ 1) :
    ‖P.withoutValue.shift z - P.withoutValue.shift y‖ ≤ 6 * M * a * ‖z - y‖ := by
  have hM := h.amplitude.1
  have ha := h.scale.1
  have hc : 2 * ‖P.quadraticPart‖ * ‖z - y‖ ≤ 6 * M * a * ‖z - y‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hh := mul_le_mul_of_nonneg_left (by nlinarith [h.scale.2] : a ^ 2 ≤ a) hM
    linarith [h.quadratic, mul_nonneg hM ha]
  obtain ⟨hx, hy'⟩ := P.norm_gradient_sub z y
  rw [norm_le_iff]
  simp only [sub_def, shift,
    eval_withoutValue, sub_sub_sub_cancel_right, sub_self, norm_zero]
  exact ⟨h.eval_difference_le hz hy, hx.trans hc, hy'.trans hc,
    by positivity, by positivity, by positivity⟩
end Scaled
end PlanarQuadratic
end SpiralWave
