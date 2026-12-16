/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.PDE.ParabolicComparison
public import SpiralWave.General.Calculus.QuadraticApproximation

@[expose] public noncomputable section

namespace SpiralWave
open Filter InnerProductSpace Set
open scoped ContDiff Laplacian NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! Pointwise algebra of residuals for a linear parabolic system.
The sign convention is diffusion plus reaction minus time derivative. -/
structure HasParabolicResidual (D : E →ₗ[ℝ] E) (A : E →L[ℝ] E) (t : ℝ) (x : ℝ^2)
    (u : ℝ → ℝ^2 → E) (r : E) : Prop where
  smooth : ContDiff ℝ 2 (u t)
  time : HasDerivAt (fun s ↦ u s x) (D (Δ (u t) x) + A (u t x) - r) t

namespace HasParabolicResidual
variable {D : E →ₗ[ℝ] E} {A : E →L[ℝ] E} {t : ℝ} {x : ℝ^2} {u v : ℝ → ℝ^2 → E} {r q : E}

theorem add (hu : HasParabolicResidual D A t x u r) (hv : HasParabolicResidual D A t x v q) :
    HasParabolicResidual D A t x (fun s y ↦ u s y + v s y) (r + q) := by
  refine ⟨hu.smooth.add hv.smooth, ?_⟩
  apply (hu.time.add hv.time).congr_deriv
  have he : Δ (fun y ↦ u t y + v t y) x = Δ (u t) x + Δ (v t) x :=
    hu.smooth.contDiffAt.laplacian_add hv.smooth.contDiffAt
  rw [he, map_add, map_add]
  abel

theorem sub (hu : HasParabolicResidual D A t x u r) (hv : HasParabolicResidual D A t x v q) :
    HasParabolicResidual D A t x (fun s y ↦ u s y - v s y) (r - q) := by
  refine ⟨hu.smooth.sub hv.smooth, ?_⟩
  apply (hu.time.sub hv.time).congr_deriv
  have he : Δ (fun y ↦ u t y - v t y) x = Δ (u t) x - Δ (v t) x :=
    hu.smooth.contDiffAt.laplacian_sub hv.smooth.contDiffAt
  rw [he, map_sub, map_sub]
  abel

theorem smul (hu : HasParabolicResidual D A t x u r) (a : ℝ) :
    HasParabolicResidual D A t x (fun s y ↦ a • u s y) (a • r) := by
  refine ⟨hu.smooth.const_smul a, ?_⟩
  apply (hu.time.const_smul a).congr_deriv
  have he : Δ (fun y ↦ a • u t y) x = a • Δ (u t) x := laplacian_smul a hu.smooth.contDiffAt
  rw [he, map_smul, map_smul, smul_sub, smul_add]

theorem congr (hu : HasParabolicResidual D A t x u r) (h : r = q) :
    HasParabolicResidual D A t x u q := h ▸ hu
end HasParabolicResidual

/-! Product rule for a convected polynomial times a traveling profile. -/
def convectedProfile (c K Ω β : ℝ) (P : PlanarQuadratic) (a : ℝ)
    (v : ℝ → E) (t : ℝ) (x : ℝ^2) : E := P.convected c a t x • travelingProfile v K Ω β t x

namespace convectedProfile
variable {v : ℝ → E} (hv : ContDiff ℝ ∞ v) (c K Ω β : ℝ) (P : PlanarQuadratic) (a t : ℝ) (x : ℝ^2)
include hv

theorem contDiff : ContDiff ℝ ∞ (fun z : ℝ × ℝ^2 ↦ convectedProfile c K Ω β P a v z.1 z.2) :=
  (P.convected_contDiff c a).smul (travelingProfile.contDiff hv K Ω β)

theorem laplacian :
    Δ (convectedProfile c K Ω β P a v t) x =
      let θ := K * x 0 - Ω * t + β
      P.convected c a t x • K ^ 2 • deriv (deriv v) θ +
        (P.dxx + P.dyy) • v θ +
        (2 * K * P.first (movingCoordinates c t x)) • deriv v θ := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have he₀ : e 0 0 = 1 := by simp [e, EuclideanSpace.basisFun_apply]
  have he₁ : e 1 0 = 0 := by simp [e, EuclideanSpace.basisFun_apply]
  unfold convectedProfile
  rw [laplacian_function_smul (P.convected_smooth c a t) (travelingProfile.smooth hv K Ω β t),
    travelingProfile.laplacian hv]
  simp only [cutoffLaplacianError, PlanarQuadratic.convected_laplacian, Fin.sum_univ_two,
    PlanarQuadratic.convected_dx, PlanarQuadratic.convected_dy, travelingProfile.space hv]
  simp only [show EuclideanSpace.basisFun (Fin 2) ℝ = e from rfl, he₀, he₁, mul_zero, zero_smul,
    smul_zero, add_zero, travelingProfile]
  module

theorem residual (D : E →ₗ[ℝ] E) (A : E →L[ℝ] E) :
    HasParabolicResidual D A t x (convectedProfile c K Ω β P a v)
      (let θ := K * x 0 - Ω * t + β
       P.convected c a t x •
         (K ^ 2 • D (deriv (deriv v) θ) + Ω • deriv v θ + A (v θ)) +
       (P.dxx + P.dyy) • D (v θ) +
       P.first (movingCoordinates c t x) • ((2 * K) • D (deriv v θ) + c • v θ) -
       a • v θ) := by
  refine ⟨(P.convected_smooth c a t).smul (travelingProfile.smooth hv K Ω β t), ?_⟩
  apply ((P.convected_time c a t x).smul (travelingProfile.time hv K Ω β t x)).congr_deriv
  rw [laplacian hv]
  simp only [convectedProfile, travelingProfile, map_add, map_smul]
  module
end convectedProfile

theorem travelingProfile.residual {v : ℝ → E} (hv : ContDiff ℝ ∞ v) (K Ω β t : ℝ)
    (x : ℝ^2) (D : E →ₗ[ℝ] E) (A : E →L[ℝ] E) :
    HasParabolicResidual D A t x (travelingProfile v K Ω β)
      (let θ := K * x 0 - Ω * t + β
       K ^ 2 • D (deriv (deriv v) θ) + Ω • deriv v θ + A (v θ)) := by
  refine ⟨travelingProfile.smooth hv K Ω β t, ?_⟩
  apply (travelingProfile.time hv K Ω β t x).congr_deriv
  rw [travelingProfile.laplacian hv, map_smul]
  unfold travelingProfile
  module

/-! Partial derivatives supplied by the challenge's classical solution class. -/

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} {u : ℝ → ℝ^2 → H}

theorem IsRDESolution.sub_bound {v : ℝ → ℝ^2 → H}
    (hu : IsRDESolution f D u) (hv : IsRDESolution f D v) {T : ℝ} (hT : 0 < T) :
    ∃ B ≥ 0, ∀ t ∈ Icc 0 T, ∀ x, ‖u t x - v t x‖ ≤ B := by
  obtain ⟨M, hM⟩ := (hu.bounded T hT).exists_norm_le
  obtain ⟨N, hN⟩ := (hv.bounded T hT).exists_norm_le
  refine ⟨max (M + N) 0, le_max_right _ _, fun t ht x ↦ ?_⟩
  have hm : (t, x) ∈ Icc 0 T ×ˢ univ := ⟨ht, mem_univ _⟩
  exact (norm_sub_le _ _).trans ((add_le_add (hM _ (mem_image_of_mem _ hm))
    (hN _ (mem_image_of_mem _ hm))).trans (le_max_left _ _))

theorem IsRDESolution.spatial_contDiff (hu : IsRDESolution f D u) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (u t) := by
  apply contDiffOn_univ.mp
  exact hu.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x _ ↦ ⟨ht, mem_univ x⟩)

theorem IsRDESolution.time_contDiffOn (hu : IsRDESolution f D u) (x : ℝ^2) :
    ContDiffOn ℝ ∞ (fun t ↦ u t x) (Ioi 0) :=
  hu.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ ht ↦ ⟨ht, mem_univ x⟩)

theorem IsRDESolution.hasDerivAt_time (hu : IsRDESolution f D u) {t : ℝ} (ht : 0 < t) (x : ℝ^2) :
    HasDerivAt (fun s ↦ u s x) (D (Δ (u t) x) + f (u t x)) t := by
  have hd := ((hu.time_contDiffOn x).differentiableOn (by simp) t ht).differentiableAt
    (Ioi_mem_nhds ht)
  simpa only [hu.pde t ht x] using hd.hasDerivAt

theorem IsRDESolution.continuousOn_slab (hu : IsRDESolution f D u) {T : ℝ} (hT : 0 < T) :
    ContinuousOn (fun p : ℝ × ℝ^2 ↦ u p.1 p.2) (Icc 0 T ×ˢ univ) := (hu.cont T hT).continuousOn

theorem IsRDESolution.hasDerivAt_difference {v : ℝ → ℝ^2 → H}
    (hu : IsRDESolution f D u) (hv : IsRDESolution f D v) {t : ℝ} (ht : 0 < t) (x : ℝ^2) :
    HasDerivAt (fun s ↦ u s x - v s x)
      (D (Δ (fun y ↦ u t y - v t y) x) + (f (u t x) - f (v t x))) t := by
  have hux : ContDiff ℝ 2 (u t) := (hu.spatial_contDiff ht).of_le (by simp)
  have hvx : ContDiff ℝ 2 (v t) := (hv.spatial_contDiff ht).of_le (by simp)
  have hΔ : Δ (fun y ↦ u t y - v t y) x = Δ (u t) x - Δ (v t) x :=
    hux.contDiffAt.laplacian_sub hvx.contDiffAt
  rw [hΔ, map_sub, sub_add_sub_comm]
  exact (hu.hasDerivAt_time ht x).sub (hv.hasDerivAt_time ht x)
end

namespace IsSmoothParabolic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H} (h : IsSmoothParabolic f D)

/-! Classical comparison of a difference of two trajectories with an
approximate variation. Spatially unbounded variations are allowed. -/
include h

theorem exists_exponential_perturbation_bound {T η L : ℝ} (hT : 0 < T)
    (hη : 0 ≤ η) (hL : 0 ≤ L) (R : ℝ) :
    ∃ C ≥ 0, ∀ u v z r : ℝ → ℝ^2 → H, ∀ A : ℝ → ℝ^2 → H →L[ℝ] H, ∀ B ≥ 0,
    IsRDESolution f D u → IsRDESolution f D v →
    ContinuousOn (fun p : ℝ × ℝ^2 ↦ z p.1 p.2) (Icc 0 T ×ˢ univ) →
    ContDiffOn ℝ 1 (Function.uncurry z) (Ioi 0 ×ˢ univ) →
    (∀ t ∈ Ioc 0 T, ∀ x, HasParabolicResidual D (A t x) t x z (r t x)) →
    (∃ M ≥ 0, ∀ t ∈ Icc 0 T, ∀ x, ‖z t x‖ ≤ M * Real.exp (η * ‖x‖)) →
    (∀ x, ‖v 0 x - u 0 x - z 0 x‖ ≤ B * Real.exp (η * ‖x‖)) →
    (∀ t ∈ Ioc 0 T, ∀ x, ‖f (v t x) - f (u t x) - A t x (z t x) + r t x‖ ≤
      L * ‖v t x - u t x - z t x‖ + B * Real.exp (η * ‖x‖)) →
    ∀ t ∈ Icc 0 T, ∀ x, ‖x‖ ≤ R → ‖v t x - u t x - z t x‖ ≤ C * B := by
  obtain ⟨C, hC, hc⟩ := h.exists_exponential_comparison_bound T hη hL R
  refine ⟨C, hC, ?_⟩
  rintro u v z r A B hB hu hv hz hj hd ⟨M, hM, hbound⟩ hi hf
  let e := fun t x ↦ v t x - u t x - z t x
  let F := fun t x ↦ f (v t x) - f (u t x) - A t x (z t x) + r t x
  have hec : ContinuousOn (fun p : ℝ × ℝ^2 ↦ e p.1 p.2) (Icc 0 T ×ˢ univ) :=
    ((hv.continuousOn_slab hT).sub (hu.continuousOn_slab hT)).sub hz
  have hu' (t : ℝ) (ht : 0 < t) : ContDiff ℝ 2 (u t) := (hu.spatial_contDiff ht).of_le (by simp)
  have hv' (t : ℝ) (ht : 0 < t) : ContDiff ℝ 2 (v t) := (hv.spatial_contDiff ht).of_le (by simp)
  have hex (t : ℝ) (ht : t ∈ Ioc 0 T) : ContDiff ℝ 2 (e t) :=
    ((hv' t ht.1).sub (hu' t ht.1)).sub (hd t ht 0).smooth
  have het (t : ℝ) (ht : t ∈ Ioc 0 T) (x : ℝ^2) :
      HasDerivAt (fun s ↦ e s x) (D (Δ (e t) x) + F t x) t := by
    have hΔ : Δ (e t) x = Δ (fun y ↦ v t y - u t y) x - Δ (z t) x :=
      ((hv' t ht.1).sub (hu' t ht.1)).contDiffAt.laplacian_sub (hd t ht x).smooth.contDiffAt
    apply ((hv.hasDerivAt_difference hu ht.1 x).sub (hd t ht x).time).congr_deriv
    rw [hΔ, map_sub]
    unfold F
    abel
  obtain ⟨N, hN, hsub⟩ := hv.sub_bound hu hT
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ^2) :
      ‖e t x‖ ≤ (N + M) * Real.exp (η * ‖x‖) := by
    have h₁ := Real.one_le_exp_iff.mpr (mul_nonneg hη (norm_nonneg x))
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      ((hsub t ht x).trans (le_mul_of_one_le_right hN h₁)) (hbound t ht x))
  exact hc e F _ (by positivity) B hB hec
    (((hv.smooth.sub hu.smooth).of_le (by simp)).sub hj) hex het hi hb hf
end IsSmoothParabolic

/-! Classical comparison with a prescribed second variation in a
background close to the exact trajectory. -/
theorem second_variation_growth {Q K W G H₀ B e : ℝ} (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hW : 0 ≤ W) (hG : 0 ≤ G) (hH : 0 ≤ H₀) (he : 1 ≤ e)
    {w z l d b : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d)
    (hw' : w ≤ W * e) (hz' : z ≤ G * e) (hl' : l ≤ G * e)
    (hd' : d ≤ H₀ * e) (hb : b ≤ B * e ^ 3) :
    (Q * w + K * z ^ 2) * z + Q * (z + l) * d + b ≤
      ((Q * W + K * G ^ 2) * G + Q * (G + G) * H₀ + B) * e ^ 3 := by
  have he' := zero_le_one.trans he
  have he₂ := le_self_pow₀ he (show (2 : ℕ) ≠ 0 by decide)
  have hw₂ := hw'.trans (mul_le_mul_of_nonneg_left he₂ hW)
  have hd₂ := hd'.trans (mul_le_mul_of_nonneg_left he₂ hH)
  calc
    _ ≤ (Q * (W * e ^ 2) + K * (G * e) ^ 2) * (G * e) +
        Q * (G * e + G * e) * (H₀ * e ^ 2) + B * e ^ 3 := by gcongr
    _ = _ := by ring

theorem second_variation_scaled
    {Q K A B C M a d : ℝ} (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hM : M ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    let G := B * (3 * M * a)
    C * ((Q * (A * a ^ 2) + K * G ^ 2) * G + Q * (G + G) * (B * (2 * M * a ^ 2)) + d) ≤
      C * ((Q * A + K * (B * 3) ^ 2) * (B * 3) + Q * (B * 3 + B * 3) * (B * 2) + 1) * (M * a ^ 3 + d) := by
  let G := B * (3 * M * a)
  let H₀ := B * (2 * M * a ^ 2)
  let F := (Q * A + K * (B * 3) ^ 2) * (B * 3) + Q * (B * 3 + B * 3) * (B * 2)
  have hF : 0 ≤ F := by unfold F; positivity
  have hm := hM.1
  have hG : G ≤ B * (3 * 1 * a) := by unfold G; gcongr; exact hM.2
  have hH : H₀ ≤ B * (2 * 1 * a ^ 2) := by unfold H₀; gcongr; exact hM.2
  have hG₀ : 0 ≤ G := by unfold G; positivity
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC
  calc
    _ ≤ (Q * (A * a ^ 2) + K * (B * (3 * 1 * a)) ^ 2) * G +
        Q * (G + G) * (B * (2 * 1 * a ^ 2)) + d := by
      change (Q * (A * a ^ 2) + K * G ^ 2) * G + Q * (G + G) * H₀ + d ≤ _
      gcongr
    _ = F * (M * a ^ 3) + d := by unfold G F; ring
    _ ≤ (F + 1) * (M * a ^ 3 + d) := by nlinarith [mul_nonneg hF hd, mul_nonneg hm (pow_nonneg ha 3)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {f : H → H} {D : H →ₗ[ℝ] H}

namespace IsSmoothParabolic
variable (h : IsSmoothParabolic f D)
include h in
theorem exists_second_variation_bound {T η : ℝ} (hT : 0 < T) (hη : 0 ≤ η) (R : ℝ)
    {L Q K : ℝ≥0} (hL : LipschitzWith L f) (hQ : LipschitzWith Q (fderiv ℝ f))
    (hK : LipschitzWith K (fderiv ℝ (fderiv ℝ f))) :
    ∃ C ≥ 0, ∀ u v z w l r : ℝ → ℝ^2 → H, ∀ W ≥ 0, ∀ G ≥ 0, ∀ H₀ ≥ 0, ∀ B ≥ 0,
    IsRDESolution f D u → IsRDESolution f D v →
    ContinuousOn (fun p : ℝ × ℝ^2 ↦ z p.1 p.2) (Icc 0 T ×ˢ univ) →
    ContDiffOn ℝ 1 (Function.uncurry z) (Ioi 0 ×ˢ univ) →
    (∀ t ∈ Ioc 0 T, ∀ x, HasParabolicResidual D (fderiv ℝ f (w t x)) t x z (r t x)) →
    (∀ t ∈ Icc 0 T, ∀ x, ‖z t x‖ ≤ G * Real.exp (η * ‖x‖)) →
    (∀ t ∈ Ioc 0 T, ∀ x, ‖l t x‖ ≤ G * Real.exp (η * ‖x‖)) →
    (∀ t ∈ Ioc 0 T, ∀ x, ‖z t x - l t x‖ ≤ H₀ * Real.exp (η * ‖x‖)) →
    (∀ t ∈ Ioc 0 T, ∀ x, ‖u t x - w t x‖ ≤ W * Real.exp (η * ‖x‖)) →
    (∀ x, ‖v 0 x - u 0 x - z 0 x‖ ≤ B * Real.exp (3 * η * ‖x‖)) →
    (∀ t ∈ Ioc 0 T, ∀ x,
      ‖r t x + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) (w t x) (l t x) (l t x)‖ ≤
        B * Real.exp (3 * η * ‖x‖)) →
    ∀ t ∈ Icc 0 T, ∀ x, ‖x‖ ≤ R → ‖v t x - u t x - z t x‖ ≤
      C * ((Q * W + K * G ^ 2) * G + Q * (G + G) * H₀ + B) := by
  obtain ⟨C, hC, hbound⟩ := h.exists_exponential_perturbation_bound hT
    (by positivity : 0 ≤ 3 * η) L.coe_nonneg R
  refine ⟨C, hC, fun u v z w l r W hW G hG H₀ hH B hB hu hv hc hj hd hz hl he hw hi hr ↦ ?_⟩
  let A := (Q * W + K * G ^ 2) * G + Q * (G + G) * H₀ + B
  have ha : B ≤ A := le_add_of_nonneg_left (by positivity)
  refine hbound u v z r (fun t x ↦ fderiv ℝ f (w t x)) A (hB.trans ha) hu hv hc hj hd
    ⟨G, hG, fun t ht x ↦ (hz t ht x).trans ?_⟩
    (fun x ↦ (hi x).trans (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)) ?_
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith : η ≤ 3 * η) (norm_nonneg _))) hG
  intro t ht x
  apply (norm_reaction_residual_le h.smooth hL hQ hK _ _ _ _ (l t x) _).trans
  apply add_le_add le_rfl
  have hx : Real.exp (3 * η * ‖x‖) = Real.exp (η * ‖x‖) ^ 3 := by
    rw [mul_assoc, ← Real.exp_natCast_mul]
    norm_num
  have hh := hr t ht x
  rw [hx] at hh ⊢
  exact second_variation_growth Q.coe_nonneg K.coe_nonneg hW hG hH
    (Real.one_le_exp_iff.mpr (mul_nonneg hη (norm_nonneg x)))
    (norm_nonneg _) (norm_nonneg _)
    (hw t ht x) (hz t ⟨ht.1.le, ht.2⟩ x) (hl t ht x) (he t ht x) hh
end IsSmoothParabolic
end SpiralWave
