/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Foundations.Complexification

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function Set
open scoped ContDiff NNReal Topology

section
/-! First and second derivatives of analytic maps along lines. -/

section
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
omit [CompleteSpace F] in
theorem analytic_hasDerivAt_line {f : E → F} (ha : AnalyticAt 𝕜 f 0) (v : E) :
    HasDerivAt (fun t : 𝕜 ↦ f (t • v)) (fderiv 𝕜 f 0 v) 0 := by
  have hh := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id (0 : 𝕜)).smul_const v) (by simp)
  simpa only [zero_smul, one_smul, Function.comp_def, id_eq] using hh

theorem analytic_second_deriv_line {f : E → F} (ha : AnalyticAt 𝕜 f 0) (v : E) :
    deriv (deriv (fun t : 𝕜 ↦ f (t • v))) 0 = fderiv 𝕜 (fderiv 𝕜 f) 0 v v := by
  have hd : deriv (fun t : 𝕜 ↦ t • v) = fun _ ↦ v :=
    funext fun t ↦ by simpa using ((hasDerivAt_id' t).smul_const v).deriv
  have hh := iteratedDeriv_vcomp_two (f := fun t : 𝕜 ↦ t • v) (g := f) (x := 0)
    (by simpa using (show ContDiffAt 𝕜 2 f 0 from ha.contDiffAt)) (by fun_prop)
  simpa [iteratedDeriv_succ, iteratedFDeriv_two_apply, comp_def, hd] using hh
end

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem analytic_complex_line {f : E → F} (hf : AnalyticAt ℂ f 0) (v : E) :
    AnalyticAt ℂ (fun t : ℂ ↦ f (t • v)) 0 := by
  apply AnalyticAt.comp (f := fun t : ℂ ↦ t • v)
  · simpa only [zero_smul] using hf
  exact ((ContinuousLinearMap.id ℂ ℂ).smulRight v).analyticAt _

omit [CompleteSpace F] in
private theorem restrict_line {f : ℂ → F} {v : F} {t : ℝ} (hf : HasDerivAt f v ↑t) :
    HasDerivAt (fun s : ℝ ↦ f s) v t := by
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using!
    hf.scomp t Complex.ofRealCLM.hasDerivAt

theorem second_real_line {f : ℂ → F} (hf : AnalyticAt ℂ f 0) :
    deriv (deriv (fun t : ℝ ↦ f t)) 0 = deriv (deriv f) 0 := by
  have ht := Complex.continuous_ofReal.tendsto' 0 _ Complex.ofReal_zero
  have he : deriv (fun t : ℝ ↦ f t) =ᶠ[𝓝 0] fun t : ℝ ↦ deriv f t := by
    filter_upwards [ht.eventually hf.eventually_analyticAt] with t ht
    exact (restrict_line ht.differentiableAt.hasDerivAt).deriv
  rw [he.deriv_eq]
  apply HasDerivAt.deriv
  apply restrict_line
  rw [Complex.ofReal_zero]
  exact hf.deriv.differentiableAt.hasDerivAt

end

/-! Second derivatives of analytic maps under linear maps and scalar multiplication. -/

section
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem analytic_second_deriv_clm {f : 𝕜 → E} (hf : AnalyticAt 𝕜 f 0) (T : E →L[𝕜] F) :
    deriv (deriv (fun t ↦ T (f t))) 0 = T (deriv (deriv f) 0) := by
  have he : deriv (fun t ↦ T (f t)) =ᶠ[𝓝 0] fun t ↦ T (deriv f t) := by
    filter_upwards [hf.eventually_analyticAt] with t ht
    exact (T.hasFDerivAt.comp_hasDerivAt t ht.differentiableAt.hasDerivAt).deriv
  exact he.deriv_eq.trans (T.hasFDerivAt.comp_hasDerivAt 0 hf.deriv.differentiableAt.hasDerivAt).deriv

theorem analytic_second_deriv_smul {c : 𝕜 → 𝕜} {f : 𝕜 → E}
    (hc : AnalyticAt 𝕜 c 0) (hf : AnalyticAt 𝕜 f 0) :
    deriv (deriv (fun t ↦ c t • f t)) 0 =
      c 0 • deriv (deriv f) 0 + (2 * deriv c 0) • deriv f 0 + deriv (deriv c) 0 • f 0 := by
  have h := iteratedDerivWithin_smul (n := 2) (mem_univ _) uniqueDiffOn_univ
    hc.contDiffAt.contDiffWithinAt hf.contDiffAt.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at h
  norm_num [Finset.sum_range_succ, Nat.choose, iteratedDeriv_succ] at h
  rw [show (fun t ↦ c t • f t) = c • f from rfl, h]
  module

theorem analytic_second_deriv_sq_smul {f : 𝕜 → E} (hf : AnalyticAt 𝕜 f 0) :
    deriv (deriv (fun t : 𝕜 ↦ t ^ 2 • f t)) 0 = (2 : 𝕜) • f 0 := by
  have he : deriv (fun t : 𝕜 ↦ t ^ 2) = fun t ↦ 2 * t := by
    funext t
    simp
  have hpow : AnalyticAt 𝕜 (fun t : 𝕜 ↦ t ^ 2) 0 := by fun_prop
  rw [analytic_second_deriv_smul hpow hf, he]
  simp only [zero_pow two_ne_zero, zero_smul, mul_zero, zero_add, deriv_const_mul_id]

theorem analytic_second_deriv_add {f g : 𝕜 → E} (hf : AnalyticAt 𝕜 f 0) (hg : AnalyticAt 𝕜 g 0) :
    deriv (deriv (fun t ↦ f t + g t)) 0 = deriv (deriv f) 0 + deriv (deriv g) 0 := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
    iteratedDeriv_fun_add (n := 2) hf.contDiffAt hg.contDiffAt
end

/-! A quadratic upper bound controls the second derivative at its contact point. -/
theorem second_derivative_nonpos_of_continuous_localMax {g : ℝ → ℝ} {a : ℝ}
    (hg : ContinuousAt g a) (hm : IsLocalMax g a) : deriv (deriv g) a ≤ 0 := by
  by_contra! hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hm.deriv_eq_zero hg
  have he : g =ᶠ[𝓝 a] (fun _ ↦ g a) := by
    filter_upwards [hm, hmin] with t ht ht'
    exact le_antisymm ht ht'
  have hd : deriv g =ᶠ[𝓝 a] (fun _ ↦ 0) := by simpa only [deriv_const'] using he.deriv
  have hz : deriv (deriv g) a = 0 := by rw [hd.deriv_eq, deriv_const]
  linarith

theorem second_derivative_le_of_quadratic_upper_bound {g : ℝ → ℝ} {d : ℝ}
    (hg : ContDiffAt ℝ 2 g 0) (h0 : g 0 = 0)
    (hb : ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ -d * t ^ 2) : deriv (deriv g) 0 ≤ -2 * d := by
  let F := fun t : ℝ ↦ g t + d * t ^ 2
  have hm : IsLocalMax F 0 := by
    filter_upwards [hb] with t ht
    change g t + d * t ^ 2 ≤ g 0 + d * 0 ^ 2
    rw [h0]
    nlinarith
  have hFc : ContinuousAt F 0 := hg.continuousAt.add (by fun_prop)
  have hn := second_derivative_nonpos_of_continuous_localMax hFc hm
  have he : deriv F =ᶠ[𝓝 0] (fun t ↦ deriv g t + d * (2 * t)) := by
    filter_upwards [hg.eventually (by norm_num)] with t ht
    change deriv (fun t ↦ g t + d * t ^ 2) t = _
    rw [deriv_fun_add (ht.differentiableAt (by norm_num)) (by fun_prop), deriv_const_mul_field]
    have hp : deriv (fun y : ℝ ↦ y ^ 2) t = 2 * t := by
      simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
        ((hasDerivAt_id t).pow 2).deriv
    rw [hp]
  have hgd : DifferentiableAt ℝ (deriv g) 0 :=
    (hg.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hd : deriv (deriv F) 0 = deriv (deriv g) 0 + d * 2 := by
    rw [he.deriv_eq, deriv_fun_add hgd (by fun_prop)]
    simp
  rw [hd] at hn
  linarith

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
variable [NormedSpace ℝ F]

/-! A two-point Taylor bound with the derivative frozen at a third point. -/
theorem norm_sub_sub_linear_le_of_lipschitz_derivative
    (f : E → F) (D : E → E →L[ℝ] F) (hf : ∀ x, HasFDerivAt f (D x) x)
    {L : ℝ≥0} (hD : LipschitzWith L D) (x y v : E) :
    ‖f (y + v) - f y - D x v‖ ≤ L * (‖y - x‖ + ‖v‖) * ‖v‖ := by
  let z (s : ℝ) := y + s • v
  let g (s : ℝ) := f (z s) - f y - s • D x v
  have hz (s : ℝ) : HasDerivAt z v s := by
    simpa only [one_smul, id_eq, z] using! ((hasDerivAt_id s).smul_const v).const_add y
  have hg (s : ℝ) : HasDerivAt g (D (z s) v - D x v) s := by
    exact (((hf (z s)).comp_hasDerivAt s (hz s)).sub_const (f y)).sub
      (by simpa only [one_smul, id_eq] using! (hasDerivAt_id s).smul_const (D x v))
  have hb (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : ‖D (z s) v - D x v‖ ≤ L * (‖y - x‖ + ‖v‖) * ‖v‖ := by
    have hsabs : ‖s‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2.le
    have hzx : ‖z s - x‖ ≤ ‖y - x‖ + ‖v‖ := by
      rw [show z s - x = (y - x) + s • v by dsimp only [z]; abel]
      have hh : ‖s • v‖ ≤ ‖v‖ := by
        simpa only [one_mul] using
          (norm_smul_le s v).trans (mul_le_mul_of_nonneg_right hsabs (norm_nonneg v))
      linarith [norm_add_le (y - x) (s • v)]
    change ‖(D (z s) - D x) v‖ ≤ _
    exact ((D (z s) - D x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((hD.norm_sub_le _ _).trans
        (mul_le_mul_of_nonneg_left hzx L.coe_nonneg)) (norm_nonneg v))
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ ↦ (hg s).hasDerivWithinAt) hb
  simpa only [g, z, one_smul, zero_smul, add_zero, sub_self, sub_zero] using hh

/-! Quadratic Taylor approximation at a displaced base point, including
an error in the direction used in the Hessian term. -/
theorem norm_sub_quadratic_le {f : E → F} (hf : ContDiff ℝ ∞ f)
    {Q K : ℝ≥0} (hQ : LipschitzWith Q (fderiv ℝ f))
    (hK : LipschitzWith K (fderiv ℝ (fderiv ℝ f))) (w u z : E) :
    ‖f (u + z) - f u - fderiv ℝ f w z -
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) w z z‖ ≤ (Q * ‖u - w‖ + K * ‖z‖ ^ 2) * ‖z‖ := by
  let D := fderiv ℝ f
  let H := fderiv ℝ D
  let g := fun t : ℝ ↦ f (u + t • z) - f u - t • D w z - (t ^ 2 / 2) • H w z z
  have hd : ContDiff ℝ ∞ D := hf.fderiv_right (by simp)
  have he (t : ℝ) : HasDerivAt g ((D (u + t • z) - D w - H w (t • z)) z) t := by
    have hz : HasDerivAt (fun s : ℝ ↦ u + s • z) z t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const z).const_add u
    have hh := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hz).sub_const (f u)
    convert! (hh.sub ((hasDerivAt_id' t).smul_const (D w z))).sub
      ((((hasDerivAt_id' t).pow 2).div_const 2).smul_const (H w z z)) using 1
    simp only [map_smul, _root_.smul_apply, _root_.sub_apply, D]
    norm_num
  have hb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖(D (u + t • z) - D w - H w (t • z)) z‖ ≤ (Q * ‖u - w‖ + K * ‖z‖ ^ 2) * ‖z‖ := by
    have hz : ‖t • z‖ ≤ ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    have h₁ : ‖D (u + t • z) - D (w + t • z)‖ ≤ Q * ‖u - w‖ := by
      simpa only [add_sub_add_right_eq_sub] using hQ.norm_sub_le (u + t • z) (w + t • z)
    have h₂ : ‖D (w + t • z) - D w - H w (t • z)‖ ≤ K * ‖z‖ ^ 2 := by
      have hh := norm_sub_sub_linear_le_of_lipschitz_derivative D H
        (fun x ↦ (hd.differentiable (by simp) x).hasFDerivAt) hK w w (t • z)
      rw [sub_self, norm_zero, zero_add, mul_assoc, ← sq] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2)
        K.coe_nonneg)
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [show D (u + t • z) - D w - H w (t • z) = D (u + t • z) - D (w + t • z) +
      (D (w + t • z) - D w - H w (t • z)) by abel]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have ha := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ ↦ (he t).hasDerivWithinAt) hb
  simpa only [g, D, H, one_smul, zero_smul, add_zero, sub_self, sub_zero, one_pow,
    zero_pow (by decide : 2 ≠ 0), zero_div] using ha

theorem norm_half_hessian_sub_le (A : E →L[ℝ] E →L[ℝ] F) (z l : E) :
    ‖(1 / 2 : ℝ) • A z z - (1 / 2 : ℝ) • A l l‖ ≤ ‖A‖ * (‖z‖ + ‖l‖) * ‖z - l‖ := by
  rw [← smul_sub, norm_smul]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖(1 / 2 : ℝ)‖ ≤ 1))
  rw [show A z z - A l l = A z (z - l) + A (z - l) l by
    rw [map_sub, map_sub, _root_.sub_apply]; abel]
  exact (norm_add_le _ _).trans
    ((add_le_add (A.le_opNorm₂ _ _) (A.le_opNorm₂ _ _)).trans_eq (by ring))

theorem norm_reaction_residual_le {f : E → F} (hf : ContDiff ℝ ∞ f)
    {L Q K : ℝ≥0} (hL : LipschitzWith L f) (hQ : LipschitzWith Q (fderiv ℝ f))
    (hK : LipschitzWith K (fderiv ℝ (fderiv ℝ f))) (w u v z l : E) (r : F) :
    ‖f v - f u - fderiv ℝ f w z + r‖ ≤ L * ‖v - u - z‖ +
      ((Q * ‖u - w‖ + K * ‖z‖ ^ 2) * ‖z‖ + Q * (‖z‖ + ‖l‖) * ‖z - l‖ +
        ‖r + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) w l l‖) := by
  let A := fderiv ℝ (fderiv ℝ f) w
  have ha : ‖A‖ ≤ Q := norm_fderiv_le_of_lipschitz ℝ hQ
  have he : f v - f u - fderiv ℝ f w z + r = (f v - f (u + z)) +
      ((f (u + z) - f u - fderiv ℝ f w z - (1 / 2 : ℝ) • A z z) +
       ((1 / 2 : ℝ) • A z z - (1 / 2 : ℝ) • A l l) + (r + (1 / 2 : ℝ) • A l l)) := by abel
  rw [he, sub_sub v u z]
  apply (norm_add_le _ _).trans
  refine add_le_add (hL.norm_sub_le _ _) ((norm_add_le _ _).trans (add_le_add ?_ le_rfl))
  exact (norm_add_le _ _).trans (add_le_add (norm_sub_quadratic_le hf hQ hK w u z)
    ((norm_half_hessian_sub_le A z l).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (by positivity)) (norm_nonneg _))))
end

/-! Smoothness bootstrapping for a second-order equation on a real normed space. -/
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A classical solution gains all spatial derivatives from its equation.
No periodicity or finite-dimensionality is required for this implication. -/
theorem contDiff_secondOrder_solution (A : E ≃L[ℝ] E) (B C : ℝ → E →L[ℝ] E) (b v : ℝ → E)
    (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) (hb : ContDiff ℝ ∞ b)
    (hv : ContDiff ℝ 2 v)
    (he : ∀ t, A (deriv (deriv v) t) + B t (deriv v t) + C t (v t) = b t) : ContDiff ℝ ∞ v := by
  have hd : deriv (deriv v) = fun t ↦ A.symm (b t - B t (deriv v t) - C t (v t)) := by
    funext t
    apply A.injective
    rw [A.apply_symm_apply, ← he t]
    abel
  have hall : ∀ m : ℕ, ContDiff ℝ m v ∧ ContDiff ℝ m (deriv v) := by
    intro m
    induction m with
    | zero =>
        exact ⟨contDiff_zero.mpr hv.continuous,
          contDiff_zero.mpr (hv.continuous_deriv (by norm_num))⟩
    | succ m hm =>
        have hdd : ContDiff ℝ m (deriv (deriv v)) := by
          rw [hd]
          exact A.symm.toContinuousLinearMap.contDiff.comp
            (((hb.of_le (by simp)).sub ((hB.of_le (by simp)).clm_apply hm.2)).sub
              ((hC.of_le (by simp)).clm_apply hm.1))
        simp only [Nat.cast_add, Nat.cast_one]
        exact ⟨contDiff_succ_iff_deriv.mpr
            ⟨hv.differentiable (by norm_num), by simp, hm.2⟩,
          contDiff_succ_iff_deriv.mpr ⟨hv.differentiable_deriv_two, by simp, hdd⟩⟩
  exact contDiff_infty.mpr fun m ↦ (hall m).1
end

section
/-! Local projected charts from possibly dependent finite-dimensional tangent generators. -/
variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A finite-dimensional parameterization need only span the neutral space;
no injectivity or linear independence of its infinitesimal generators is needed. -/
theorem exists_chart_of_projected_tangent
    (F : P → X) (hF : ContDiff ℝ 1 F) (D : P →L[ℝ] X) (hD : HasFDerivAt F D 0)
    (Q : X →L[ℝ] X) (hQ : ∀ x, Q (Q x) = Q x)
    (hfix : ∀ x, Q x = x → x ∈ LinearMap.range D.toLinearMap) :
    ∃ γ : LinearMap.range Q.toLinearMap → P, γ 0 = 0 ∧
      ∃ δ > 0, ∃ L > 0,
        (∀ a, ‖a‖ < δ → Q (F (γ a) - F 0) = (a : X)) ∧
        (∀ a b, ‖a‖ < δ → ‖b‖ < δ →
          ‖γ a - γ b‖ ≤ L * ‖a - b‖ ∧ ‖F (γ a) - F (γ b)‖ ≤ L * ‖a - b‖) := by
  let S := LinearMap.range Q.toLinearMap
  have fixed (a : S) : Q a = (a : X) := by
    obtain ⟨x, hx⟩ := a.property
    rw [← hx]
    exact hQ x
  have sub : S ≤ LinearMap.range D.toLinearMap := fun x hx ↦ hfix x (fixed ⟨x, hx⟩)
  let : FiniteDimensional ℝ S := Submodule.finiteDimensional_of_le sub
  let : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  let Qs : X →L[ℝ] S := Q.codRestrict S (fun x ↦ ⟨x, rfl⟩)
  let R : P →L[ℝ] S := Qs.comp D
  have hR : Function.Surjective R := by
    intro a
    obtain ⟨p, hp⟩ := sub a.property
    exact ⟨p, Subtype.ext ((congrArg Q hp).trans (fixed a))⟩
  obtain ⟨j, hj⟩ := R.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hR)
  let J : S →L[ℝ] P := j.toContinuousLinearMap
  have hJ : (Qs.comp D).comp J = ContinuousLinearMap.id ℝ S := by
    apply ContinuousLinearMap.ext
    intro a
    exact LinearMap.congr_fun hj a
  let H : S → S := fun a ↦ Qs (F (J a) - F 0)
  have hH : ContDiff ℝ 1 H := Qs.contDiff.comp ((hF.comp J.contDiff).sub contDiff_const)
  have hH0 : H 0 = 0 := by simp only [H, map_zero, sub_self]
  have hHder : HasFDerivAt H (ContinuousLinearEquiv.refl ℝ S : S →L[ℝ] S) 0 := by
    have hd : HasFDerivAt F D (J 0) := by simpa only [map_zero] using hD
    have hh := Qs.hasFDerivAt.comp 0 ((hd.comp 0 J.hasFDerivAt).sub_const (F 0))
    have he : Qs.comp (D.comp J) = (ContinuousLinearEquiv.refl ℝ S : S →L[ℝ] S) := by
      simpa only [ContinuousLinearMap.comp_assoc] using! hJ
    simpa only [he] using! hh
  let I := hH.contDiffAt.localInverse hHder one_ne_zero
  have hI0 : I 0 = 0 := by
    simpa only [hH0] using hH.contDiffAt.localInverse_apply_image hHder one_ne_zero
  have hI : ContDiffAt ℝ 1 I 0 := by
    simpa only [hH0] using hH.contDiffAt.to_localInverse hHder one_ne_zero
  have hright : ∀ᶠ a in 𝓝 (0 : S), H (I a) = a := by
    simpa only [I, ContDiffAt.localInverse, hH0] using!
      (hH.contDiffAt.hasStrictFDerivAt hHder one_ne_zero).eventually_right_inverse
  let γ : S → P := fun a ↦ J (I a)
  have hγ0 : γ 0 = 0 := by simp only [γ, hI0, map_zero]
  have hγ : ContDiffAt ℝ 1 γ 0 := J.contDiff.contDiffAt.comp 0 hI
  have hV : ContDiffAt ℝ 1 (fun a ↦ F (γ a)) 0 := hF.contDiffAt.comp 0 hγ
  obtain ⟨K, s, hs, hKs⟩ := (hγ.prodMk hV).exists_lipschitzOnWith
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hright)
  refine ⟨γ, hγ0, δ, hδ, (K : ℝ) + 1, by positivity, ?_, ?_⟩
  · intro a ha
    exact congrArg Subtype.val (hδs (by simpa only [Metric.mem_ball, dist_zero_right] using ha)).2
  · intro a b ha hb
    have ha' := (hδs (by simpa only [Metric.mem_ball, dist_zero_right] using ha)).1
    have hb' := (hδs (by simpa only [Metric.mem_ball, dist_zero_right] using hb)).1
    apply max_le_iff.mp
    exact (hKs.norm_sub_le ha' hb').trans
      (mul_le_mul_of_nonneg_right (by linarith : (K : ℝ) ≤ K + 1) (norm_nonneg (a - b)))
end

/-- A common continuity radius works whenever the base point lies in a compact set.
The perturbed point need not belong to that set. -/
theorem uniform_at_compact {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {s : Set X} (hs : IsCompact s) {g : X → Y} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y, y ∈ s → dist x y < δ → dist (g x) (g y) < ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformity_basis_dist.mem_iff.mp
    (hs.uniformContinuousAt_of_continuousAt g (fun _ _ ↦ hg.continuousAt)
      (Metric.uniformity_basis_dist.mem_of_mem hε))
  refine ⟨δ, hδ, fun x y hy hxy ↦ ?_⟩
  rw [dist_comm]
  exact hd (a := (y, x)) (by simpa [dist_comm] using hxy) hy

/-! Quadratic error in the first variation between two parameters
near zero, uniformly in a compact auxiliary parameter. -/

section
open Topology
open Metric

variable {X J E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup J] [NormedSpace ℝ J]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_parametric_fderiv {F : X → J → E} (hF : ContDiff ℝ ∞ (uncurry F)) :
    ContDiff ℝ ∞ (uncurry fun x ↦ fderiv ℝ (F x)) := by
  let G := fun (y : X × J) (z : J) ↦ F y.1 z
  have hg : ContDiff ℝ ∞ (uncurry G) := hF.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact ContDiff.fderiv (f := G) hg contDiff_snd (by simp)

variable [ProperSpace J]

theorem uniform_difference_bound {F : X → J → E} (hF : ContDiff ℝ ∞ (uncurry F))
    {S : Set X} (hS : IsCompact S) (R : ℝ) :
    ∃ C ≥ 0, ∀ x ∈ S, ∀ a b : J, ‖a‖ ≤ R → ‖b‖ ≤ R → ‖F x a - F x b‖ ≤ C * ‖a - b‖ := by
  obtain ⟨C, hc⟩ := (hS.prod (isCompact_closedBall (0 : J) R)).exists_bound_of_continuousOn
    (contDiff_parametric_fderiv hF).continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx a b ha hb ↦ ?_⟩
  have hd : Differentiable ℝ (F x) :=
    (hF.comp (contDiff_const (c := x) |>.prodMk contDiff_id)).differentiable (by simp)
  exact (convex_closedBall (0 : J) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hd z) (fun z hz ↦ (hc (x, z) ⟨hx, hz⟩).trans (le_max_left _ _))
    (by simpa using hb) (by simpa using ha)

theorem uniform_quadratic_difference {F : X → J → E} (hF : ContDiff ℝ ∞ (uncurry F))
    {S : Set X} (hS : IsCompact S) :
    ∃ C ≥ 1, ∀ x ∈ S, ∀ r ≤ (1 : ℝ), ∀ a b : J, ‖a‖ ≤ r → ‖b‖ ≤ r →
      ‖F x a - F x b - fderiv ℝ (F x) 0 (a - b)‖ ≤ C * r * ‖a - b‖ := by
  obtain ⟨C, hC, hc⟩ := uniform_difference_bound (contDiff_parametric_fderiv hF) hS 1
  refine ⟨max C 1, le_max_right _ _, fun x hx r hr a b ha hb ↦ ?_⟩
  have he (z : J) (hz : z ∈ closedBall 0 r) : ‖fderiv ℝ (F x) z - fderiv ℝ (F x) 0‖ ≤ max C 1 * r := by
    rw [mem_closedBall, dist_zero_right] at hz
    have hh := hc x hx z 0 (hz.trans hr) (by simp)
    rw [sub_zero] at hh
    exact hh.trans (mul_le_mul (le_max_left _ _) hz (norm_nonneg _) (by positivity))
  have hdiff : Differentiable ℝ (F x) :=
    (hF.comp (contDiff_const (c := x) |>.prodMk contDiff_id)).differentiable (by simp)
  exact (convex_closedBall (0 : J) r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ hdiff z) he (by simpa using hb) (by simpa using ha)
end

end SpiralWave
