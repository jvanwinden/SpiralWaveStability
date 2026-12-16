/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.Linear.FarField.BlochPhaseSpeed
public import SpiralWave.Linear.FarField.PlanarPeriodicity
public import SpiralWave.General.Fourier.TestWaves

@[expose] public noncomputable section

namespace SpiralWave
open Complex Filter Function InnerProductSpace Set
open scoped ContDiff InnerProductSpace Laplacian NNReal RealInnerProductSpace Topology

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

variable {K : ℝ}

def transverse (s : ℝ) : ℝ^2 := s • EuclideanSpace.basisFun (Fin 2) ℝ 1

@[simp] theorem transverse_zero (s : ℝ) : transverse s 0 = 0 := by
  simp [transverse, EuclideanSpace.basisFun_apply]

@[simp] theorem transverse_one (s : ℝ) : transverse s 1 = s := by
  simp [transverse, EuclideanSpace.basisFun_apply]

@[simp] theorem planePhaseShift_one (K φ : ℝ) : planePhaseShift K φ 1 = 0 := by
  simp [planePhaseShift, EuclideanSpace.basisFun_apply]

def wavelengthShift (K : ℝ) := planePhaseShift K (2 * Real.pi)

structure PlaneMode (K : ℝ) (p : ℝ^2) (u : BUC (ℝ^2) (ComplexState H)) : Prop where
  longitudinal : BUC.shift (wavelengthShift K) u = carrier p (wavelengthShift K) • u
  lateral : ∀ s, BUC.shift (transverse s) u = carrier p (transverse s) • u

omit [FiniteDimensional ℝ H] in
theorem norm_shift_factor {a : ℝ^2} {l : ℂ} {u : BUC (ℝ^2) (ComplexState H)} (hu : u ≠ 0)
    (h : BUC.shift a u = l • u) : ‖l‖ = 1 := by
  have he := BUC.norm_translate a u
  change ‖BUC.shift a u‖ = _ at he
  rw [h, norm_smul] at he
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hu) (he.trans (one_mul _).symm)

theorem shiftAverage_eigen {u : BUC (ℝ^2) (ComplexState H)} (μ : ℂ)
    {A : BUC (ℝ^2) (ComplexState H) →L[ℂ] BUC (ℝ^2) (ComplexState H)}
    (hc : ∀ s v, A (BUC.shift (transverse s) v) = BUC.shift (transverse s) (A v))
    {z : ℂ} (ha : A u = z • u) :
    let v := modeAverage (fun t ↦ BUC.shift (transverse t) u) μ
    A v = z • v := by
  have ht : Continuous (fun t ↦ BUC.shift (transverse t) u) :=
    (BUC.continuous_translate u).comp (continuous_id.smul continuous_const)
  dsimp only
  rw [modeAverage_map A ht]
  simp only [hc, ha, map_smul, modeAverage_smul]

theorem exists_planeMode (hK : K ≠ 0) {u : BUC (ℝ^2) (ComplexState H)} (hu : u ≠ 0)
    {A : BUC (ℝ^2) (ComplexState H) →L[ℂ] BUC (ℝ^2) (ComplexState H)}
    (hc : ∀ s v, A (BUC.shift (transverse s) v) = BUC.shift (transverse s) (A v))
    {z l r : ℂ} (ha : A u = z • u) (hx : BUC.shift (wavelengthShift K) u = l • u)
    (hy : BUC.shift (transverse 1) u = r • u) :
    ∃ (p : ℝ^2) (v : BUC (ℝ^2) (ComplexState H)), |p 0| ≤ |K| / 2 ∧ v ≠ 0 ∧
      PlaneMode K p v ∧ A v = z • v := by
  let T (s) := BUC.shift (E := ComplexState H) (transverse s)
  have ht : Continuous (fun t ↦ T t u) :=
    (BUC.continuous_translate u).comp (continuous_id.smul continuous_const)
  have ht1 : T 1 u ≠ 0 := by
    apply norm_ne_zero_iff.mp
    exact (BUC.norm_translate _ u).trans_ne (norm_ne_zero_iff.mpr hu)
  obtain ⟨μ, hμ, hre, hv⟩ := exists_modeAverage_ne_zero ht ht1 (log r)
  have hr := norm_shift_factor hu hy
  rw [log_re, hr, Real.log_one] at hre
  rw [exp_log (norm_ne_zero_iff.mp (hr.trans_ne one_ne_zero))] at hμ
  let v := modeAverage (fun t ↦ T t u) μ
  let ξ := l.arg * K / (2 * Real.pi)
  let p : ℝ^2 := !₂[ξ, μ.im]
  have hξ : |ξ| ≤ |K| / 2 := by
    have harg := abs_le.mpr ⟨(neg_pi_lt_arg l).le, arg_le_pi l⟩
    unfold ξ
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right harg (abs_nonneg K))
      (by positivity : 0 ≤ 2 * Real.pi)).trans_eq
    field_simp
  have hl : carrier p (wavelengthShift K) = l := by
    simp only [carrier_apply, wavelengthShift, planePhaseShift_zero, planePhaseShift_one,
      mul_zero, add_zero]
    change exp (I * ↑(ξ * (2 * Real.pi / K))) = _
    rw [show ξ * (2 * Real.pi / K) = l.arg by unfold ξ; field_simp]
    rw [mul_comm]
    simpa only [norm_shift_factor hu hx, ofReal_one, one_mul] using norm_mul_exp_arg_mul_I l
  have hvy (s : ℝ) (hs : 0 ≤ s) : T s v = carrier p (transverse s) • v := by
    have hm : μ = I * μ.im := by apply Complex.ext <;> simp [hre]
    have he : carrier p (transverse s) = exp (μ * s) := by
      simp only [carrier_apply, transverse_zero, transverse_one, mul_zero, zero_add, ofReal_mul]
      rw [← mul_assoc]
      exact congrArg (fun c : ℂ ↦ exp (c * s)) hm.symm
    rw [he]
    apply modeAverage_orbit ht _ (hy.trans (by rw [hμ])) hs
    intro a b _ _
    change BUC.translate _ (BUC.translate _ u) = BUC.translate _ u
    rw [BUC.translate_add, transverse, transverse, transverse, add_smul]
  refine ⟨p, v, hξ, hv, ⟨?_, ?_⟩, shiftAverage_eigen μ hc ha⟩
  · rw [hl]
    exact shiftAverage_eigen μ (fun _ _ ↦ BUC.shift_comm _ _ _) hx
  intro s
  rcases le_total 0 s with hs | hs
  · exact hvy s hs
  have he := congrArg (BUC.shift (transverse s)) (hvy (-s) (neg_nonneg.mpr hs))
  rw [map_smul] at he
  have ht0 : transverse s + transverse (-s) = 0 := by
    rw [transverse, transverse, ← add_smul, add_neg_cancel, zero_smul]
  change BUC.translate _ (BUC.translate _ v) = _ at he
  rw [BUC.translate_add, ht0, BUC.translate_zero] at he
  conv_rhs => rw [he]
  rw [smul_smul, ← carrier_add, ht0]
  simp [carrier]
end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {K Ω : ℝ} {w : ℝ → H} {f : H → H} {D : H →ₗ[ℝ] H}
  {v : ℝ → ComplexState H}

def packet (K : ℝ) (p : ℝ^2) (β : ℝ) (v : ℝ → ComplexState H) (x : ℝ^2) :=
  carrier p x • v (K * x 0 - β)

theorem contDiff_packet (K : ℝ) (p : ℝ^2) (β : ℝ) (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 2 (packet K p β v) := by
  exact (contDiff_carrier p).smul (hv.comp (f := fun x : ℝ^2 ↦ K * x 0 - β) (by fun_prop))

theorem packet_direction (K : ℝ) (p : ℝ^2) (β : ℝ) (hv : Differentiable ℝ v) (e : ℝ^2) :
    (fun x ↦ fderiv ℝ (packet K p β v) x e) =
      packet K p β (fun θ ↦ (K * e 0) • deriv v θ + (I * ↑(⟪p, e⟫ : ℝ)) • v θ) := by
  funext x
  let L : ℝ^2 →L[ℝ] ℝ := K • EuclideanSpace.proj 0
  let B : ℝ^2 →L[ℝ] ℂ := I • (ofRealCLM.comp (innerSL ℝ p))
  have hd := (hv (L x - β)).hasDerivAt.hasFDerivAt.comp x (L.hasFDerivAt.sub_const β)
  have he := (B.hasFDerivAt.cexp.smul hd).fderiv
  change fderiv ℝ ((fun y ↦ exp (B y)) • (v ∘ fun y ↦ L y - β)) x e = _
  rw [he]
  rw [_root_.add_apply, ContinuousLinearMap.smulRight_apply]
  unfold packet
  rw [smul_add, smul_smul (carrier p x) (I * _)]
  rfl

theorem packet_second (K : ℝ) (p : ℝ^2) (β : ℝ) (hv : ContDiff ℝ 2 v) (e x : ℝ^2) :
    fderiv ℝ (fderiv ℝ (packet K p β v)) x e e =
      carrier p x •
        ((K * e 0) ^ 2 • iteratedDeriv 2 v (K * x 0 - β) +
          (2 * ↑(K * e 0) * ↑(⟪p, e⟫ : ℝ) * I) • deriv v (K * x 0 - β) -
          (⟪p, e⟫ : ℝ) ^ 2 • v (K * x 0 - β)) := by
  have hd := hv.differentiable (by norm_num)
  have hd' := (ContDiff.deriv' (n := 1) (hv.of_le (by norm_num))).differentiable one_ne_zero
  rw [← fderiv_direction_apply (contDiff_packet K p β hv), packet_direction K p β hd]
  have h := packet_direction K p β
    ((hd'.const_smul (K * e 0)).add (hd.const_smul (I * ↑(⟪p, e⟫ : ℝ)))) e
  have he := congrFun h x
  simp only [Pi.add_def, Pi.smul_def] at he
  rw [he]
  unfold packet
  congr 1
  dsimp only
  have hsum := (((hd' (K * x 0 - β)).hasDerivAt.const_smul (K * e 0)).add
    ((hd _).hasDerivAt.const_smul (I * ↑(⟪p, e⟫ : ℝ)))).deriv
  simp only [Pi.add_def, Pi.smul_def] at hsum
  rw [hsum]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [smul_add (I * _), smul_smul (I * _) (I * _), ← sq, mul_pow, I_sq]
  module

theorem laplacian_packet (K : ℝ) (p : ℝ^2) (β : ℝ) (hv : ContDiff ℝ 2 v) (x : ℝ^2) :
    Δ (packet K p β v) x = carrier p x •
      (K ^ 2 • iteratedDeriv 2 v (K * x 0 - β) +
        (2 * K * p 0 * I) • deriv v (K * x 0 - β) -
        (p 0 ^ 2 + p 1 ^ 2) • v (K * x 0 - β)) := by
  rw [← BUC.hessianTrace_fderiv, BUC.hessianTrace_apply, Fin.sum_univ_two,
    packet_second K p β hv, packet_second K p β hv]
  simp [EuclideanSpace.basisFun_apply, PiLp.inner_apply, add_smul]
  module

def blochField (K Ω : ℝ) (p : ℝ^2) (μ : ℂ) (v : ℝ → ComplexState H) (t : ℝ) (x : ℝ^2) :=
  exp (μ * t) • packet K p (Ω * t) v x

def blochResidual [FiniteDimensional ℝ H] (f : H → H) (D : H →ₗ[ℝ] H) (K Ω : ℝ) (w : ℝ → H)
    (p : ℝ^2) (μ : ℂ) (v : ℝ → ComplexState H) (θ : ℝ) : ComplexState H :=
  K ^ 2 • complexify D.toContinuousLinearMap (iteratedDeriv 2 v θ) + Ω • deriv v θ +
    complexify (fderiv ℝ f (w θ)) (v θ) +
    (2 * K * p 0 * I) • complexify D.toContinuousLinearMap (deriv v θ) -
    (p 0 ^ 2 + p 1 ^ 2) • complexify D.toContinuousLinearMap (v θ) - μ • v θ

private theorem residual_identity (D A : ComplexState H →ₗ[ℂ] ComplexState H)
    (a b c d e μ : ℂ) (v v₁ v₂ : ComplexState H) (Ω : ℝ) :
    a • b • (-Ω) • v₁ + (a * μ) • b • v =
      D (a • b • (c • v₂ + d • v₁ - e • v)) + A (a • b • v) -
        a • b • (c • D v₂ + Ω • v₁ + A v + d • D v₁ - e • D v - μ • v) := by
  simp only [map_smul, map_add, map_sub]
  module

theorem blochField_time [FiniteDimensional ℝ H] (K Ω : ℝ) (p : ℝ^2) (μ : ℂ) (hv : ContDiff ℝ 2 v)
    (t : ℝ) (x : ℝ^2) (D : H →ₗ[ℝ] H) (f : H → H) (w : ℝ → H) :
    let u := blochField K Ω p μ v
    HasDerivAt (fun s ↦ u s x)
      (complexify D.toContinuousLinearMap (Δ (u t) x) + complexify (fderiv ℝ f (w (K * x 0 - Ω * t))) (u t x) -
        blochField K Ω p μ (blochResidual f D K Ω w p μ v) t x) t := by
  have he := ((hasDerivAt_id' t).ofReal_comp.const_mul μ).cexp
  have hd := (hv.differentiable (by norm_num) (K * x 0 - Ω * t)).hasDerivAt.scomp t
    (((hasDerivAt_id' t).const_mul Ω).const_sub (K * x 0))
  have hΔ : Δ (blochField K Ω p μ v t) x =
      exp (μ * t) • Δ (packet K p (Ω * t) v) x :=
    laplacian_smul (exp (μ * t)) (contDiff_packet K p (Ω * t) hv).contDiffAt
  dsimp only
  rw [hΔ, laplacian_packet K p _ hv]
  refine (he.smul (hd.const_smul (carrier p x))).congr_deriv ?_
  simp only [blochField, packet, blochResidual, ofReal_one, mul_one, Pi.smul_apply, comp_apply]
  simpa only [Complex.coe_smul] using! residual_identity (complexify D.toContinuousLinearMap)
    (complexify (fderiv ℝ f (w (K * x 0 - Ω * t)))) (exp (μ * t)) (carrier p x)
    ↑(K ^ 2) (2 * K * p 0 * I) ↑(p 0 ^ 2 + p 1 ^ 2) μ (v (K * x 0 - Ω * t))
    (deriv v (K * x 0 - Ω * t)) (iteratedDeriv 2 v (K * x 0 - Ω * t)) Ω

def movingRate (K Ω : ℝ) (p : ℝ^2) (μ : ℂ) := μ + I * ↑(p 0 * (Ω / K))

theorem carrier_velocity (K Ω : ℝ) (p : ℝ^2) (t : ℝ) :
    carrier p (t • waveTransportVelocity K Ω) = exp (I * ↑(p 0 * (Ω / K)) * t) := by
  simp [carrier_apply, waveTransportVelocity, EuclideanSpace.basisFun_apply]
  ring_nf

theorem blochField_moving (hK : K ≠ 0) (Ω : ℝ) (p : ℝ^2) (μ : ℂ)
    (v : ℝ → ComplexState H) (t : ℝ) (x : ℝ^2) :
    blochField K Ω p μ v t (x + t • waveTransportVelocity K Ω) =
      exp (movingRate K Ω p μ * t) • packet K p 0 v x := by
  have he : K * (x + t • waveTransportVelocity K Ω) 0 - Ω * t = K * x 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, waveTransportVelocity_zero]
    field_simp
    ring
  simp only [blochField, packet, he, sub_zero, carrier_add, carrier_velocity, smul_smul,
    movingRate, add_mul, exp_add]
  congr 1
  ring

theorem packet_injective (hK : K ≠ 0) (p : ℝ^2) :
    Injective (packet (H := H) K p 0) := by
  intro u v h
  funext θ
  have he := congrFun h (planePhaseShift K θ)
  simp only [packet, planePhaseShift_zero, mul_div_cancel₀ _ hK, sub_zero] at he
  exact smul_right_injective _ (exp_ne_zero _) he

def planeCell (K : ℝ) (p : ℝ^2) (u : BUC (ℝ^2) (ComplexState H)) (θ : ℝ) :=
  (carrier p (planePhaseShift K θ))⁻¹ • u (planePhaseShift K θ)

theorem carrier_ne_zero (p x : ℝ^2) : carrier p x ≠ 0 := exp_ne_zero _

theorem PlaneMode.periodic {p : ℝ^2} {u : BUC (ℝ^2) (ComplexState H)} (h : PlaneMode K p u) :
    Periodic (planeCell K p u) (2 * Real.pi) := by
  intro θ
  have he : planePhaseShift K (θ + 2 * Real.pi) = planePhaseShift K θ + wavelengthShift K := by
    unfold wavelengthShift planePhaseShift
    rw [add_div, add_smul]
  unfold planeCell
  rw [he, carrier_add, ← BUC.shift_apply, h.longitudinal, BUC.complex_smul_apply,
    mul_inv, smul_smul, mul_assoc, inv_mul_cancel₀ (carrier_ne_zero _ _), mul_one]

theorem PlaneMode.packet_eq {p : ℝ^2} {u : BUC (ℝ^2) (ComplexState H)} (h : PlaneMode K p u)
    (hK : K ≠ 0) : packet K p 0 (planeCell K p u) = u := by
  funext x
  have he : planePhaseShift K (K * x 0) + transverse (x 1) = x := by
    ext i
    fin_cases i <;> simp [mul_div_cancel_left₀ _ hK]
  simp only [packet, sub_zero, planeCell]
  conv_lhs => arg 1; arg 2; rw [← he]
  conv_rhs => rw [← he]
  rw [← BUC.shift_apply, h.lateral, BUC.complex_smul_apply, carrier_add, smul_smul,
    mul_right_comm, mul_inv_cancel₀ (carrier_ne_zero _ _), one_mul]

theorem contDiff_planeCell (K : ℝ) (p : ℝ^2) {u : BUC (ℝ^2) (ComplexState H)}
    (hu : ContDiff ℝ 2 u) : ContDiff ℝ 2 (planeCell K p u) := by
  have hs : ContDiff ℝ 2 (planePhaseShift K) := by unfold planePhaseShift; fun_prop
  exact (((contDiff_carrier p).comp hs).inv fun _ ↦ exp_ne_zero _).smul (hu.comp hs)

namespace IsStableOutgoingWaveTrain
variable [FiniteDimensional ℝ H]

variable (h : IsStableOutgoingWaveTrain f D K Ω w) (hp : IsSmoothParabolic f D)

def moving (t : ℝ) : BUC (ℝ^2) (ComplexState H) →L[ℂ] BUC (ℝ^2) (ComplexState H) :=
  BUC.complexifyOperatorC (h.planarMovingEvolution hp t)

theorem moving_lab (t : ℝ) (u : BUC (ℝ^2) (ComplexState H)) (x : ℝ^2) :
    h.complexPlanarLaboratoryEvolution hp t 0 u (x + t • waveTransportVelocity K Ω) =
      h.moving hp t u x := by
  rw [complexPlanarLaboratoryEvolution_apply, planarLaboratoryEvolution_apply,
    planarLaboratoryEvolution_apply, zero_smul, BUC.translate_zero, BUC.translate_zero, sub_zero]
  simp only [BUC.complexOfParts_apply, BUC.translate_apply, add_assoc,
    ← add_smul, add_neg_cancel, zero_smul, add_zero]
  rfl

theorem moving_packet {p : ℝ^2} {μ : ℂ} {v : WaveCell H}
    (hv : IsBlochResolventSolution f D K Ω w (p 0) (p 1) μ v 0)
    {u : BUC (ℝ^2) (ComplexState H)} (hu : ⇑u = packet K p 0 v) {T : ℝ} (hT : 0 ≤ T) :
    h.moving hp T u = exp (movingRate K Ω p μ * T) • u := by
  let U := blochField K Ω p μ v
  let A (t : ℝ) (x : ℝ^2) := fderiv ℝ f (w (K * x 0 - Ω * t))
  have hc : ContDiff ℝ 2 (fun z : ℝ × ℝ^2 ↦ U z.1 z.2) := by
    exact (contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_fst)).cexp.smul
      (((contDiff_carrier p).comp contDiff_snd).smul (hv.smooth.comp
        (f := fun z : ℝ × ℝ^2 ↦ K * z.2 0 - Ω * z.1) (by fun_prop)))
  have hx (t : ℝ) : ContDiff ℝ 2 (U t) :=
    (contDiff_packet K p (Ω * t) hv.smooth).const_smul (exp (μ * t))
  have ht (t : ℝ) (x : ℝ^2) : HasDerivAt (fun s ↦ U s x)
      (complexify D.toContinuousLinearMap (Δ (U t) x) + complexify (A t x) (U t x)) t := by
    apply (blochField_time K Ω p μ hv.smooth t x D f w).congr_deriv
    have hz : blochResidual f D K Ω w p μ v = 0 := funext hv.equation
    rw [hz, show blochField K Ω p μ (0 : ℝ → ComplexState H) t x = 0 by simp [blochField, packet],
      sub_zero]
  have hi (x : ℝ^2) : h.complexPlanarLaboratoryEvolution hp 0 0 u x = U 0 x := by
    simp [hu, U, blochField]
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc 0 T)).exists_bound_of_continuousOn
    (f := fun t : ℝ ↦ exp (μ * t)) (by fun_prop)
  have hb (t) (ht : t ∈ Icc 0 T) (x : ℝ^2) : ‖U t x‖ ≤ C * ‖v‖ := by
    simp only [U, blochField, packet, norm_smul, norm_carrier, one_mul]
    exact mul_le_mul (hC t ht) (v.norm_apply_le _) (norm_nonneg _)
      ((norm_nonneg _).trans (hC t ht))
  have hA (t : ℝ) (x : ℝ^2) : ‖A t x‖ ≤ ‖h.realReactionCoefficient hp.smooth‖ :=
    (h.realReactionCoefficient hp.smooth).norm_apply_le _
  have hlab := h.continuous_complexPlanarLaboratoryEvolution hp 0 u
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc 0 T)).exists_bound_of_continuousOn hlab.continuousOn
  have hjoint := BUC.continuous_eval.comp ((hlab.comp continuous_fst).prodMk continuous_snd)
  have he := hp.complexified_linear_solution_eq
    (u := fun t ↦ h.complexPlanarLaboratoryEvolution hp t 0 u) (v := U) (A := A)
    (T := T) (norm_nonneg _)
    hjoint.continuousOn hc.continuous.continuousOn
    (h.contDiffOn_complexPlanarLaboratoryEvolution hp u) (hc.of_le (by norm_num)).contDiffOn
    (fun _ ht ↦ h.contDiff_two_complexPlanarLaboratoryEvolution hp ht.1 u) (fun t _ ↦ hx t)
    (fun _ ht ↦ h.hasDerivAt_complexPlanarLaboratoryEvolution_pde hp ht.1 u) (fun t _ ↦ ht t)
    hi (fun _ ht x ↦ ((h.complexPlanarLaboratoryEvolution hp _ 0 u).norm_apply_le x).trans
      (hM _ ht)) hb (fun t _ ↦ hA t)
  apply BUC.ext
  intro x
  rw [← h.moving_lab, he T ⟨hT, le_rfl⟩, BUC.complex_smul_apply, hu]
  exact blochField_moving h.wavenumber Ω p μ v T x

theorem moving_contDiff {u : BUC (ℝ^2) (ComplexState H)} : ContDiff ℝ 2 (h.moving hp 1 u) := by
  have he : ⇑(h.moving hp 1 u) = fun x ↦
      h.complexPlanarLaboratoryEvolution hp 1 0 u (x + (1 : ℝ) • waveTransportVelocity K Ω) :=
    funext fun _ ↦ (h.moving_lab _ _ _ _).symm
  rw [he]
  exact (h.contDiff_two_complexPlanarLaboratoryEvolution hp zero_lt_one u).comp
    (contDiff_id.add contDiff_const)

/-- The same computation detects a possible generalized eigenvector. The orbit
is centered at time one, where parabolic regularity supplies two derivatives. -/
theorem bloch_of_orbit {p : ℝ^2} {μ : ℂ} {u g b : BUC (ℝ^2) (ComplexState H)}
    (hg : PlaneMode K p g) (hb : PlaneMode K p b) (hb₂ : ContDiff ℝ 2 b)
    (hu : ∀ t, 0 ≤ t → h.moving hp t u = exp (movingRate K Ω p μ * t) • (g + (t - 1) • b)) :
    IsBlochResolventSolution f D K Ω w (p 0) (p 1) μ (planeCell K p g) (planeCell K p b) := by
  let v := planeCell K p g
  let a := planeCell K p b
  have hh := hu 1 zero_le_one
  simp only [sub_self, zero_smul, add_zero] at hh
  have hs : ContDiff ℝ 2 v := by
    apply contDiff_planeCell
    have hc := (h.moving_contDiff hp (u := u)).const_smul (exp (movingRate K Ω p μ * 1))⁻¹
    simp only [hh, BUC.complex_smul_apply, ofReal_one, inv_smul_smul₀ (exp_ne_zero _)] at hc
    exact hc
  let U := blochField (H := H) K Ω p μ
  let V (t : ℝ) := h.complexPlanarLaboratoryEvolution hp t 0 u
  have he (t : ℝ) (ht : 0 ≤ t) (x : ℝ^2) :
      V t x = U v t x + (t - 1) • U a t x := by
    obtain ⟨y, rfl⟩ := (Equiv.addRight (t • waveTransportVelocity K Ω)).surjective x
    unfold V U
    simp only [Equiv.coe_addRight, h.moving_lab, hu t ht, blochField_moving h.wavenumber,
      v, a, hg.packet_eq h.wavenumber, hb.packet_eq h.wavenumber, BUC.complex_smul_apply,
      BUC.add_apply, BUC.smul_apply, smul_add, smul_comm (t - 1)]
  have he1 : ⇑(V 1) = U v 1 := funext fun x ↦ by
    rw [he 1 zero_le_one, sub_self, zero_smul, add_zero]
  have hc : ContDiff ℝ 2 a := contDiff_planeCell K p hb₂
  have hres : U (blochResidual f D K Ω w p μ v) 1 = U a 1 := by
    funext x
    have h₁ := h.hasDerivAt_complexPlanarLaboratoryEvolution_pde hp zero_lt_one u x
    have h₂ := blochField_time K Ω p μ hs 1 x D f w
    have hc' := blochField_time K Ω p μ hc 1 x D f w
    have ht : HasDerivAt (fun t : ℝ ↦ (t - 1) • U a t x) (U a 1 x) 1 := by
      simpa only [sub_self, zero_smul, one_smul, zero_add] using!
        ((hasDerivAt_id' (1 : ℝ)).sub_const 1).smul hc'
    have hd := (h₂.add ht).congr_of_eventuallyEq (f₁ := fun t ↦ V t x) (by
      filter_upwards [le_mem_nhds zero_lt_one] with t ht using he t ht x)
    have hd' := h₁.unique hd
    unfold V U at he1
    rw [he1] at hd'
    linear_combination (norm := module) hd'
  have heq : blochResidual f D K Ω w p μ v = a := by
    apply packet_injective h.wavenumber p
    funext x
    have hh := congrFun hres (x + (1 : ℝ) • waveTransportVelocity K Ω)
    unfold U at hh
    rw [blochField_moving h.wavenumber, blochField_moving h.wavenumber] at hh
    exact smul_right_injective _ (exp_ne_zero _) hh
  exact ⟨hs, hg.periodic, congrFun heq⟩
end IsStableOutgoingWaveTrain
end SpiralWave
