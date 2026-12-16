/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.CGL.Core.Coupling
public import SpiralWave.General.Dynamics.LinearODE

/-! # The translation mode as a first-order system

The second pair of variables subtracts a multiple of the amplitude slope
and transfers one derivative off the amplitude in the phase equation.
The bilinear transpose then has the same two diagonal coefficients.
-/

@[expose] public noncomputable section

namespace SpiralWave.CGL.Core.Translation
open LogRadius Complex

abbrev Pair := ℂ × ℂ
abbrev State := Pair × Pair

inductive Side
  | primal
  | transpose

/-- Entries in the two scalar position and two momentum equations.
The block multiplying the positions in the momentum equations has
diagonal entries U,V and off-diagonal entries R,S. -/
structure Coeff where
  H : ℝ
  d : ℝ
  e : ℝ
  u : ℝ
  v : ℝ
  U : ℂ
  V : ℂ
  R : ℂ
  S : ℂ

def Coeff.transpose (B : Coeff) : Coeff :=
  ⟨B.H, B.e, B.d, B.v, B.u, B.U, B.V, B.S, B.R⟩

def exponent (β : ℝ) : ℂ := 1 - I * β

theorem phase_potential (β : ℝ) : exponent β ^ 2 = 1 - 2 * I * β - (β : ℂ) ^ 2 := by
  unfold exponent
  ring_nf
  rw [I_sq]
  ring

def entries (side : Side) (β K r f P w : ℝ) : Coeff :=
  let h := 1 + β ^ 2
  let Y := β * w + β ^ 2 * P
  let R := β * (r ^ 2 * (1 - K ^ 2 - f ^ 2) - 2 * w ^ 2)
  let V := exponent β ^ 2 + Complex.ofReal ((β * K) ^ 2 * r ^ 2 - h * β ^ 2 * P ^ 2)
  let U := V + Complex.ofReal (2 * r ^ 2 * f ^ 2 - 4 * h * w ^ 2 - 4 * β * w * Y) + 4 * I * β
  let B : Coeff := ⟨h * P, 0, 4 * β * w, 2 * h * w, 2 * w, U, V,
    2 * I - Complex.ofReal (2 * w * Y), -(2 * h : ℝ) * (I + Complex.ofReal (R + w * Y))⟩
  match side with
  | .primal => B
  | .transpose => B.transpose

def coeff (side : Side) (β K : ℝ) (F Φ : ℝ → ℝ) (t : ℝ) : Coeff :=
  entries side β K (Real.exp t) (amp F t) (logSlope F t) (twist Φ t)

namespace Coeff
open ContinuousLinearMap

def A : State →L[ℂ] ℂ := (fst ℂ ℂ ℂ).comp (fst ℂ Pair Pair)
def C : State →L[ℂ] ℂ := (snd ℂ ℂ ℂ).comp (fst ℂ Pair Pair)
def p : State →L[ℂ] ℂ := (fst ℂ ℂ ℂ).comp (snd ℂ Pair Pair)
def s : State →L[ℂ] ℂ := (snd ℂ ℂ ℂ).comp (snd ℂ Pair Pair)

def operator (B : Coeff) (σ : ℂ) : State →L[ℂ] State :=
  let a := p + (B.H + B.d) • A
  let c := s + B.H • C + B.u • A
  let b := (B.U + σ) • A + B.R • C - (B.H + B.e) • p - B.v • s
  let d := B.S • A + (B.V + σ) • C - B.H • s
  (a.prod c).prod (b.prod d)

theorem operator_apply (B : Coeff) (σ : ℂ) (X : State) :
    B.operator σ X =
      ((X.2.1 + Complex.ofReal (B.H + B.d) * X.1.1, X.2.2 + B.H * X.1.2 + B.u * X.1.1),
      ((B.U + σ) * X.1.1 + B.R * X.1.2 - Complex.ofReal (B.H + B.e) * X.2.1 - B.v * X.2.2,
        B.S * X.1.1 + (B.V + σ) * X.1.2 - B.H * X.2.2)) := by
  rfl

end Coeff

def matrix (side : Side) (β K : ℝ) (F Φ : ℝ → ℝ) (ν : ℂ) (t : ℝ) :=
  (coeff side β K F Φ t).operator (ν * (Real.exp t : ℂ) ^ 2)

def forcing (f : ℝ → Pair) (t : ℝ) : State :=
  (0, (Real.exp t : ℂ) ^ 2 • f t)

def Solution (side : Side) (β K : ℝ) (F Φ : ℝ → ℝ) (ν : ℂ) (X : ℝ → State) (f : ℝ → Pair) : Prop :=
  ∀ t, HasDerivAt X (matrix side β K F Φ ν t (X t) + forcing f t) t

variable {β K : ℝ} {F Φ : ℝ → ℝ} {ν : ℂ} {X : ℝ → State} {f : ℝ → Pair} {side : Side}

@[local fun_prop] private theorem continuous_prod {T E : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : T → State →L[ℂ] E}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t ↦ (f t).prod (g t)) :=
  (ContinuousLinearMap.prodₗᵢ ℂ).continuous.comp (hf.prodMk hg)

theorem entries_continuous {T : Type*} [TopologicalSpace T] (side : Side)
    {b k r a p w : T → ℝ} {μ : T → ℂ}
    (hb : Continuous b) (hk : Continuous k) (hr : Continuous r) (ha : Continuous a)
    (hp : Continuous p) (hw : Continuous w) (hμ : Continuous μ) :
    Continuous (fun t ↦ (entries side (b t) (k t) (r t) (a t) (p t) (w t)).operator
      (μ t * (r t : ℂ) ^ 2)) := by
  cases side <;> simp only [entries, Coeff.operator, Coeff.transpose, exponent] <;> fun_prop

theorem matrix_continuous (h : IsRadialProfile β K F Φ) (side : Side) (ν : ℂ) :
    Continuous (matrix side β K F Φ ν) := by
  have ha : Continuous (amp F) := continuous_iff_continuousAt.mpr fun t ↦
    (h.amp_deriv t).continuousAt
  have hp : Continuous (logSlope F) := continuous_iff_continuousAt.mpr fun t ↦
    (h.slope_deriv t).continuousAt
  have hw : Continuous (twist Φ) := continuous_iff_continuousAt.mpr fun t ↦
    (h.twist_deriv t).continuousAt
  exact entries_continuous side continuous_const continuous_const Real.continuous_exp
    ha hp hw continuous_const

theorem state_deriv {v : State} {t : ℝ} (hd : HasDerivAt X v t) :
    HasDerivAt (fun s ↦ (X s).1.1) v.1.1 t ∧ HasDerivAt (fun s ↦ (X s).1.2) v.1.2 t ∧
    HasDerivAt (fun s ↦ (X s).2.1) v.2.1 t ∧ HasDerivAt (fun s ↦ (X s).2.2) v.2.2 t :=
  ⟨(Coeff.A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd,
    (Coeff.C.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd,
    (Coeff.p.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd,
    (Coeff.s.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd⟩

theorem Solution.homogeneous (m : Solution side β K F Φ ν X 0) (t : ℝ) :
    HasDerivAt X (matrix side β K F Φ ν t (X t)) t := by
  simpa only [forcing, Pi.zero_apply, smul_zero, Prod.mk_zero_zero, add_zero] using m t

theorem Solution.smul (m : Solution side β K F Φ ν X 0) (d : ℂ) :
    Solution side β K F Φ ν (d • X) 0 := by
  intro t
  simpa only [Pi.smul_apply, map_smul, forcing, Pi.zero_apply, smul_zero, Prod.mk_zero_zero,
    add_zero] using (m.homogeneous t).const_smul d

theorem Solution.sub {Y : ℝ → State} (m : Solution side β K F Φ ν X 0)
    (n : Solution side β K F Φ ν Y 0) :
    Solution side β K F Φ ν (X - Y) 0 := by
  intro t
  simpa only [Pi.sub_apply, map_sub, forcing, Pi.zero_apply, smul_zero, Prod.mk_zero_zero,
    add_zero] using (m.homogeneous t).sub (n.homogeneous t)

theorem Solution.continuous (m : Solution side β K F Φ ν X f) : Continuous X :=
  continuous_iff_continuousAt.mpr fun t ↦ (m t).continuousAt

theorem Solution.eq_flow (m : Solution side β K F Φ ν X 0) (h : IsRadialProfile β K F Φ) :
    X = LinearODE.flow (matrix_continuous h side ν) (X 0) :=
  LinearODE.unique (matrix_continuous h side ν) m.homogeneous
    (LinearODE.flow_deriv _ _) (LinearODE.flow_zero _ _).symm

theorem solution_flow (h : IsRadialProfile β K F Φ) (side : Side) (ν : ℂ) (x : State) :
    Solution side β K F Φ ν (LinearODE.flow (matrix_continuous h side ν) x) 0 :=
  fun t ↦ by
    simpa only [forcing, Pi.zero_apply, smul_zero, Prod.mk_zero_zero, add_zero] using
      LinearODE.flow_deriv (matrix_continuous h side ν) x t

end SpiralWave.CGL.Core.Translation
