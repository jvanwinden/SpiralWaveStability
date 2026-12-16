/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Calculus.QuadraticApproximation

@[expose] public noncomputable section

namespace SpiralWave
open Filter Set

/-! Propagating local bounds from a fundamental strip by an approximate period. -/
variable {V E ι : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E]
variable {l : Filter ι} {g : ι → V → E} {π : V → ℝ} {e : V} {L M : ℝ}

theorem strip_bound_of_approximate_period (hL : 0 < L) (he : ∀ x, π (x + e) = π x + L)
    (hπ : ∀ x, |π x| ≤ ‖x‖)
    (hb : ∀ R : ℝ, ∀ᶠ i in l, ∀ x : V, ‖x‖ ≤ R → |π x| ≤ L → ‖g i x‖ ≤ M)
    (hd : ∀ ε > 0, ∀ R : ℝ, ∀ᶠ i in l, ∀ x : V, ‖x‖ ≤ R → ‖g i (x + e) - g i x‖ ≤ ε)
    (R : ℝ) : ∀ᶠ i in l, ∀ x : V, ‖x‖ ≤ R → ‖g i x‖ ≤ M + 1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (R / L)
  let S := R + k * ‖e‖
  let δ := 1 / (k + 1 : ℝ)
  filter_upwards [hb S, hd δ (by unfold δ; positivity) S] with i hi hi'
  intro x hx
  have hr := (hπ x).trans hx
  have hn := (div_lt_iff₀ hL).mp hk
  apply (norm_le_of_bounded_increments hL (by unfold δ; positivity : 0 ≤ δ) he hi
    (fun y hy _ ↦ hi' y hy) k x hr (add_le_add hx le_rfl) (by linarith)).trans
  unfold δ
  rw [← mul_div_assoc, mul_one]
  exact add_le_add le_rfl ((div_le_one (by positivity)).mpr (by linarith))

section
open Topology

variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! Approximating a return on a fixed observation ball. -/

variable {ι : Type*} {l : Filter ι} {u : ι → BUC V E} {A : ℝ → BUC V E →L[ℝ] BUC V E}

/-- Each return is bounded in a stronger weight than the one controlling the data.
No uniformity in time is needed. -/
def HasExponentialLocalization (A : ℝ → BUC V E →L[ℝ] BUC V E) : Prop :=
  ∀ t ≥ 1, ∃ C ≥ 0, ∀ u : BUC V E,
    let W := BUC.scalarAction (E := E) (BUC.radialWeight (by norm_num : (0 : ℝ) ≤ 2) (0 : V))
    ‖W (A t u)‖ ≤ C * ‖W u‖

/-- Cutting off a local growth bound gives a global one with the same envelope. -/
theorem BUC.ballCutoff_bound {R : ℝ} {v : BUC V E} {g : V → ℝ}
    (hg : ∀ y, 0 ≤ g y) (hv : ∀ y, ‖y‖ ≤ R + 1 → ‖v y‖ ≤ g y) (y : V) :
    ‖BUC.ballCutoff 0 R v y‖ ≤ g y := by
  rcases le_total ‖y‖ (R + 1) with hy | hy
  · exact (BUC.norm_ballCutoff_apply_le _ _ _ _).trans (hv y hy)
  rw [BUC.ballCutoff_eq_zero 0 R _ (by rwa [dist_zero_right]), norm_zero]
  exact hg y

/-- For a fixed time, a local envelope on every ball can be imposed globally
at an arbitrarily small cost on the observation ball. -/
theorem HasExponentialLocalization.approximate (hA : HasExponentialLocalization A)
    {t : ℝ} (ht : 1 ≤ t) (hu : BUC.HasExponentialBound l u)
    {g : V → ℝ} (hg : ∀ y, 0 ≤ g y)
    (hb : ∀ S : ℝ, ∀ᶠ i in l, ∀ y : V, ‖y‖ ≤ S → ‖u i y‖ ≤ g y)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ v : BUC V E, (∀ y, ‖v y‖ ≤ g y) ∧
      ∀ x : V, ‖x‖ ≤ R → ‖A t (u i) x - A t v x‖ ≤ ε := by
  obtain ⟨C, hC, hc⟩ := hA t ht
  obtain ⟨M, _, hm⟩ := hu
  have he : Tendsto (fun S ↦ Real.exp (2 * R) * (C * (Real.exp (-S) * M))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.mul_const M).const_mul C).const_mul
      (Real.exp (2 * R))
  obtain ⟨S, hS⟩ := (he.eventually (gt_mem_nhds hε)).exists
  filter_upwards [hb (S + 1), hm] with i hi hi'
  refine ⟨BUC.ballCutoff 0 S (u i), BUC.ballCutoff_bound hg hi, fun x hx ↦ ?_⟩
  let v := u i - BUC.ballCutoff 0 S (u i)
  rw [← BUC.sub_apply, ← map_sub]
  apply (BUC.norm_apply_le_weighted (by norm_num : (0 : ℝ) ≤ 2) 0 (A t v) x).trans
  rw [dist_zero_right]
  have hv := (BUC.norm_double_weight_sub_ballCutoff (u i) S).trans
    (mul_le_mul_of_nonneg_left hi' (Real.exp_pos _).le)
  exact (mul_le_mul (Real.exp_le_exp.mpr (by gcongr : 2 * ‖x‖ ≤ 2 * R))
    ((hc v).trans (mul_le_mul_of_nonneg_left hv hC)) (norm_nonneg _) (Real.exp_pos _).le).trans hS.le

/-! Local transport estimates for data growing linearly away from a moving point. -/
def HasTransportMoment (A : ℝ → BUC V E →L[ℝ] BUC V E) (π : V → ℝ) (c : ℝ) : Prop :=
  ∃ C > 0, ∀ t ≥ 1, ∀ u : BUC V E, ∀ x : V, ∀ b ≥ 0, ∀ a ≥ 0,
    (∀ y : V, ‖u y‖ ≤ b + a * |π x - π y - c * t|) →
    ‖A t u x‖ ≤ C * (b + a * Real.sqrt t)

/-! A nonzero drift excludes an affine component from approximate fixed vectors. -/

section
variable {p : BUC V E} {s : ι → ℝ} {π : V → ℝ} {c : ℝ}

def LocallyAffineBound (l : Filter ι) (u : ι → BUC V E) (s : ι → ℝ)
    (π : V → ℝ) (p : BUC V E) (M : ℝ) : Prop :=
  ∀ R : ℝ, ∀ᶠ i in l, ∀ x : V, ‖x‖ ≤ R → ‖u i x - (s i * π x) • p x‖ ≤ M

/-- Subtract the phase at the foot of the characteristic. The remaining
linear growth is measured from that point, independently of the elapsed time. -/
theorem LocallyAffineBound.shifted {M L : ℝ} (hb : LocallyAffineBound l u s π p M)
    (hL : 0 ≤ L) (hs : ∀ᶠ i in l, |s i| ≤ L)
    (hu : BUC.HasExponentialBound l u) (a : ℝ) :
    let v := fun i ↦ u i - (s i * a) • p
    BUC.HasExponentialBound l v ∧
      ∀ R : ℝ, ∀ᶠ i in l, ∀ y : V, ‖y‖ ≤ R → ‖v i y‖ ≤ M + L * ‖p‖ * |a - π y| := by
  refine ⟨hu.sub ?_, fun R ↦ ?_⟩
  · refine ⟨L * |a| * ‖p‖, by positivity, ?_⟩
    filter_upwards [hs] with i hi
    apply (BUC.norm_radialWeight_smul_le zero_le_one 0 _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    gcongr
  · filter_upwards [hb R, hs] with i hi hsi
    intro y hy
    rw [BUC.sub_apply, BUC.smul_apply]
    apply (norm_sub_le_norm_sub_add_norm_sub _ ((s i * π y) • p y) _).trans
    apply add_le_add (hi y hy)
    rw [← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul, abs_sub_comm, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hsi (p.norm_apply_le y) (norm_nonneg _) hL)
      (abs_nonneg _)

theorem affine_coefficient_vanishes
    (htr : HasTransportMoment A π c) (hc : 0 < c) (hA : HasExponentialLocalization A)
    (x : V) (hp : p x ≠ 0) (hu : BUC.HasExponentialBound l u)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hs : ∀ᶠ i in l, |s i| ≤ L)
    (hb : LocallyAffineBound l u s π p M)
    (hret : ∃ᶠ t in atTop, A t p = p ∧ BUC.LocallyVanishes l (fun i ↦ u i - A t (u i))) :
    Tendsto s l (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := htr
  have hp0 := norm_pos_iff.mpr hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlarge : ∀ᶠ t : ℝ in atTop,
      K * (M + L * ‖p‖ * Real.sqrt t) + M + 2 < ε * (c * t) * ‖p x‖ := by
    have ht : Tendsto (fun t : ℝ ↦ (K * M + M + 2) / t +
        K * (L * ‖p‖) * (Real.sqrt t)⁻¹) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := K * M + M + 2)).div_atTop tendsto_id).add
        (Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul (K * (L * ‖p‖)))
    filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < ε * c * ‖p x‖)),
      eventually_gt_atTop 0] with t ht' ht0
    rw [← Real.sqrt_div_self, ← mul_div_assoc, ← add_div] at ht'
    linarith only [(div_lt_iff₀ ht0).mp ht']
  obtain ⟨t, ⟨hfix, ht⟩, ht1, hbig⟩ :=
    (hret.and_eventually ((eventually_ge_atTop 1).and hlarge)).exists
  have ht0 := zero_lt_one.trans_le ht1
  let a := π x - c * t
  obtain ⟨hv, hg⟩ := hb.shifted hL hs hu a
  have hlocal := hA.approximate ht1 hv (fun y ↦ by positivity) hg ‖x‖ zero_lt_one
  filter_upwards [hlocal, ht 1 zero_lt_one ‖x‖, hb ‖x‖] with i hi hi' hbi
  obtain ⟨v, henv, herr⟩ := hi
  have hvx := hbound t ht1 v x M hM (L * ‖p‖) (by positivity) (fun y ↦ by
    simpa only [a, sub_right_comm (π x) (c * t)] using henv y)
  have hh := (norm_le_norm_sub_add _ _).trans (add_le_add (herr x le_rfl) hvx)
  rw [map_sub, map_smul, hfix, BUC.sub_apply, BUC.smul_apply] at hh
  have hx := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    (show ‖u i x - A t (u i) x‖ ≤ 1 from hi' x le_rfl) hh)
  have he := (norm_sub_le _ _).trans (add_le_add hx (hbi x le_rfl))
  rw [sub_sub_sub_cancel_left, ← sub_smul, ← mul_sub, show π x - a = c * t from sub_sub_cancel _ _,
    norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hc ht0)] at he
  rw [dist_zero_right, Real.norm_eq_abs]
  exact (mul_lt_mul_iff_left₀ (mul_pos hc ht0)).mp ((mul_lt_mul_iff_left₀ hp0).mp
    (by linarith only [he, hbig]))

theorem LocallyAffineBound.locallyBoundedBy {M : ℝ} (hb : LocallyAffineBound l u s π p M)
    (hπ : ∀ x, |π x| ≤ ‖x‖) (hs : Tendsto s l (𝓝 0)) : BUC.LocallyBoundedBy l u (M + 1) := by
  intro R
  have ht : Tendsto (fun i ↦ |s i| * |R| * ‖p‖) l (𝓝 0) := by
    simpa using (hs.abs.mul_const |R|).mul_const ‖p‖
  filter_upwards [hb R, ht.eventually (gt_mem_nhds zero_lt_one)] with i hi hi'
  intro x hx
  apply (norm_le_norm_sub_add _ ((s i * π x) • p x)).trans
  apply add_le_add (hi _ hx)
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ((hπ x).trans (hx.trans (le_abs_self _))) (abs_nonneg _))
    (p.norm_apply_le x) (norm_nonneg _) (by positivity)).trans hi'.le
end

/-! Locally bounded approximate fixed vectors approach the phase direction. -/
def ApproachesLocalSpan (A : ℝ → BUC V E →L[ℝ] BUC V E) (p : BUC V E) : Prop :=
  ∀ R : ℝ, ∀ ε > 0, ∀ᶠ t in atTop, ∀ v, ∃ b : ℝ, ∀ x : V, ‖x‖ ≤ R →
    ‖A t v x - b • p x‖ ≤ ε * ‖v‖

theorem local_span_of_approximate_returns {M : ℝ} {p : BUC V E} (hM : 0 ≤ M)
    (hA : HasExponentialLocalization A) (hp : ApproachesLocalSpan A p)
    (hu : BUC.HasExponentialBound l u) (hb : BUC.LocallyBoundedBy l u M)
    (hret : ∃ᶠ t in atTop, BUC.LocallyVanishes l (fun i ↦ u i - A t (u i)))
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ b : ℝ, ∀ x : V, ‖x‖ ≤ R → ‖u i x - b • p x‖ ≤ ε := by
  obtain ⟨d, hd, he⟩ := exists_pos_mul_lt hε (2 + M)
  obtain ⟨t, ht, ht', ht1⟩ := (hret.and_eventually ((hp R d hd).and (eventually_ge_atTop 1))).exists
  filter_upwards [ht d hd R, hA.approximate ht1 hu (g := fun _ ↦ M) (fun _ ↦ hM) hb R hd]
    with i hi hlocal
  obtain ⟨v, hv, hclip⟩ := hlocal
  have hnorm := (BUC.norm_le hM).mpr hv
  obtain ⟨b, hphase⟩ := ht' v
  refine ⟨b, fun x hx ↦ ?_⟩
  have hh : ‖u i x - A t (u i) x‖ ≤ d := hi x hx
  calc
    _ ≤ ‖u i x - A t (u i) x‖ + ‖A t (u i) x - b • p x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ d + (‖A t (u i) x - A t v x‖ + ‖A t v x - b • p x‖) :=
      add_le_add hh (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ d + (d + d * M) := add_le_add le_rfl (add_le_add (hclip x hx)
      ((hphase x hx).trans (mul_le_mul_of_nonneg_left hnorm hd.le)))
    _ ≤ ε := by linarith

theorem local_phase_rigidity {M : ℝ} {p : BUC V E} (hM : 0 ≤ M)
    (hA : HasExponentialLocalization A) (hp : ApproachesLocalSpan A p)
    (hu : BUC.HasExponentialBound l u) (hb : BUC.LocallyBoundedBy l u M)
    (hret : ∃ᶠ t in atTop, BUC.LocallyVanishes l (fun i ↦ u i - A t (u i)))
    (x₀ : V) (q : E →L[ℝ] ℝ) (hq : q (p x₀) = 1) :
    BUC.LocallyVanishes l (fun i ↦ u i - q (u i x₀) • p) := by
  intro ε hε R
  obtain ⟨d, hd, he⟩ := exists_pos_mul_lt hε (1 + ‖q‖ * ‖p‖)
  filter_upwards [local_span_of_approximate_returns hM hA hp hu hb hret (max R ‖x₀‖) hd] with i hi
  obtain ⟨b, hbi⟩ := hi
  have hh := (q.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (hbi x₀ (le_max_right _ _)) (norm_nonneg q))
  rw [map_sub, map_smul, hq, smul_eq_mul, mul_one, norm_sub_rev] at hh
  intro x hx
  rw [BUC.sub_apply, BUC.smul_apply]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (b • p x) _).trans
  rw [← sub_smul, norm_smul]
  apply (add_le_add (hbi x (hx.trans (le_max_left _ _))) (mul_le_mul hh (p.norm_apply_le x)
    (norm_nonneg _) (by positivity))).trans
  linarith

/-! Local rigidity with bounded increments along a periodic phase and nonzero transport. -/
variable {p : BUC V E} {π : V → ℝ} {e : V} {L M c : ℝ}

theorem locally_affine_of_increment (hL : 0 < L) (he : ∀ x, π (x + e) = π x + L)
    (hπ : ∀ x, |π x| ≤ ‖x‖) (hper : ∀ x, p (x + e) = p x)
    (hb : ∀ R : ℝ, ∀ᶠ i in l, ∀ x : V, ‖x‖ ≤ R → |π x| ≤ L → ‖u i x‖ ≤ M)
    {s : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (hs : ∀ᶠ i in l, |s i| ≤ B)
    (hinc : BUC.LocallyVanishes l (fun i ↦ BUC.translate e (u i) - u i - s i • p)) :
    LocallyAffineBound l u (fun i ↦ s i / L) π p (M + B * ‖p‖ + 1) := by
  let g (i : ι) (x : V) := u i x - (s i / L * π x) • p x
  apply strip_bound_of_approximate_period (g := g) hL he hπ
  · intro R
    filter_upwards [hb R, hs] with i hi hsi
    intro x hx hx'
    apply (norm_sub_le _ _).trans
    apply add_le_add (hi x hx hx')
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hL]
    apply mul_le_mul _ (p.norm_apply_le x) (norm_nonneg _) hB
    exact (mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ |s i| / L)).trans
      ((div_mul_cancel₀ _ hL.ne').le.trans hsi)
  · intro ε hε R
    filter_upwards [hinc ε hε R] with i hi
    intro x hx
    have hh := hi x hx
    simp only [BUC.sub_apply, BUC.translate_apply, BUC.smul_apply] at hh
    unfold g
    rw [he, hper, mul_add, div_mul_cancel₀ _ hL.ne', add_smul]
    convert! hh using 2
    abel

theorem locally_fixed_increment (e : V) {t : ℝ}
    (hcomm : ∀ v, A t (BUC.translate e v) = BUC.translate e (A t v))
    (hret : BUC.LocallyVanishes l (fun i ↦ u i - A t (u i))) :
    BUC.LocallyVanishes l (fun i ↦ (BUC.translate e (u i) - u i) -
      A t (BUC.translate e (u i) - u i)) := by
  have he (v : BUC V E) : BUC.translate e v - v - A t (BUC.translate e v - v) =
      BUC.translate e (v - A t v) - (v - A t v) := by rw [map_sub, hcomm, map_sub]; abel
  simp only [he]
  exact (hret.translate e).sub hret

/-- Only the increments and the central strip are required to be locally bounded.
First identify the increment as a phase multiple, then use drift to eliminate it. -/
theorem phase_rigidity_of_bounded_increment
    (htr : HasTransportMoment A π c) (hπ : ∀ x, |π x| ≤ ‖x‖) (hc : 0 < c)
    (hA : HasExponentialLocalization A) (hspan : ApproachesLocalSpan A p)
    (hL : 0 < L) (he : ∀ x, π (x + e) = π x + L) (hper : ∀ x, p (x + e) = p x)
    (x₀ : V) (q : E →L[ℝ] ℝ) (hq : q (p x₀) = 1)
    (hu : BUC.HasExponentialBound l u) (hM : 0 ≤ M)
    (hb : ∀ R : ℝ, ∀ᶠ i in l, ∀ x : V, ‖x‖ ≤ R → |π x| ≤ L → ‖u i x‖ ≤ M)
    (hd : BUC.LocallyBoundedBy l (fun i ↦ BUC.translate e (u i) - u i) M)
    (hret : ∃ᶠ t in atTop, A t p = p ∧ (∀ v, A t (BUC.translate e v) = BUC.translate e (A t v)) ∧
      BUC.LocallyVanishes l (fun i ↦ u i - A t (u i))) :
    BUC.LocallyVanishes l (fun i ↦ u i - q (u i x₀) • p) := by
  let v (i : ι) := BUC.translate e (u i) - u i
  let s (i : ι) := q (v i x₀)
  have hs : ∀ᶠ i in l, |s i| ≤ ‖q‖ * M := by
    filter_upwards [hd ‖x₀‖] with i hi
    exact (q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hi x₀ le_rfl) (norm_nonneg _))
  have hi := local_phase_rigidity hM hA hspan ((hu.translate e).sub hu) hd
    (hret.mono (fun _ ht ↦ locally_fixed_increment e ht.2.1 ht.2.2)) x₀ q hq
  have ha := locally_affine_of_increment hL he hπ hper hb (by positivity) hs hi
  have hpx : p x₀ ≠ 0 := by intro hz; rw [hz, map_zero] at hq; norm_num at hq
  have hs' : ∀ᶠ i in l, |s i / L| ≤ ‖q‖ * M / L := by
    filter_upwards [hs] with i hi'
    rw [abs_div, abs_of_pos hL]
    exact div_le_div_of_nonneg_right hi' hL.le
  have ht := affine_coefficient_vanishes htr hc hA x₀ hpx hu (by positivity) (by positivity) hs' ha
    (hret.mono fun _ hh ↦ ⟨hh.1, hh.2.2⟩)
  exact local_phase_rigidity (by positivity) hA hspan hu (ha.locallyBoundedBy hπ ht)
    (hret.mono (fun _ hh ↦ hh.2.2)) x₀ q hq
end

/-! Quadratic errors in a squared weight vanish locally after division by the
size of the perturbation. -/

namespace BUC
open Topology

variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} {l : Filter ι} {u : ι → BUC V E}

theorem locallyVanishes_of_rescaled_quadratic
    {A : BUC V E →L[ℝ] BUC V E} {d : ι → ℝ} (hd : Tendsto d l (𝓝 0))
    (hp : ∀ᶠ i in l, 0 < d i) (hu : HasExponentialBound l u)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ i in l,
      ‖scalarAction (radialWeight (add_nonneg (zero_le_one : (0 : ℝ) ≤ 1) zero_le_one) 0)
        (d i • u i - A (d i • u i))‖ ≤
        C * ‖scalarAction (radialWeight zero_le_one 0) (d i • u i)‖ ^ 2) :
    LocallyVanishes l (fun i ↦ u i - A (u i)) := by
  obtain ⟨M, hM, hbound⟩ := hu
  apply locallyVanishes_of_weighted_tendsto (add_nonneg (zero_le_one : (0 : ℝ) ≤ 1) zero_le_one)
  have he : Tendsto (fun i ↦ d i * (C * M ^ 2)) l (𝓝 0) := by simpa using hd.mul_const (C * M ^ 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
  filter_upwards [hp, hb, hbound] with i hi he' hm
  rw [map_smul, ← smul_sub (d i) (u i) (A (u i)), map_smul, norm_smul, map_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos hi] at he'
  apply le_of_mul_le_mul_left _ hi
  apply he'.trans
  calc
    _ ≤ C * (d i * M) ^ 2 := by gcongr
    _ = _ := by ring
end BUC
end SpiralWave
