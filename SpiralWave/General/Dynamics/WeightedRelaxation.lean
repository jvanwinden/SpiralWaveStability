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
open scoped Topology

/-- The flow at multiples of a time step is the iterated return map. -/
theorem flow_nat_mul {X : Type*} (Φ : ℝ → X → X) (h0 : ∀ u, Φ 0 u = u)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ u, Φ (s + t) u = Φ t (Φ s u))
    {T : ℝ} (hT : 0 ≤ T) (j : ℕ) (u : X) : Φ (j * T) u = (Φ T)^[j] u := by
  induction j with
  | zero => simpa only [Nat.cast_zero, zero_mul, iterate_zero_apply] using h0 u
  | succ j ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        hadd _ _ (mul_nonneg (Nat.cast_nonneg _) hT) hT, ih, iterate_succ_apply']

variable {X S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup S]
variable [NormedSpace ℝ S]

/-! Extending conditional weighted relaxation from returns to every time in a finite interval. -/
theorem half_pow_le_double_exp {T t : ℝ} (hT : 0 < T) {j : ℕ} (ht : t < ((j : ℝ) + 1) * T) :
    (1 / 2 : ℝ) ^ j ≤ 2 * Real.exp (-(Real.log 2 / T) * t) := by
  have h2 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  rw [h2, ← Real.exp_natCast_mul]
  have he : (2 : ℝ) * Real.exp (-(Real.log 2 / T) * t) =
      Real.exp (Real.log 2 + -(Real.log 2 / T) * t) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [he, Real.exp_le_exp]
  have hh := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hT).mpr ht).le
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  rw [neg_mul, div_mul_eq_mul_div]
  rw [← mul_div_assoc] at hh
  linarith

omit [NormedSpace ℝ S] in
theorem weighted_flow_relaxation (Φ : ℝ → X → X) (W : X →L[ℝ] X) (V : S → X)
    (a : X) {T B M δ d : ℝ} (hT : 0 < T) (hB : 0 < B) (hM : 0 ≤ M)
    (h0 : ∀ u, Φ 0 u = u)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ u, Φ (s + t) u = Φ t (Φ s u))
    (hfix : Φ T a = a) (hV : ∀ b, Φ T (V b) = V b)
    (hshort : ∀ s ∈ Icc 0 T, ∀ x y, ‖W (Φ s x - Φ s y)‖ ≤ M * ‖W (x - y)‖)
    (hiter : ∀ u, ∀ N : ℕ, (∀ j ≤ N, ‖(Φ T)^[j] u - a‖ ≤ δ) →
      ∃ b, ‖b‖ < d ∧ ‖b‖ ≤ B * ‖u - a‖ ∧
        ∀ j ≤ N, ‖W ((Φ T)^[j] u - V b)‖ ≤ B * (1 / 2 : ℝ) ^ j * ‖u - a‖) :
    ∃ C > 0, ∃ κ > 0, ∀ u, ∀ H ≥ 0, (∀ t ∈ Icc 0 H, ‖Φ t u - Φ t a‖ ≤ δ) →
      ∃ b, ‖b‖ < d ∧ ‖b‖ ≤ C * ‖u - a‖ ∧
        ∀ t ∈ Icc 0 H, ‖W (Φ t u - Φ t (V b))‖ ≤ C * Real.exp (-κ * t) * ‖u - a‖ := by
  let C := max B (2 * M * B)
  have hk := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨C, hB.trans_le (le_max_left _ _), Real.log 2 / T, div_pos hk hT, fun u H hH hu ↦ ?_⟩
  let N := ⌊H / T⌋₊
  have hr (j : ℕ) (hj : j ≤ N) : ‖(Φ T)^[j] u - a‖ ≤ δ := by
    have hh := hu (j * T) ⟨by positivity, (le_div_iff₀ hT).mp
      ((Nat.cast_le.mpr hj).trans (Nat.floor_le (div_nonneg hH hT.le)))⟩
    rwa [flow_nat_mul Φ h0 hadd hT.le, flow_nat_mul Φ h0 hadd hT.le, iterate_fixed hfix] at hh
  obtain ⟨b, hb, hbound, hdec⟩ := hiter u N hr
  refine ⟨b, hb, hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    fun t ht ↦ ?_⟩
  let j := ⌊t / T⌋₊
  have hj : (j : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht.1 hT.le))
  have hj' : t < ((j : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
  have hjN : j ≤ N := Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hT.le)
  let s := t - (j : ℝ) * T
  have hs : s ∈ Icc 0 T := ⟨sub_nonneg.mpr hj, by dsimp only [s]; linarith⟩
  have he (v : X) : Φ t v = Φ s ((Φ T)^[j] v) := by
    rw [← show (j : ℝ) * T + s = t from add_sub_cancel _ _,
      hadd _ _ (by positivity) hs.1, flow_nat_mul Φ h0 hadd hT.le]
  rw [he u, he (V b), iterate_fixed (hV b)]
  apply (hshort _ hs _ _).trans
  apply (mul_le_mul_of_nonneg_left (hdec j hjN) hM).trans
  calc
    _ ≤ M * (B * (2 * Real.exp (-(Real.log 2 / T) * t)) * ‖u - a‖) := by
      gcongr
      exact half_pow_le_double_exp hT hj'
    _ = 2 * M * B * Real.exp (-(Real.log 2 / T) * t) * ‖u - a‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (norm_nonneg _)

/-! Continuation of an a priori estimate on a closed interval. -/

/-- A bound strictly below the threshold precludes a first hitting time. -/
theorem bound_of_first_exit {e : ℝ → ℝ} {M δ : ℝ} (he : Continuous e) (h0 : e 0 < δ) (hM : M < δ)
    (hb : ∀ t ≥ 0, (∀ s ∈ Icc 0 t, e s ≤ δ) → e t ≤ M) : ∀ t ≥ 0, e t ≤ M := by
  intro t ht
  apply hb t ht
  have hc : IsClosed {s | e s ≤ δ} := isClosed_le he continuous_const
  refine (hc.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0.le ?_
  intro r hr hpre
  have hlt := (hb r hr.1 (fun _ hs ↦ hpre hs)).trans_lt hM
  exact nhdsWithin_le_nhds (he.continuousAt.eventually (ge_mem_nhds hlt))

/-! A sufficiently high power contracts the stable part of a neutral decomposition. -/
theorem exists_weighted_stable_return_power (A P W : X →L[ℝ] X) {C r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ j : ℕ, ∀ u, ‖W ((A ^ j * (1 - P)) u)‖ ≤ C * r ^ j * ‖W u‖) :
    ∃ j : ℕ, 0 < j ∧ ∀ u, P u = 0 → ‖W ((A ^ j) u)‖ ≤ (1 / 4 : ℝ) * ‖W u‖ := by
  open Filter Topology in
    have ht : Tendsto (fun j : ℕ ↦ C * r ^ j) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2)
  obtain ⟨j, hj, hj'⟩ := ((Filter.eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  refine ⟨j, hj, fun u hu ↦ ?_⟩
  have he : (A ^ j * (1 - P)) u = (A ^ j) u := by
    change (A ^ j) (u - P u) = _
    rw [hu, sub_zero]
  rw [← he]
  exact (hb j u).trans (mul_le_mul_of_nonneg_right hj'.le (norm_nonneg _))

/-- The neutral displacement and the new weighted residual are paid for
by at most half the old weighted residual. -/
theorem weighted_modulation_step (F : X → X) (A W : X →L[ℝ] X)
    (Q : X →L[ℝ] S) (a u v w : X) {M L : ℝ} (hL : 0 ≤ L)
    (hW : ∀ x, ‖W x‖ ≤ ‖x‖) (hQ : ∀ x, ‖Q x‖ ≤ M * ‖W x‖)
    (hQA : ∀ x, Q (A x) = Q x)
    (hA : ∀ x, Q x = 0 → ‖W (A x)‖ ≤ 1 / 4 * ‖W x‖)
    (hv : Q (v - a) = Q (u - a)) (hF : F v = v)
    (hchart : ‖w - v‖ ≤ L * ‖Q (F u - a) - Q (u - a)‖)
    (he : (1 + (1 + L) * M) * ‖W (F u - F v - A (u - v))‖ ≤ 1 / 4 * ‖W (u - v)‖) :
    ‖Q (F u - a) - Q (u - a)‖ + ‖W (F u - w)‖ ≤ 1 / 2 * ‖W (u - v)‖ := by
  let e := F u - F v - A (u - v)
  have hzero : Q (u - v) = 0 := by
    rw [← sub_sub_sub_cancel_right u v a, map_sub, hv, sub_self]
  have hinc : Q (F u - a) - Q (u - a) = Q e := by
    unfold e
    rw [map_sub Q (F u - F v), hQA, hzero, sub_zero, hF, ← hv,
      ← map_sub, sub_sub_sub_cancel_right]
  have hres : ‖W (F u - w)‖ ≤ 1 / 4 * ‖W (u - v)‖ + ‖W e‖ + L * ‖Q e‖ := by
    have hid : F u - w = A (u - v) + e - (w - v) := by dsimp only [e]; rw [hF]; abel
    rw [hinc] at hchart
    rw [hid, map_sub, map_add]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hA _ hzero) le_rfl)) ((hW _).trans hchart))
  rw [hinc]
  change (1 + (1 + L) * M) * ‖W e‖ ≤ _ at he
  have hb := mul_le_mul_of_nonneg_left (hQ e) (show 0 ≤ 1 + L by positivity)
  linarith

/-! Freezing the coordinate at the last return time of a finite trajectory. -/
omit [NormedSpace ℝ S] in
theorem terminal_coordinate_bound (c : ℕ → S) (r : ℕ → ℝ) (N : ℕ)
    (hr : ∀ j, 0 ≤ r j) (hstep : ∀ j < N, ‖c (j + 1) - c j‖ + r (j + 1) ≤ 1 / 2 * r j)
    (j : ℕ) (hj : j ≤ N) : ‖c N - c j‖ ≤ r j ∧ r j ≤ (1 / 2 : ℝ) ^ j * r 0 := by
  have hsum (k : ℕ) (hjk : j ≤ k) (hk : k ≤ N) : ‖c k - c j‖ + r k ≤ r j := by
    induction k, hjk using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      have hh := norm_add_le (c (k + 1) - c k) (c k - c j)
      rw [sub_add_sub_cancel] at hh
      linarith [ih (by omega), hstep k hk, hr k]
  refine ⟨by linarith [hsum N hj le_rfl, hr N], ?_⟩
  clear hsum
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((hstep j hj).trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)))

/-! Conditional relaxation to a single chart member over a finite sequence of returns. -/
theorem exists_weighted_chart_relaxation (F : X → X) (A W : X →L[ℝ] X)
    (Q : X →L[ℝ] S) (V : S → X) (a : X) {M L C d : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hC : 0 ≤ C) (hd : 0 < d)
    (hW : ∀ x, ‖W x‖ ≤ ‖x‖) (hQ : ∀ x, ‖Q x‖ ≤ M * ‖W x‖)
    (hQA : ∀ x, Q (A x) = Q x)
    (hA : ∀ x, Q x = 0 → ‖W (A x)‖ ≤ 1 / 4 * ‖W x‖)
    (hV0 : V 0 = a) (hVQ : ∀ b, ‖b‖ < d → Q (V b - a) = b)
    (hVF : ∀ b, F (V b) = V b)
    (hLip : ∀ b c, ‖b‖ < d → ‖c‖ < d → ‖V b - V c‖ ≤ L * ‖b - c‖)
    (hrem : ∀ u v, ‖W (F u - F v - A (u - v))‖ ≤
      C * (‖v - a‖ + ‖u - v‖) * ‖W (u - v)‖) :
    ∃ B > 0, ∃ δ > 0, ∀ u, ∀ N : ℕ, (∀ j ≤ N, ‖F^[j] u - a‖ ≤ δ) →
      ∃ b, ‖b‖ < d ∧ ‖b‖ ≤ B * ‖u - a‖ ∧
        ∀ j ≤ N, ‖W (F^[j] u - V b)‖ ≤ B * (1 / 2 : ℝ) ^ j * ‖u - a‖ := by
  let K := 1 + L * M
  let D := 1 + (1 + L) * M
  obtain ⟨ρ, hρ, hsmall⟩ := exists_pos_mul_lt hd M
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1 / 4) (D * C * (L * M + K))
  let B := max (M + K) ((1 + L) * K)
  refine ⟨B, by unfold B K; positivity, min ρ δ, lt_min hρ hδ, fun u N hu ↦ ?_⟩
  let x (j : ℕ) := F^[j] u
  let c (j : ℕ) := Q (x j - a)
  let r (j : ℕ) := ‖W (x j - V (c j))‖
  have hc (j : ℕ) : ‖c j‖ ≤ M * ‖x j - a‖ :=
    (hQ _).trans (mul_le_mul_of_nonneg_left (hW _) hM)
  have hball (j : ℕ) (hj : j ≤ N) : ‖c j‖ < d :=
    (hc j).trans_lt ((mul_le_mul_of_nonneg_left (le_min_iff.mp (hu j hj)).1 hM).trans_lt hsmall)
  have hchart (j : ℕ) (hj : j ≤ N) : ‖V (c j) - a‖ ≤ L * M * ‖x j - a‖ := by
    have hh := hLip (c j) 0 (hball j hj) (by simpa using hd)
    rw [hV0, sub_zero] at hh
    rw [mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left (hc j) hL)
  have hdist (j : ℕ) (hj : j ≤ N) : ‖x j - V (c j)‖ ≤ K * ‖x j - a‖ := by
    unfold K
    rw [norm_sub_rev, one_add_mul, add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ a _).trans
      (add_le_add (hchart j hj) (norm_sub_rev _ _).le)
  -- The small neighborhood makes the nonlinear remainder absorbable at every return.
  have hstep (j : ℕ) (hj : j < N) : ‖c (j + 1) - c j‖ + r (j + 1) ≤ 1 / 2 * r j := by
    have hl := hLip _ _ (hball _ hj) (hball _ hj.le)
    simp only [c, x, r, iterate_succ_apply'] at hl ⊢
    apply weighted_modulation_step F A W Q a (x j) (V (c j)) _ hL hW hQ hQA hA
      (hVQ _ (hball j hj.le)) (hVF _) hl
    have hb := add_le_add (hchart j hj.le) (hdist j hj.le)
    rw [← add_mul] at hb
    have hK : 0 ≤ K := by unfold K; positivity
    have he := hb.trans (mul_le_mul_of_nonneg_left (le_min_iff.mp (hu j hj.le)).2 (by positivity))
    apply (mul_le_mul_of_nonneg_left (hrem (x j) (V (c j))) (by positivity)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hC) (by positivity)).trans
    simpa only [D, mul_assoc] using hδ'.le
  -- Freeze the chart at the terminal coordinate.
  have htail := terminal_coordinate_bound c r N (fun _ ↦ norm_nonneg _) hstep
  have hr : r 0 ≤ K * ‖u - a‖ := (hW _).trans (hdist 0 (Nat.zero_le _))
  refine ⟨c N, hball N le_rfl, ?_, fun j hj ↦ ?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    rw [add_mul, add_comm]
    exact (norm_le_norm_sub_add _ (c 0)).trans
      (add_le_add ((htail 0 (Nat.zero_le _)).1.trans hr) (hc 0))
  · obtain ⟨hs, hj'⟩ := htail j hj
    have hl := ((hW _).trans (hLip _ _ (hball N le_rfl) (hball j hj))).trans
      (mul_le_mul_of_nonneg_left hs hL)
    have hh := norm_sub_le (W (x j - V (c j))) (W (V (c N) - V (c j)))
    rw [← map_sub, sub_sub_sub_cancel_right] at hh
    apply (hh.trans (add_le_add le_rfl hl)).trans
    change r j + L * r j ≤ _
    rw [← one_add_mul]
    apply (mul_le_mul_of_nonneg_left (hj'.trans (mul_le_mul_of_nonneg_left hr (by positivity)))
      (by positivity)).trans
    rw [mul_left_comm ((1 / 2 : ℝ) ^ j), ← mul_assoc, ← mul_assoc]
    gcongr
    exact le_max_right _ _
end SpiralWave
