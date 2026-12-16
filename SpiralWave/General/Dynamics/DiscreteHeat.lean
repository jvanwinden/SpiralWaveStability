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

/-! A discrete maximum estimate with a summable one-step error measured
relative to the maximum over the entire time interval. -/

section
open Topology

theorem exists_small_sum_tail {e : ℕ → ℝ} (he : Summable e)
    (hpos : ∀ k, 0 ≤ e k) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ J ≥ K, ∃ d : ℕ → ℝ, d J = 0 ∧ (∀ k ≥ J, d k ∈ Set.Icc 0 ε) ∧ ∀ k, d (k + 1) = d k + e k := by
  let S := fun k ↦ ∑ i ∈ Finset.range k, e i
  have ht : Tendsto (fun k ↦ (∑' i, e i) - S k) atTop (𝓝 0) := by
    simpa only [sub_self] using he.hasSum.tendsto_sum_nat.const_sub (∑' i, e i)
  obtain ⟨J, hJ, hJ'⟩ := ((eventually_ge_atTop K).and
    (ht.eventually (gt_mem_nhds hε))).exists
  refine ⟨J, hJ, fun k ↦ S k - S J, sub_self _, fun k hk ↦ ?_, fun k ↦ ?_⟩
  · have hl : S J ≤ S k := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hk) (fun i _ _ ↦ hpos i)
    have hu : S k ≤ ∑' i, e i := he.sum_le_tsum _ (fun i _ ↦ hpos i)
    exact ⟨sub_nonneg.mpr hl, (sub_le_sub hu le_rfl).trans hJ'.le⟩
  · dsimp only
    rw [show S (k + 1) = S k + e k from Finset.sum_range_succ _ _, add_sub_right_comm]

theorem discrete_amplitude_iteration {ι : Type*} {A : ℕ → ι → ℝ} {e d : ℕ → ℝ}
    {J N : ℕ} {B M : ℝ} (hM : 0 ≤ M) (hd : ∀ k ≥ J, 0 ≤ d k) (hJ : d J = 0)
    (he : ∀ k, d (k + 1) = d k + e k) (hinit : ∀ i, A J i ≤ B)
    (hstep : ∀ k ≥ J, k < N → ∀ b ≥ B, (∀ i, A k i ≤ b) → ∀ i, A (k + 1) i ≤ b + e k * M) :
    ∀ k ≥ J, k ≤ N → ∀ i, A k i ≤ B + d k * M := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simpa only [hJ, zero_mul, add_zero] using fun _ : J ≤ N ↦ hinit
  | succ k hk ih =>
    intro hkN i
    have hh := hstep k hk hkN _ (le_add_of_nonneg_right (mul_nonneg (hd k hk) hM))
      (ih (Nat.le_of_succ_le hkN)) i
    rwa [he, add_mul, ← add_assoc]

theorem discrete_amplitude_bound {ι : Type*} {e : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (he : Summable e) (hpos : ∀ k, 0 ≤ e k) (K : ℕ) :
    ∃ J ≥ K, ∀ L ≥ 1, ∀ E ≥ 0, ∀ M ≥ 0, ∀ N : ℕ, ∀ X : ℕ → ℝ, ∀ A : ℕ → ι → ℝ,
      (∃ k ≤ N, M ≤ X k) →
      (∀ k ≤ N, k ≤ J → X k ≤ L * E) →
      (∀ k ≤ N, ∀ i, A k i ≤ C * X k) →
      (∀ k ≥ K, k ≤ N → ∀ b ≥ C * E, (∀ i, A k i ≤ b) → X k ≤ C * b + M / 4) →
      (∀ k ≥ K, k < N → ∀ b ≥ C * E, (∀ i, A k i ≤ b) → ∀ i, A (k + 1) i ≤ b + e k * M) →
      M ≤ (L + 2 * C * (C * L)) * E := by
  obtain ⟨J, hJ, d, hd, hd', hrec⟩ := exists_small_sum_tail he hpos
    (by positivity : 0 < 1 / (4 * (1 + C))) K
  refine ⟨J, hJ, fun L hL E hE M hM N X A hmax hearly hA hX hstep ↦ ?_⟩
  obtain ⟨k, hk, hmk⟩ := hmax
  have hl := zero_le_one.trans hL
  rcases le_total k J with h | h
  · exact hmk.trans ((hearly k hk h).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hE))
  have hb : C * E ≤ C * (L * E) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hE hL) hC
  have ha := discrete_amplitude_iteration (A := A) hM (fun j hj ↦ (hd' j hj).1) hd hrec
    (fun i ↦ (hA J (h.trans hk) i).trans (mul_le_mul_of_nonneg_left
      (hearly J (h.trans hk) le_rfl) hC))
    (fun j hj hjN b hB ↦ hstep j (hJ.trans hj) hjN b (hb.trans hB))
  have hmx := hmk.trans (hX k (hJ.trans h) hk _
    (hb.trans (le_add_of_nonneg_right (mul_nonneg (hd' k h).1 hM))) (ha k h hk))
  have hdle := (le_div_iff₀ (by positivity : 0 < 4 * (1 + C))).mp (hd' k h).2
  have hcd : C * d k ≤ 1 / 4 := by linarith [(hd' k h).1]
  linarith only [hmx, mul_le_mul_of_nonneg_right hcd hM, mul_nonneg hl hE]
end

namespace DiscreteHeat
section
open Topology

/-! A five-point average and its reflected coupling along the first axis. -/

def mean (p q o a b c d : ℝ) : ℝ := (1 - 2 * p - 2 * q) * o + p * (a + b) + q * (c + d)

variable {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 2 * (p + q) ≤ 1)
include hp hq hs in
theorem mean_mono {o a b c d o' a' b' c' d' : ℝ}
    (ho : o ≤ o') (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') :
    mean p q o a b c d ≤ mean p q o' a' b' c' d' := by
  have h : 0 ≤ 1 - 2 * p - 2 * q := by linarith
  unfold mean
  gcongr

include hp hq hs in
theorem abs_mean_sub_le (o a b c d o' a' b' c' d' : ℝ) :
    |mean p q o a b c d - mean p q o' a' b' c' d'| ≤
      mean p q |o - o'| |a - b'| |b - a'| |c - c'| |d - d'| := by
  have h : 0 ≤ 1 - 2 * p - 2 * q := by linarith
  rw [show mean p q o a b c d - mean p q o' a' b' c' d' =
    mean p q (o - o') (a - b') (b - a') (c - c') (d - d') by unfold mean; ring]
  unfold mean
  repeat grw [abs_add_le]
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h, abs_of_nonneg hp, abs_of_nonneg hq]
  gcongr <;> exact abs_add_le _ _

theorem mul_mean (p q r o a b c d : ℝ) :
    r * mean p q o a b c d = mean p q (r * o) (r * a) (r * b) (r * c) (r * d) := by
  unfold mean
  ring

def step (p q h : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  mean p q (u z) (u (z + (h, 0))) (u (z - (h, 0))) (u (z + (0, h))) (u (z - (0, h)))

def gap (u : ℝ × ℝ → ℝ) (h m x y : ℝ) := |u (x, y) - u (x + 2 * m * h, y)|

include hp hq hs in
theorem step_gap_le (h m x y : ℝ) (u : ℝ × ℝ → ℝ) :
    gap (step p q h u) h m x y ≤
      mean p q (gap u h m x y)
        (gap u h (m - 1) (x + h) y) (gap u h (m + 1) (x - h) y)
        (gap u h m x (y + h)) (gap u h m x (y - h)) := by
  unfold gap step
  apply (abs_mean_sub_le hp hq hs _ _ _ _ _ _ _ _ _ _).trans_eq
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero]
  rw [show x + h + 2 * (m - 1) * h = x + 2 * m * h - h by ring,
    show x - h + 2 * (m + 1) * h = x + 2 * m * h + h by ring]

/-! A quadratic supersolution for a pair of walks reflected in one
axis. Time increases into the past. -/
def barrier (L B C e n m x y : ℝ) :=
  B * (C * (2 * L * m - m ^ 2) + x ^ 2 + y ^ 2 + n) + (L ^ 2 - n) * e

theorem mean_barrier_le {B C p q h : ℝ} (hB : 0 ≤ B)
    (hC : 1 + 2 * (p + q) * h ^ 2 ≤ 2 * p * C) (L e n m x y : ℝ) :
    let F := barrier L B C e (n + 1)
    mean p q (F m x y) (F (m - 1) (x + h) y) (F (m + 1) (x - h) y)
      (F m x (y + h)) (F m x (y - h)) + e ≤ barrier L B C e n m x y := by
  calc
    _ = barrier L B C e n m x y + B * (1 + 2 * (p + q) * h ^ 2 - 2 * p * C) := by
      dsimp only [mean, barrier]
      ring
    _ ≤ _ := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr hC))

theorem barrier_boundary {L B C e n m x y : ℝ} (hB : 0 ≤ B) (hC : 1 ≤ C) (he : 0 ≤ e)
    (hn : n ∈ Icc 0 (L ^ 2)) (hm : m ∈ Icc 0 L)
    (hb : L ^ 2 ≤ n ∨ L ≤ m ∨ L ≤ |x| ∨ L ≤ |y|) : B * L ^ 2 ≤ barrier L B C e n m x y := by
  have hL := hm.1.trans hm.2
  have h₀ : m ^ 2 ≤ 2 * L * m - m ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hm.2 hm.1]
  have h₁ := h₀.trans (le_mul_of_one_le_left ((sq_nonneg _).trans h₀) hC)
  have hc := (sq_nonneg _).trans h₁
  apply le_add_of_le_of_nonneg _ (mul_nonneg (sub_nonneg.mpr hn.2) he)
  apply mul_le_mul_of_nonneg_left _ hB
  rcases hb with hb | hb | hb | hb
  · linarith [sq_nonneg x, sq_nonneg y]
  · nlinarith [hn.1, sq_nonneg x, sq_nonneg y]
  · nlinarith [hn.1, sq_nonneg y, pow_le_pow_left₀ hL hb 2, sq_abs x]
  · nlinarith [hn.1, sq_nonneg x, pow_le_pow_left₀ hL hb 2, sq_abs y]

/-! Local oscillation estimate for a bounded approximate solution of a
five-point heat equation. -/
def cylinderRadius (L h : ℝ) := L + h + 2 * L * h

theorem mem_cylinder {h L m x y : ℝ} (hh : 0 ≤ h) (hm : m ∈ Icc 0 L)
    (hx : |x| ≤ L + h) (hy : |y| ≤ L + h) :
    ‖(x, y)‖ ≤ cylinderRadius L h ∧ ‖(x + 2 * m * h, y)‖ ≤ cylinderRadius L h := by
  have hm₀ := hm.1
  have hL := hm.1.trans hm.2
  have he : L + h ≤ cylinderRadius L h := le_add_of_nonneg_right (by positivity)
  have hz : |2 * m * h| ≤ 2 * L * h := by
    rw [abs_of_nonneg (by positivity)]
    gcongr; exact hm.2
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact ⟨max_le (hx.trans he) (hy.trans he),
    max_le ((abs_add_le _ _).trans (add_le_add hx hz)) (hy.trans he)⟩

/-- The gap of a bounded approximate solution is a subsolution of the reflected
walk. The two one-step errors add, including when the next pair coincides. -/
theorem barrier_comparison {p q h B C e : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 2 * (p + q) ≤ 1) (hh : 0 ≤ h) (hB : 0 ≤ B) (hC : 1 ≤ C) (he : 0 ≤ e)
    (hC' : 1 + 2 * (p + q) * h ^ 2 ≤ 2 * p * C)
    (L : ℕ) (u : ℕ → ℝ × ℝ → ℝ)
    (hub : ∀ n ≤ L ^ 2, ∀ z, ‖z‖ ≤ cylinderRadius L h → |u n z| ≤ B * (L : ℝ) ^ 2)
    (hstep : ∀ n < L ^ 2, ∀ z, ‖z‖ ≤ cylinderRadius L h →
      |u n z - step p q h (u (n + 1)) z| ≤ e)
    (n : ℕ) (hn : n ≤ L ^ 2) (m : ℕ) (hm : m ≤ L) (x y : ℝ)
    (hx : |x| ≤ L + h) (hy : |y| ≤ L + h) :
    gap (u n) h m x y ≤ barrier L (2 * B) C (2 * e) n m x y := by
  have hb : 0 ≤ 2 * B := by positivity
  generalize ht : L ^ 2 - n = k
  induction k using Nat.strong_induction_on generalizing n m x y with
  | ind k ih =>
    have hnR : (n : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast hn
    have hmR : (m : ℝ) ∈ Icc 0 (L : ℝ) := ⟨by positivity, by exact_mod_cast hm⟩
    obtain ⟨hz, hz'⟩ := mem_cylinder hh hmR hx hy
    by_cases hbd : L ^ 2 ≤ n ∨ L ≤ m ∨ (L : ℝ) ≤ |x| ∨ (L : ℝ) ≤ |y|
    · apply (abs_sub _ _).trans
      apply (add_le_add (hub n hn _ hz) (hub n hn _ hz')).trans
      rw [← two_mul, ← mul_assoc]
      exact barrier_boundary hb hC (by positivity) ⟨by positivity, hnR⟩ hmR (by exact_mod_cast hbd)
    push Not at hbd
    obtain ⟨hn', hm', hx', hy'⟩ := hbd
    rcases eq_or_ne m 0 with rfl | hm₀
    · simp only [gap, barrier, Nat.cast_zero, mul_zero, zero_mul, add_zero, sub_self, abs_zero,
        zero_pow (by decide : 2 ≠ 0)]
      have h := sub_nonneg.mpr hnR
      positivity
    have hm₁ := Nat.pos_of_ne_zero hm₀
    have hi (j : ℕ) (hj : j ≤ L) (z w : ℝ) (hz : |z| ≤ L + h) (hw : |w| ≤ L + h) :
        gap (u (n + 1)) h j z w ≤ barrier L (2 * B) C (2 * e) (n + 1) j z w := by
      simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one] using
        ih _ (by omega : L ^ 2 - (n + 1) < k) _ hn' j hj z w hz hw rfl
    have h₁ := hi (m - 1) (by omega) (x + h) y
      ((abs_add_le _ _).trans (add_le_add hx'.le (abs_of_nonneg hh).le)) hy
    have h₂ := hi (m + 1) hm' (x - h) y
      ((abs_sub _ _).trans (add_le_add hx'.le (abs_of_nonneg hh).le)) hy
    rw [Nat.cast_sub hm₁, Nat.cast_one] at h₁
    rw [Nat.cast_add, Nat.cast_one] at h₂
    have h₃ := hi m hm x (y + h) hx
      ((abs_add_le _ _).trans (add_le_add hy'.le (abs_of_nonneg hh).le))
    have h₄ := hi m hm x (y - h) hx
      ((abs_sub _ _).trans (add_le_add hy'.le (abs_of_nonneg hh).le))
    have hg : gap (u n) h m x y ≤ gap (step p q h (u (n + 1))) h m x y + 2 * e := by
      have hh' := hstep n hn' _ hz'
      rw [abs_sub_comm] at hh'
      unfold gap
      apply (abs_sub_le _ _ _).trans
      apply (add_le_add (hstep n hn' _ hz) ((abs_sub_le _ _ _).trans
        (add_le_add le_rfl hh'))).trans_eq
      ring
    apply hg.trans
    exact (add_le_add ((step_gap_le hp hq hs _ _ _ _ _).trans
      (mean_mono hp hq hs (hi m hm x y hx hy) h₁ h₂ h₃ h₄)) le_rfl).trans
        (mean_barrier_le hb hC' _ _ _ _ _ _)

theorem gap_le {p q h B C e : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 2 * (p + q) ≤ 1) (hh : 0 ≤ h) (hB : 0 ≤ B) (hC : 1 ≤ C) (he : 0 ≤ e)
    (hC' : 1 + 2 * (p + q) * h ^ 2 ≤ 2 * p * C)
    {L : ℕ} (hL : 0 < L) (u : ℕ → ℝ × ℝ → ℝ)
    (hub : ∀ n ≤ L ^ 2, ∀ z, ‖z‖ ≤ cylinderRadius L h → |u n z| ≤ B)
    (hstep : ∀ n < L ^ 2, ∀ z, ‖z‖ ≤ cylinderRadius L h →
      |u n z - step p q h (u (n + 1)) z| ≤ e)
    (m : ℕ) (hm : m ≤ L) :
    |u 0 (0, 0) - u 0 (2 * m * h, 0)| ≤ 4 * B * C * ((m : ℝ) / L) + (L : ℝ) ^ 2 * (2 * e) := by
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hb := barrier_comparison hp hq hs hh (by positivity : 0 ≤ B / (L : ℝ) ^ 2)
    hC he hC' L u (by rwa [div_mul_cancel₀ _ (by positivity)]) hstep
    0 (Nat.zero_le _) m hm 0 0 (by simp; positivity) (by simp; positivity)
  simp only [gap, zero_add, barrier, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, sub_zero] at hb
  apply hb.trans
  apply add_le_add_left
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_self _ (sq_nonneg _)) (zero_le_one.trans hC)) (by positivity)).trans_eq
  field_simp
  ring

/-! Bounded families satisfying discrete heat equations on growing
parabolic cylinders. No continuity of the spatial data is required. -/
def average (X Y h : ℝ) := step (X / h ^ 2) (Y / h ^ 2) h

structure ApproximateHeat {ι : Type*} (l : Filter ι) (D : ι → ℝ) (X Y H B : ℝ)
    (u : ι → ℕ → ℝ × ℝ → ℝ) : Prop where
  scale : Tendsto D l atTop
  pos_x : 0 < X
  pos_y : 0 < Y
  width : 1 ≤ H
  weights : 2 * (X + Y) ≤ H ^ 2
  nonneg : 0 ≤ B
  control : ∀ R ≥ 1, ∀ ε > 0, ∀ᶠ i in l,
    ∀ n : ℕ, (n : ℝ) ≤ (R * D i) ^ 2 → ∀ z, ‖z‖ ≤ R * D i →
      |u i n z| ≤ B ∧ ∀ h ∈ Icc H (3 * H),
      |u i n z - average X Y h (u i (n + 1)) z| ≤ ε / D i ^ 2

variable {ι : Type*} {l : Filter ι} {D : ι → ℝ} {X Y H B : ℝ} {u : ι → ℕ → ℝ × ℝ → ℝ}

theorem average_translate (X Y h : ℝ) (u : ℝ × ℝ → ℝ) (w z : ℝ × ℝ) :
    average X Y h (fun y ↦ u (w + y)) z = average X Y h u (w + z) := by
  simp only [average, step, add_assoc, add_sub_assoc]

theorem average_swap (X Y h : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    average Y X h (fun y ↦ u y.swap) z = average X Y h u z.swap := by
  rcases z with ⟨x, y⟩
  simp only [average, step, mean, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.swap_prod_mk,
    add_zero, sub_zero]
  ring

namespace ApproximateHeat
variable (hu : ApproximateHeat l D X Y H B u)
include hu

theorem translate {w : ι → ℝ × ℝ} {C : ℝ} (hC : 0 ≤ C) (hw : ∀ᶠ i in l, ‖w i‖ ≤ C * D i) :
    ApproximateHeat l D X Y H B (fun i n z ↦ u i n (w i + z)) := by
  refine ⟨hu.scale, hu.pos_x, hu.pos_y, hu.width, hu.weights, hu.nonneg, ?_⟩
  intro R hR ε hε
  filter_upwards [hu.control (C + R) (by linarith) ε hε, hw,
    hu.scale.eventually (eventually_ge_atTop 0)] with i hi hi' hd
  intro n hn z hz
  have hn' := hn.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hd) 2)
  have hz' := (norm_add_le _ _).trans ((add_le_add hi' hz).trans_eq (add_mul C R (D i)).symm)
  obtain ⟨h₁, h₂⟩ := hi n hn' _ hz'
  exact ⟨h₁, fun h hh ↦ by rw [average_translate]; exact h₂ h hh⟩

theorem swap : ApproximateHeat l D Y X H B (fun i n z ↦ u i n z.swap) := by
  refine ⟨hu.scale, hu.pos_y, hu.pos_x, hu.width, by rw [add_comm]; exact hu.weights, hu.nonneg, ?_⟩
  intro R hR ε hε
  filter_upwards [hu.control R hR ε hε] with i hi
  intro n hn z hz
  have hz' : ‖z.swap‖ ≤ R * D i := by
    rw [Prod.norm_def, max_comm] at hz
    exact hz
  obtain ⟨h₁, h₂⟩ := hi n hn _ hz'
  exact ⟨h₁, fun h hh ↦ by rw [average_swap]; exact h₂ h hh⟩

theorem exists_barrier_constant :
    ∃ C ≥ 1, ∀ h ∈ Icc H (3 * H),
      2 * (X / h ^ 2 + Y / h ^ 2) ≤ 1 ∧
      1 + 2 * (X / h ^ 2 + Y / h ^ 2) * h ^ 2 ≤ 2 * (X / h ^ 2) * C := by
  have hX := hu.pos_x
  have hY := hu.pos_y
  have hH := hu.width
  let C := (1 + 2 * (X + Y)) * (3 * H) ^ 2 / (2 * X)
  refine ⟨max 1 C, le_max_left _ _, fun h hh ↦ ?_⟩
  have hh₀ := zero_lt_one.trans_le (hH.trans hh.1)
  have hs : 2 * (X / h ^ 2 + Y / h ^ 2) = 2 * (X + Y) / h ^ 2 := by rw [← add_div, mul_div_assoc]
  rw [hs, div_mul_cancel₀ _ (by positivity)]
  constructor
  · rw [div_le_iff₀ (by positivity), one_mul]
    exact hu.weights.trans (pow_le_pow_left₀ (zero_le_one.trans hH) hh.1 2)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    rw [← mul_div_assoc 2 X (h ^ 2), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh₀.le hh.2 2) (by positivity)).trans_eq
    exact (mul_div_cancel₀ _ (by positivity : 2 * X ≠ 0)).symm
end ApproximateHeat
end

/-! A five-point average of data fitted by a quadratic. -/
theorem average_mul (X Y h b : ℝ) (u : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    average X Y h (fun z ↦ b * u z) y = b * average X Y h u y := (mul_mean _ _ _ _ _ _ _ _).symm

theorem average_estimate {X Y h : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hh : 0 < h)
    (hw : 2 * (X + Y) ≤ h ^ 2) {u : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (P : PlanarQuadratic) {d : ℝ}
    (hu' : ∀ w, ‖w‖ ≤ h → |u (y + w) - P.eval w| ≤ d) :
    |average X Y h u y - (P.value + X * P.dxx + Y * P.dyy)| ≤ d := by
  let p := X / h ^ 2
  let q := Y / h ^ 2
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hs : 2 * (p + q) ≤ 1 := by
    unfold p q
    rwa [← add_div, ← mul_div_assoc, div_le_one (sq_pos_of_pos hh)]
  have he : mean p q (P.eval 0) (P.eval (-(h, 0))) (P.eval (h, 0))
      (P.eval (0, h)) (P.eval (-(0, h))) = P.value + X * P.dxx + Y * P.dyy := by
    simp only [mean, p, q, PlanarQuadratic.eval, Prod.fst_zero, Prod.snd_zero,
      Prod.fst_neg, Prod.snd_neg]
    field_simp
    ring
  have hx : ‖(h, (0 : ℝ))‖ ≤ h := by simp [Prod.norm_def, abs_of_pos hh, hh.le]
  have hy : ‖((0 : ℝ), h)‖ ≤ h := by simp [Prod.norm_def, abs_of_pos hh, hh.le]
  rw [← he]
  apply (abs_mean_sub_le hp hq hs _ _ _ _ _ _ _ _ _ _).trans
  rw [sub_eq_add_neg y, sub_eq_add_neg y]
  have h₀ := hu' 0 (by simpa using hh.le)
  rw [add_zero] at h₀
  refine (mean_mono hp hq hs h₀ (hu' _ hx) (hu' _ (by rwa [norm_neg]))
    (hu' _ hy) (hu' _ (by rwa [norm_neg]))).trans_eq ?_
  unfold mean
  ring
end DiscreteHeat

namespace DiscreteHeat.ApproximateHeat
open Topology

variable {ι : Type*} {l : Filter ι} {D : ι → ℝ} {X Y H B : ℝ} {u : ι → ℕ → ℝ × ℝ → ℝ}
variable (hu : ApproximateHeat l D X Y H B u)

/-! Separations that are integral multiples of twice the step size. -/

section
include hu

theorem eventually_gap_le (A : ℝ) (hA : 1 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ A * D i → ∀ h ∈ Icc H (3 * H),
      |u i 0 (0, 0) - u i 0 (2 * m * h, 0)| ≤ ε := by
  obtain ⟨C, hC, hc⟩ := hu.exists_barrier_constant
  have ht : Tendsto (fun n : ℕ ↦ 4 * B * C * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul (4 * B * C)
  obtain ⟨N, hN, hN'⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  let W := (N : ℝ) * A
  have hW := one_le_mul_of_one_le_of_one_le hN₁ hA
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hH := hu.width
  let R := W * (1 + 9 * H)
  have hR : W ≤ R := le_mul_of_one_le_right hW₀.le (by linarith)
  obtain ⟨δ, hδ, he⟩ := exists_pos_mul_lt (half_pos hε) (2 * W ^ 2)
  filter_upwards [hu.control R (hW.trans hR) δ hδ, hu.scale.eventually (eventually_gt_atTop 0)]
    with i hi hd
  intro m hm hm' h hh
  let L := N * m
  have hL : 0 < L := Nat.mul_pos hN hm
  have hL₁ : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hmL : m ≤ L := Nat.le_mul_of_pos_left _ hN
  have hL' : (L : ℝ) ≤ W * D i := by
    unfold L W
    rw [Nat.cast_mul, mul_assoc]
    gcongr
  have hn (n : ℕ) (hn : n ≤ L ^ 2) : (n : ℝ) ≤ (R * D i) ^ 2 := by
    apply le_trans (by exact_mod_cast hn : (n : ℝ) ≤ (L : ℝ) ^ 2)
    exact pow_le_pow_left₀ (by positivity)
      (hL'.trans (mul_le_mul_of_nonneg_right hR hd.le)) 2
  have hh₀ := zero_lt_one.trans_le (hH.trans hh.1)
  have hr : cylinderRadius L h ≤ R * D i := by
    calc
      _ ≤ (L : ℝ) * (1 + 9 * H) := by
        unfold cylinderRadius
        nlinarith [hh.2, mul_le_mul_of_nonneg_right hh.2 (Nat.cast_nonneg (α := ℝ) L),
          mul_le_mul_of_nonneg_right hL₁ hh₀.le]
      _ ≤ W * D i * (1 + 9 * H) := mul_le_mul_of_nonneg_right hL' (by positivity)
      _ = _ := by unfold R; ring
  have hX := hu.pos_x
  have hY := hu.pos_y
  have hg := gap_le (by positivity) (by positivity) (hc h hh).1 hh₀.le hu.nonneg hC
    (by positivity : 0 ≤ δ / D i ^ 2) (hc h hh).2 hL (u i)
    (fun n hn' z hz ↦ (hi n (hn n hn') z (hz.trans hr)).1)
    (fun n hn' z hz ↦ (hi n (hn n hn'.le) z (hz.trans hr)).2 h hh) m hmL
  apply hg.trans
  rw [show (m : ℝ) / L = 1 / (N : ℝ) by
    unfold L; rw [Nat.cast_mul]; field_simp]
  apply le_trans _ (add_halves ε).le
  apply add_le_add hN'.le
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hL' 2)
    (by positivity)).trans
  field_simp
  linarith
end

/-! Liouville estimate for bounded approximate solutions. Varying the
step size compares arbitrary spatial points without any continuity
assumption at the mesh scale. -/
include hu

theorem horizontal {x : ι → ℝ} {A : ℝ} (hA : 1 ≤ A) (hx : ∀ᶠ i in l, |x i| ≤ A * D i) :
    Tendsto (fun i ↦ u i 0 (x i, 0) - u i 0 0) l (𝓝 0) := by
  let m := fun i ↦ ⌈A * D i⌉₊
  have hH := hu.width
  have hm : ∀ᶠ i in l, 0 < m i ∧ (m i : ℝ) ≤ (A + 1) * D i := by
    filter_upwards [hu.scale.eventually (eventually_ge_atTop 1)] with i hi
    have hpos : 0 < A * D i := by positivity
    exact ⟨Nat.ceil_pos.mpr hpos, (Nat.ceil_lt_add_one hpos.le).le.trans (by linarith)⟩
  have hw : ∀ᶠ i in l, ‖(x i, (0 : ℝ))‖ ≤ A * D i := by
    filter_upwards [hx] with i hi
    rwa [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs]
  have ht := hu.translate (zero_le_one.trans hA) hw
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  filter_upwards [ht.eventually_gap_le (A + 1) (by linarith) he,
    hu.eventually_gap_le (A + 1) (by linarith) he, hm, hx] with i hi hi' hmi hxi
  have hm₀ : 0 < (m i : ℝ) := Nat.cast_pos.mpr hmi.1
  let h := 2 * H - x i / (2 * m i)
  have hh : h ∈ Icc H (3 * H) := by
    have hab : |x i| ≤ (m i : ℝ) := hxi.trans (Nat.le_ceil _)
    have hdiv : |x i / (2 * m i)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * m i), div_le_iff₀ (by positivity)]
      linarith
    unfold h
    constructor <;> linarith [(abs_le.mp hdiv).1, (abs_le.mp hdiv).2]
  have h₁ := hi (m i) hmi.1 hmi.2 h hh
  have h₂ := hi' (m i) hmi.1 hmi.2 (2 * H) ⟨by linarith, by linarith⟩
  have heq : x i + 2 * m i * h = 2 * m i * (2 * H) := by
    unfold h
    rw [mul_sub, mul_div_cancel₀ _ (by positivity : 2 * (m i : ℝ) ≠ 0)]
    abel
  simp only [Prod.mk_add_mk, add_zero, heq] at h₁
  rw [abs_sub_comm] at h₂
  rw [Real.dist_eq, sub_zero]
  exact ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)).trans_lt (by linarith)

theorem spatial_difference {z : ι → ℝ × ℝ} {A : ℝ} (hA : 1 ≤ A) (hz : ∀ᶠ i in l, ‖z i‖ ≤ A * D i) :
    Tendsto (fun i ↦ u i 0 (z i) - u i 0 0) l (𝓝 0) := by
  have hx : ∀ᶠ i in l, |(z i).1| ≤ A * D i := hz.mono fun i hi ↦
    (norm_fst_le (z i)).trans hi
  have hy : ∀ᶠ i in l, |(z i).2| ≤ A * D i := hz.mono fun i hi ↦
    (norm_snd_le (z i)).trans hi
  have hw : ∀ᶠ i in l, ‖((z i).1, (0 : ℝ))‖ ≤ A * D i := by
    filter_upwards [hx] with i hi
    rwa [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs]
  have hh := hu.horizontal hA hx
  have hv := (hu.translate (zero_le_one.trans hA) hw).swap.horizontal hA hy
  have he := hv.add hh
  simpa only [Prod.swap_prod_mk, Prod.swap_zero, add_zero, Prod.mk_add_mk, zero_add,
    Prod.mk.eta, sub_add_sub_cancel] using he
end DiscreteHeat.ApproximateHeat

namespace DiscreteHeat
open Topology

/-! Quadratic approximation and a one-step equation with a source constant
in space imply the bounded heat estimate for third differences. -/

theorem average_thirdDifference (X Y h : ℝ) (u : ℝ × ℝ → ℝ) (z y : ℝ × ℝ) :
    average X Y h (thirdDifference u z) y = thirdDifference (average X Y h u) z y := by
  simp only [average, step, thirdDifference, mean, add_right_comm y (h, 0),
    add_right_comm y (0, h), sub_add_eq_add_sub]
  ring

theorem thirdDifference_error {X Y h : ℝ} (u v : ℝ × ℝ → ℝ) (z y : ℝ × ℝ) (b : ℝ)
    {ε : ℝ} (he : ∀ w, ‖w‖ ≤ 3 * ‖z‖ →
      |u (y + w) - average X Y h v (y + w) - b| ≤ ε) :
    |thirdDifference u z y - average X Y h (thirdDifference v z) y| ≤ 8 * ε := by
  have hh := abs_thirdDifference_le (u := u - average X Y h v - fun _ ↦ b) z y he
  rw [thirdDifference_sub, thirdDifference_sub, show thirdDifference (fun _ ↦ b) z y = 0 by
    unfold thirdDifference; ring, sub_zero, ← average_thirdDifference] at hh
  exact hh

structure QuadraticHeat {ι : Type*} (l : Filter ι) (D : ι → ℝ) (X Y H B : ℝ)
    (u : ι → ℕ → ℝ × ℝ → ℝ) : Prop where
  scale : Tendsto D l atTop
  pos_x : 0 < X
  pos_y : 0 < Y
  width : 1 ≤ H
  weights : 2 * (X + Y) ≤ H ^ 2
  nonneg : 0 ≤ B
  spatial : ∀ R ≥ 1, ∀ᶠ i in l,
    ∀ n : ℕ, (n : ℝ) ≤ (R * D i) ^ 2 → ∀ y, ‖y‖ ≤ R * D i →
    ∃ P : PlanarQuadratic, ∀ w,
      |u i n (y + w) - P.eval w| ≤ B * ((1 + ‖w‖) / D i) ^ (7 / 3 : ℝ)
  temporal : ∀ R ≥ 1, ∀ ε > 0, ∀ᶠ i in l,
    ∀ n : ℕ, (n : ℝ) ≤ (R * D i) ^ 2 → ∃ b : ℝ, ∀ y, ‖y‖ ≤ R * D i →
      ∀ h ∈ Icc H (3 * H),
      |u i n y - average X Y h (u i (n + 1)) y - b| ≤ ε / D i ^ 2

variable {ι : Type*} {l : Filter ι} {D : ι → ℝ} {X Y H B : ℝ} {u : ι → ℕ → ℝ × ℝ → ℝ}

theorem QuadraticHeat.third (hu : QuadraticHeat l D X Y H B u)
    {z : ι → ℝ × ℝ} {A : ℝ} (hA : 0 ≤ A) (hz : ∀ᶠ i in l, ‖z i‖ ≤ A * D i) :
    ApproximateHeat l D X Y H (8 * (B * (1 + 3 * A) ^ (7 / 3 : ℝ)))
      (fun i n ↦ thirdDifference (u i n) (z i)) := by
  have hB := hu.nonneg
  refine ⟨hu.scale, hu.pos_x, hu.pos_y, hu.width, hu.weights, by positivity, ?_⟩
  intro R hR ε hε
  have hR' : R ≤ R + 3 * A := by linarith
  filter_upwards [hu.scale.eventually (eventually_ge_atTop 1), hz, hu.spatial R hR,
    hu.temporal _ (hR.trans hR') (ε / 8) (by positivity)] with i hi hi' hsp ht
  intro n hn y hy
  obtain ⟨P, hP⟩ := hsp n hn y hy
  obtain ⟨b, hb⟩ := ht n (hn.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hR' (by positivity)) 2))
  refine ⟨abs_thirdDifference_le_of_power _ _ P hB hi hP hi', fun h hh ↦ ?_⟩
  apply le_trans (thirdDifference_error _ _ _ _ b (ε := ε / 8 / D i ^ 2) ?_) (by exact le_of_eq (by ring))
  intro w hw
  exact hb (y + w) ((norm_add_le _ _).trans (by linarith)) h hh

/-! Improvement of the spatial Taylor error on a diverging scale by
combining the bounded heat estimate with dyadic scaling. -/
variable {z : ι → ℝ × ℝ} {A : ℝ} {P : ι → PlanarQuadratic}

theorem powerBound_ray (hd : Tendsto D l atTop) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hz : ∀ᶠ i in l, ‖z i‖ ≤ A * D i)
    (hb : ∀ᶠ i in l, ∀ w,
      |u i 0 w - (P i).eval w| ≤ B * ((1 + ‖w‖) / D i) ^ (7 / 3 : ℝ)) :
    DyadicDifferences.PowerBound l (7 / 3 : ℝ)
      (fun t i ↦ (u i 0 - (P i).eval) (t • z i)) := by
  refine ⟨B * (1 + A) ^ (7 / 3 : ℝ), by positivity, fun t ht ↦ ?_⟩
  filter_upwards [hb, hz, hd.eventually (eventually_ge_atTop (1 / t))] with i hi hi' hdi
  have hd' := lt_of_lt_of_le (by positivity : 0 < 1 / t) hdi
  apply (hi (t • z i)).trans
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_assoc B, ← Real.mul_rpow (by positivity) ht.le]
  apply mul_le_mul_of_nonneg_left _ hB
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  rw [div_le_iff₀ hd']
  linarith [(div_le_iff₀ ht).mp hdi, mul_le_mul_of_nonneg_left hi' ht.le]

theorem QuadraticHeat.improvement (hu : QuadraticHeat l D X Y H B u)
    (hA : 0 ≤ A) (hz : ∀ᶠ i in l, ‖z i‖ ≤ A * D i)
    (h₀ : ∀ᶠ i in l, u i 0 0 = (P i).value)
    (hb : ∀ᶠ i in l, ∀ w,
      |u i 0 w - (P i).eval w| ≤ B * ((1 + ‖w‖) / D i) ^ (7 / 3 : ℝ)) :
    Tendsto (fun i ↦ u i 0 (z i) - (P i).eval (z i)) l (𝓝 0) := by
  refine tendsto_zero_of_third_difference (u := fun i ↦ u i 0 - (P i).eval)
    (powerBound_ray hu.scale hu.nonneg hA hz hb) (by norm_num) ?_ ?_
  · filter_upwards [h₀] with i hi
    rw [Pi.sub_apply, PlanarQuadratic.eval_zero, hi, sub_self]
  intro t ht s
  have ht' : ∀ᶠ i in l, ‖t • z i‖ ≤ (t * A) * D i := by
    filter_upwards [hz] with i hi
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left hi ht.le
  let C := 1 + ‖s‖ * (t * A)
  have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hs : ∀ᶠ i in l, ‖s • t • z i‖ ≤ C * D i := by
    filter_upwards [ht', hu.scale.eventually (eventually_ge_atTop 0)] with i hi hd
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans (by unfold C; linarith)
  have hh := (hu.third (z := fun i ↦ t • z i) (by positivity) ht').spatial_difference
    (z := fun i ↦ s • t • z i) hc hs
  simp only [thirdDifference_sub, PlanarQuadratic.thirdDifference_eval, sub_zero]
  exact hh
end DiscreteHeat

/-! A scalar comparison for a discrete step of an anisotropic phase
equation. Positive diffusion allows absorption of gradient squares by
slightly biasing two pairs of samples. -/
theorem abs_add_le_of_between_samples {a b d M : ℝ} (hd : |d| ≤ |b|)
    (h₁ : |a + b| ≤ M) (h₂ : |a - b| ≤ M) : |a + d| ≤ M := by
  rw [abs_le] at h₁ h₂ ⊢
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb, abs_le] at hd
    constructor <;> linarith
  · rw [abs_of_nonpos hb, abs_le] at hd
    constructor <;> linarith

theorem exists_quadratic_sample_step {T D : ℝ} (hT : 0 < T) (hD : 0 < D) (b : ℝ) :
    ∃ r > 0, r ^ 2 = 4 * T * D ∧ ∃ δ > 0, ∀ u v w M : ℝ, ‖v‖ ≤ δ →
      |u + v * r + w * r ^ 2 / 2| ≤ M → |u + v * (-r) + w * (-r) ^ 2 / 2| ≤ M →
      |u + 2 * T * (D * w + b * v ^ 2)| ≤ M := by
  let r := Real.sqrt (4 * T * D)
  have hr : 0 < r := by unfold r; positivity
  have he : r ^ 2 = 4 * T * D := Real.sq_sqrt (by positivity)
  obtain ⟨δ, hδ, hb'⟩ := exists_pos_mul_lt hr |2 * T * b|
  refine ⟨r, hr, he, δ, hδ, fun u v w M hv h₁ h₂ ↦ ?_⟩
  have hb : |2 * T * b * v| ≤ r := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans hb'.le
  rw [show u + 2 * T * (D * w + b * v ^ 2) =
    (u + 2 * T * D * w) + v * (2 * T * b * v) by ring]
  apply abs_add_le_of_between_samples (b := v * r)
  · rw [abs_mul, abs_mul v r, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  · rw [he] at h₁
    rwa [show u + 2 * T * D * w + v * r = u + v * r + w * (4 * T * D) / 2 by ring]
  · rw [neg_sq, he] at h₂
    rwa [show u + 2 * T * D * w - v * r = u + v * (-r) + w * (4 * T * D) / 2 by ring]

theorem exists_planar_quadratic_maximum {T Dx Dy : ℝ} (hT : 0 < T)
    (hx : 0 < Dx) (hy : 0 < Dy) (bx byy : ℝ) :
    ∃ R > 0, R ^ 2 ≤ 4 * T * (Dx + Dy) ∧ ∃ δ > 0, ∀ P : PlanarQuadratic, ‖P‖ ≤ δ → ∀ M : ℝ,
      (∀ z : ℝ × ℝ, ‖z‖ ≤ R → |P.eval z| ≤ M) →
      |P.value + T * (Dx * P.dxx + Dy * P.dyy + (bx * P.dx ^ 2 + byy * P.dy ^ 2))| ≤ M := by
  obtain ⟨r, hr, her, a, ha, h₁⟩ := exists_quadratic_sample_step hT hx bx
  obtain ⟨s, hs, hes, b, hb, h₂⟩ := exists_quadratic_sample_step hT hy byy
  refine ⟨max r s, hr.trans_le (le_max_left _ _), ?_, min a b, lt_min ha hb, fun P hP M h ↦ ?_⟩
  · rcases le_total r s with h | h
    · rw [max_eq_right h, hes, mul_add]
      exact le_add_of_nonneg_left (by positivity)
    rw [max_eq_left h, her, mul_add]
    exact le_add_of_nonneg_right (by positivity)
  have hx' (u : ℝ) (hu : |u| ≤ r) : |P.value + P.dx * u + P.dxx * u ^ 2 / 2| ≤ M := by
    have hh : ‖(u, (0 : ℝ))‖ ≤ max r s := by
      simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs]
      exact max_le_max hu hs.le
    simpa [PlanarQuadratic.eval] using h (u, 0) hh
  have hy' (u : ℝ) (hu : |u| ≤ s) : |P.value + P.dy * u + P.dyy * u ^ 2 / 2| ≤ M := by
    have hh : ‖((0 : ℝ), u)‖ ≤ max r s := by
      simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs]
      exact max_le_max hr.le hu
    simpa [PlanarQuadratic.eval] using h (0, u) hh
  have hx'' := abs_le.mp (h₁ _ _ _ _ (P.norm_dx_le.trans (hP.trans (min_le_left _ _)))
    (hx' r (abs_of_pos hr).le) (hx' (-r) (by rw [abs_neg, abs_of_pos hr])))
  have hy'' := abs_le.mp (h₂ _ _ _ _ (P.norm_dy_le.trans (hP.trans (min_le_right _ _)))
    (hy' s (abs_of_pos hs).le) (hy' (-s) (by rw [abs_neg, abs_of_pos hs])))
  rw [abs_le]
  constructor <;> linarith
end SpiralWave
