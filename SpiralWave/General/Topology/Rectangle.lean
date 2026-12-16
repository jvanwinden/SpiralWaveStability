/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import Mathlib

/-! # The two-dimensional intermediate value theorem and separation on a rectangle -/

public section

namespace SpiralWave
open Set Complex Metric
open scoped Real

variable {a b c d : ℝ}

/-- The strict two-dimensional Poincaré–Miranda theorem. A nonvanishing
complex function would have a continuous argument on the rectangle.
The sign conditions force incompatible values at the upper right corner. -/
theorem rectangle_zero (hab : a ≤ b) (hcd : c ≤ d) {f : ℝ × ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d))
    (hl : ∀ y ∈ Icc c d, (f (a, y)).re < 0) (hr : ∀ y ∈ Icc c d, 0 < (f (b, y)).re)
    (hb : ∀ x ∈ Icc a b, (f (x, c)).im < 0) (ht : ∀ x ∈ Icc a b, 0 < (f (x, d)).im) :
    ∃ z ∈ Icc a b ×ˢ Icc c d, f z = 0 := by
  by_contra! hn
  let S := Icc a b ×ˢ Icc c d
  have ha := left_mem_Icc.mpr hab
  have hb' := right_mem_Icc.mpr hab
  have hc := left_mem_Icc.mpr hcd
  have hd := right_mem_Icc.mpr hcd
  let z : S := ⟨(b, c), hb', hc⟩
  have hS : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  have := hS.contractibleSpace ⟨z, z.property⟩
  have := hS.locallyPathConnectedSpace
  let F : C(S, ℂ) := ⟨S.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g, ⟨h₀, hg⟩, _⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := z) (exp_log (hn _ z.property)) (fun x ↦ hn _ x.property)
  let θ (p : ℝ × ℝ) := if hp : p ∈ S then (g ⟨p, hp⟩).im else 0
  have hθ : ContinuousOn θ S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : S.domRestrict θ = fun x ↦ (g x).im := by
      funext x
      simp [θ, domRestrict, x.property]
    rw [he]
    exact continuous_im.comp g.continuous
  have hcos (p : ℝ × ℝ) (hp : p ∈ S) :
      (f p).re = Real.exp (g ⟨p, hp⟩).re * Real.cos (θ p) := by
    have := congrFun hg ⟨p, hp⟩
    change exp (g ⟨p, hp⟩) = f p at this
    rw [← this, exp_re]
    simp [θ, hp]
  have hsin (p : ℝ × ℝ) (hp : p ∈ S) :
      (f p).im = Real.exp (g ⟨p, hp⟩).re * Real.sin (θ p) := by
    have := congrFun hg ⟨p, hp⟩
    change exp (g ⟨p, hp⟩) = f p at this
    rw [← this, exp_im]
    simp [θ, hp]
  have horizontal (y : ℝ) (hy : y ∈ Icc c d) : ContinuousOn (fun x ↦ θ (x, y)) (Icc a b) :=
    hθ.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx ↦ ⟨hx, hy⟩)
  have vertical (x : ℝ) (hx : x ∈ Icc a b) : ContinuousOn (fun y ↦ θ (x, y)) (Icc c d) :=
    hθ.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy ↦ ⟨hx, hy⟩)
  have hstart : θ (b, c) = (f (b, c)).arg := by
    rw [show θ (b, c) = (g z).im from dite_eq_left z.property, h₀, log_im]
    rfl
  have h₁ : θ (a, c) < 0 := by
    by_contra! h
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hab (horizontal c hc)
      (show 0 ∈ Icc (θ (b, c)) (θ (a, c)) from
        ⟨by rw [hstart]; exact (arg_neg_iff.mpr (hb _ hb')).le, h⟩)
    dsimp only at he
    have := hb x hx
    rw [hsin _ ⟨hx, hc⟩, he, Real.sin_zero, mul_zero] at this
    exact lt_irrefl _ this
  have h₂ : θ (a, c) < -(π / 2) := by
    by_contra! h
    have := hl c hc
    rw [hcos _ ⟨ha, hc⟩] at this
    exact this.not_ge (mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
      ⟨h, h₁.le.trans (by positivity)⟩))
  have h₃ : θ (a, d) < -(π / 2) := by
    by_contra! h
    obtain ⟨y, hy, he⟩ := intermediate_value_Icc hcd (vertical a ha)
      (show -(π / 2) ∈ Icc (θ (a, c)) (θ (a, d)) from ⟨h₂.le, h⟩)
    dsimp only at he
    have := hl y hy
    rw [hcos _ ⟨ha, hy⟩, he, Real.cos_neg, Real.cos_pi_div_two, mul_zero] at this
    exact lt_irrefl _ this
  have h₄ : θ (b, d) < 0 := by
    by_contra! h
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hab (horizontal d hd)
      (show 0 ∈ Icc (θ (a, d)) (θ (b, d)) from
        ⟨h₃.le.trans (neg_nonpos.mpr (by positivity)), h⟩)
    dsimp only at he
    have := ht x hx
    rw [hsin _ ⟨hx, hd⟩, he, Real.sin_zero, mul_zero] at this
    exact lt_irrefl _ this
  have h₅ : -(π / 2) < θ (b, d) := by
    by_contra! h
    have hbc : -(π / 2) < θ (b, c) := by
      rw [hstart]
      exact neg_pi_div_two_lt_arg_iff.mpr (Or.inl (hr c hc))
    obtain ⟨y, hy, he⟩ := intermediate_value_Icc' hcd (vertical b hb')
      (show -(π / 2) ∈ Icc (θ (b, d)) (θ (b, c)) from ⟨h, hbc.le⟩)
    dsimp only at he
    have := hr y hy
    rw [hcos _ ⟨hb', hy⟩, he, Real.cos_neg, Real.cos_pi_div_two, mul_zero] at this
    exact lt_irrefl _ this
  have := ht b hb'
  rw [hsin _ ⟨hb', hd⟩] at this
  exact this.not_ge (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (Real.sin_neg_of_neg_of_neg_pi_lt h₄ (by linarith [Real.pi_pos])).le)

/-- Two closed sets cover a rectangle, with only the first meeting the
left side and only the second meeting the right side. Their intersection
cannot be separated into two disjoint closed sets avoiding the top and
bottom respectively. -/
theorem rectangle_crossing {A B C D : Set (ℝ × ℝ)} (hab : a ≤ b) (hcd : c < d)
    (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C) (hD : IsClosed D)
    (hcover : Icc a b ×ˢ Icc c d ⊆ A ∪ B)
    (hl : ∀ y ∈ Icc c d, (a, y) ∉ B) (hr : ∀ y ∈ Icc c d, (b, y) ∉ A)
    (hb : ∀ x ∈ Icc a b, (x, c) ∉ D) (ht : ∀ x ∈ Icc a b, (x, d) ∉ C)
    (hsub : A ∩ B ⊆ C ∪ D) : (C ∩ D).Nonempty := by
  let U := C ∪ (Icc a b ×ˢ {c})
  let V := D ∪ (Icc a b ×ˢ {d})
  have hU : IsClosed U := hC.union (isClosed_Icc.prod isClosed_singleton)
  have hV : IsClosed V := hD.union (isClosed_Icc.prod isClosed_singleton)
  have ha := left_mem_Icc.mpr hab
  have hc := left_mem_Icc.mpr hcd.le
  have hu : U.Nonempty := ⟨(a, c), Or.inr ⟨ha, rfl⟩⟩
  have hv : V.Nonempty := ⟨(a, d), Or.inr ⟨ha, rfl⟩⟩
  have ha' (y) (hy : y ∈ Icc c d) : (a, y) ∈ A :=
    (hcover (show (a, y) ∈ Icc a b ×ˢ Icc c d from ⟨ha, hy⟩)).resolve_right (hl y hy)
  have hb' (y) (hy : y ∈ Icc c d) : (b, y) ∈ B :=
    (hcover (show (b, y) ∈ Icc a b ×ˢ Icc c d from ⟨right_mem_Icc.mpr hab, hy⟩)).resolve_left
      (hr y hy)
  have hAn : A.Nonempty := ⟨_, ha' _ hc⟩
  have hBn : B.Nonempty := ⟨_, hb' _ hc⟩
  let f (z : ℝ × ℝ) : ℂ := ⟨infDist z A - infDist z B, infDist z U - infDist z V⟩
  have hf : Continuous f := by
    simp only [f, mk_eq_add_mul_I]
    exact (continuous_ofReal.comp ((continuous_infDist_pt A).sub (continuous_infDist_pt B))).add
      ((continuous_ofReal.comp ((continuous_infDist_pt U).sub (continuous_infDist_pt V))).mul
        continuous_const)
  have h₁ (y : ℝ) (hy : y ∈ Icc c d) : (f (a, y)).re < 0 :=
    sub_neg.mpr ((infDist_zero_of_mem (ha' y hy)).trans_lt
      ((hB.notMem_iff_infDist_pos hBn).mp (hl y hy)))
  have h₂ (y : ℝ) (hy : y ∈ Icc c d) : 0 < (f (b, y)).re :=
    sub_pos.mpr ((infDist_zero_of_mem (hb' y hy)).trans_lt
      ((hA.notMem_iff_infDist_pos hAn).mp (hr y hy)))
  have h₃ (x : ℝ) (hx : x ∈ Icc a b) : (f (x, c)).im < 0 := by
    have hu' : (x, c) ∈ U := Or.inr ⟨hx, rfl⟩
    have hv' : (x, c) ∉ V := fun h ↦ h.elim (hb _ hx) (fun h ↦ hcd.ne h.2)
    exact sub_neg.mpr ((infDist_zero_of_mem hu').trans_lt ((hV.notMem_iff_infDist_pos hv).mp hv'))
  have h₄ (x : ℝ) (hx : x ∈ Icc a b) : 0 < (f (x, d)).im := by
    have hu' : (x, d) ∉ U := fun h ↦ h.elim (ht _ hx) (fun h ↦ hcd.ne' h.2)
    have hv' : (x, d) ∈ V := Or.inr ⟨hx, rfl⟩
    exact sub_pos.mpr ((infDist_zero_of_mem hv').trans_lt ((hU.notMem_iff_infDist_pos hu).mp hu'))
  obtain ⟨z, hz, he⟩ := rectangle_zero hab hcd.le hf.continuousOn h₁ h₂ h₃ h₄
  have h₅ : infDist z A = infDist z B := sub_eq_zero.mp (congrArg re he)
  have h₆ : infDist z U = infDist z V := sub_eq_zero.mp (congrArg im he)
  have hAB : z ∈ A ∩ B := by
    rw [mem_inter_iff, hA.mem_iff_infDist_zero hAn, hB.mem_iff_infDist_zero hBn, h₅]
    rcases hcover hz with hzA | hzB
    · simp [← h₅, infDist_zero_of_mem hzA]
    · simp [infDist_zero_of_mem hzB]
  refine ⟨z, ?_⟩
  rcases hsub hAB with hzC | hzD
  · have hzU : z ∈ U := Or.inl hzC
    have hzV := (hV.mem_iff_infDist_zero hv).mpr (h₆.symm.trans (infDist_zero_of_mem hzU))
    exact ⟨hzC, hzV.resolve_right (fun h ↦ ht _ h.1 (by rwa [← mem_singleton_iff.mp h.2]))⟩
  · have hzV : z ∈ V := Or.inl hzD
    have hzU := (hU.mem_iff_infDist_zero hu).mpr (h₆.trans (infDist_zero_of_mem hzV))
    exact ⟨hzU.resolve_right (fun h ↦ hb _ h.1 (by rwa [← mem_singleton_iff.mp h.2])), hzD⟩

end SpiralWave
