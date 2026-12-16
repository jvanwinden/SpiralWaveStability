/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/
module

public import SpiralWave.General.Topology.Rectangle

/-! # Two-parameter shooting with a possible tangential exit -/

@[expose] public noncomputable section

namespace SpiralWave
open Filter Function Set
open scoped Topology

/-- Both scalar constraints hold through time `t`. -/
def StaysNonneg (u v : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ s ∈ Icc 0 t, 0 ≤ u s ∧ 0 ≤ v s

private theorem first_zero {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu₀ : 0 < u 0) (hv₀ : 0 < v 0) {R : ℝ} (h : ¬ StaysNonneg u v R) :
    ∃ t ∈ Icc 0 R, StaysNonneg u v t ∧ (u t = 0 ∨ v t = 0) := by
  let f (t : ℝ) := min (u t) (v t)
  have hc : Continuous f := hu.min hv
  have h₀ : 0 < f 0 := lt_min hu₀ hv₀
  have hz : (Icc 0 R ∩ {t | f t ≤ 0}).Nonempty := by
    unfold StaysNonneg at h
    push Not at h
    obtain ⟨t, ht, he⟩ := h
    refine ⟨t, ht, ?_⟩
    rcases le_total 0 (u t) with hp | hm
    · exact (min_le_right _ _).trans (he hp).le
    exact (min_le_left _ _).trans hm
  obtain ⟨t, ⟨ht, ht₀⟩, hmin⟩ :=
    (isCompact_Icc.inter_right (isClosed_le hc continuous_const)).exists_isLeast hz
  change f t ≤ 0 at ht₀
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' ht.1 hc.continuousOn ⟨ht₀, h₀.le⟩
  have hts : t ≤ s := hmin ⟨⟨hs.1, hs.2.trans ht.2⟩, he.le⟩
  have ht' : f t = 0 := (hts.antisymm hs.2) ▸ he
  refine ⟨t, ht, ?_, ?_⟩
  · intro r hr
    apply le_min_iff.mp
    change 0 ≤ f r
    by_contra! hneg
    have htr : t ≤ r := hmin ⟨⟨hr.1, hr.2.trans ht.2⟩, hneg.le⟩
    exact hneg.ne ((htr.antisymm hr.2) ▸ ht')
  · unfold f at ht'
    rcases min_choice (u t) (v t) with h | h
    · exact Or.inl (h.symm.trans ht')
    · exact Or.inr (h.symm.trans ht')

private theorem closed_contact {X : Set (ℝ × ℝ)} (hX : IsCompact X)
    {u v : ℝ × ℝ → ℝ → ℝ} (hu : Continuous (uncurry u)) (hv : Continuous (uncurry v))
    {P : (ℝ × ℝ) × ℝ → Prop} (hp : IsClosed {z | P z}) (R : ℝ) :
    IsClosed {z | z ∈ X ∧ ∃ t ∈ Icc 0 R, StaysNonneg (u z) (v z) t ∧ P (z, t)} := by
  have hs : IsClosed {z : (ℝ × ℝ) × ℝ | 0 ≤ z.2 ∧ StaysNonneg (u z.1) (v z.1) z.2} := by
    have he (z : (ℝ × ℝ) × ℝ) : 0 ≤ z.2 ∧ StaysNonneg (u z.1) (v z.1) z.2 ↔
        0 ≤ z.2 ∧ ∀ s : Ici (0 : ℝ),
          (0 ≤ u z.1 (min s.val z.2) ∧ 0 ≤ v z.1 (min s.val z.2)) := by
      apply and_congr_right
      intro hz
      constructor
      · exact fun h s ↦ h _ ⟨le_min s.property hz, min_le_right _ _⟩
      · intro h s hs
        simpa [min_eq_left hs.2] using h ⟨s, hs.1⟩
    simp_rw [he]
    apply IsClosed.and (isClosed_le continuous_const continuous_snd)
    rw [ofPred_forall]
    refine isClosed_iInter fun s ↦ ?_
    have ht : Continuous (fun z : (ℝ × ℝ) × ℝ ↦ (z.1, min s.val z.2)) :=
      continuous_fst.prodMk (continuous_const.min continuous_snd)
    exact ((isClosed_le continuous_const (hu.comp ht)).and (isClosed_le continuous_const (hv.comp ht)))
  have hk := ((hX.prod (isCompact_Icc (a := 0) (b := R))).inter_right (hs.and hp)).image
    continuous_fst
  convert hk.isClosed using 1
  ext z
  constructor
  · rintro ⟨hz, t, ht, hs', hp'⟩
    exact ⟨(z, t), ⟨⟨hz, ht⟩, ⟨ht.1, hs'⟩, hp'⟩, rfl⟩
  · rintro ⟨⟨z, t⟩, ⟨⟨hz, ht⟩, ⟨_, hs'⟩, hp'⟩, rfl⟩
    exact ⟨hz, t, ht, hs', hp'⟩

/-- Two scalar constraints `u,v` start strictly positive. On opposite vertical
sides of the parameter rectangle, only one of them can vanish. If both can
vanish along a single admissible trajectory, there are two possibilities:
a joint zero or a tangential contact with `u = 0` detected by `w = 0`.
Separating those events yields a trajectory satisfying both constraints
on the entire half-line. -/
theorem two_parameter_shooting {a b c d : ℝ} (hab : a ≤ b) (hcd : c < d)
    {u v w : ℝ × ℝ → ℝ → ℝ}
    (hu : Continuous (uncurry u)) (hv : Continuous (uncurry v)) (hw : Continuous (uncurry w))
    (h₀ : ∀ z ∈ Icc a b ×ˢ Icc c d, 0 < u z 0 ∧ 0 < v z 0)
    (hl : ∀ y ∈ Icc c d, ∀ t > 0, StaysNonneg (u (a, y)) (v (a, y)) t → v (a, y) t ≠ 0)
    (hr : ∀ y ∈ Icc c d, ∀ t > 0, StaysNonneg (u (b, y)) (v (b, y)) t → u (b, y) t ≠ 0)
    (hb : ∀ x ∈ Icc a b, ∀ t > 0, StaysNonneg (u (x, c)) (v (x, c)) t →
      u (x, c) t = 0 → w (x, c) t ≠ 0)
    (ht : ∀ x ∈ Icc a b, ∀ t > 0, StaysNonneg (u (x, d)) (v (x, d)) t →
      u (x, d) t = 0 → v (x, d) t ≠ 0)
    (hint : ∀ z ∈ Icc a b ×ˢ Icc c d, ∀ t > 0, StaysNonneg (u z) (v z) t →
      ∀ s ∈ Ioo 0 t, (u z s = 0 → w z s = 0) ∧ (v z s = 0 → u z s = 0))
    (hsep : ∀ z ∈ Icc a b ×ˢ Icc c d,
      ∀ t > 0, StaysNonneg (u z) (v z) t → u z t = 0 → v z t = 0 →
      ∀ s > 0, StaysNonneg (u z) (v z) s → u z s = 0 → w z s ≠ 0) :
    ∃ z ∈ Icc a b ×ˢ Icc c d, ∀ t ≥ 0, 0 ≤ u z t ∧ 0 ≤ v z t := by
  let X := Icc a b ×ˢ Icc c d
  have hX : IsCompact X := isCompact_Icc.prod isCompact_Icc
  have pos {z : ℝ × ℝ} (hz : z ∈ X) {t : ℝ} (ht : 0 ≤ t) (h : u z t = 0 ∨ v z t = 0) :
      0 < t := ht.lt_of_ne (by
    rintro rfl
    exact h.elim (h₀ _ hz).1.ne' (h₀ _ hz).2.ne')
  let S (R : ℝ) := {z ∈ X | StaysNonneg (u z) (v z) R}
  have compact (R : ℝ) : IsCompact (S R) := by
    refine hX.inter_right (t := {z | StaysNonneg (u z) (v z) R}) ?_
    change IsClosed {z | ∀ t, t ∈ Icc 0 R → 0 ≤ u z t ∧ 0 ≤ v z t}
    simp only [ofPred_forall]
    refine isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ ?_
    have he : Continuous (fun z : ℝ × ℝ ↦ (z, t)) := continuous_id'.prodMk continuous_const
    exact (isClosed_le continuous_const (hu.comp he)).and (isClosed_le continuous_const (hv.comp he))
  have ne (R : ℝ) : (S R).Nonempty := by
    by_contra hn
    have h₁ := isClosed_eq hu (continuous_const (y := 0))
    have h₂ := isClosed_eq hv (continuous_const (y := 0))
    have h₃ := isClosed_eq hw (continuous_const (y := 0))
    have hclosed := fun {P : (ℝ × ℝ) × ℝ → Prop} (hP : IsClosed {z : (ℝ × ℝ) × ℝ | P z}) ↦
      closed_contact hX hu hv hP R
    obtain ⟨z, ⟨hz, t, htR, hst, hut, hvt⟩, _, s, hsR, hss, hus, hws⟩ :=
      rectangle_crossing hab hcd (hclosed h₁) (hclosed h₂)
        (hclosed (h₁.and h₂)) (hclosed (h₁.and h₃)) (by
          intro z hz
          have he : Continuous (fun t : ℝ ↦ (z, t)) := continuous_const.prodMk continuous_id'
          have hbad : ¬ StaysNonneg (u z) (v z) R := fun h ↦ hn ⟨z, hz, h⟩
          obtain ⟨t, htR, hstay, h | h⟩ :=
            first_zero (hu.comp he) (hv.comp he) (h₀ z hz).1 (h₀ z hz).2 hbad
          · exact Or.inl ⟨hz, t, htR, hstay, h⟩
          · exact Or.inr ⟨hz, t, htR, hstay, h⟩) (by
          rintro y hy ⟨hz, t, htR, hstay, h⟩
          exact hl y hy t (pos hz htR.1 (Or.inr h)) hstay h) (by
          rintro y hy ⟨hz, t, htR, hstay, h⟩
          exact hr y hy t (pos hz htR.1 (Or.inl h)) hstay h) (by
          rintro x hx ⟨hz, t, htR, hstay, h, h'⟩
          exact hb x hx t (pos hz htR.1 (Or.inl h)) hstay h h') (by
          rintro x hx ⟨hz, t, htR, hstay, h, h'⟩
          exact ht x hx t (pos hz htR.1 (Or.inl h)) hstay h h') (by
          rintro z ⟨⟨hz, s, hsR, hss, hus⟩, _, t, htR, hst, hvt⟩
          have hs := pos hz hsR.1 (Or.inl hus)
          have ht := pos hz htR.1 (Or.inr hvt)
          rcases lt_trichotomy s t with h | rfl | h
          · exact Or.inr ⟨hz, s, hsR, hss, hus, (hint z hz t ht hst s ⟨hs, h⟩).1 hus⟩
          · exact Or.inl ⟨hz, s, hsR, hss, hus, hvt⟩
          · exact Or.inl ⟨hz, t, htR, hst, (hint z hz s hs hss t ⟨ht, h⟩).2 hvt, hvt⟩)
    exact hsep z hz t (pos hz htR.1 (Or.inl hut)) hst hut hvt
      s (pos hz hsR.1 (Or.inl hus)) hss hus hws
  have hmono : Antitone S :=
    fun _ _ h _ hz ↦ ⟨hz.1, fun t ht ↦ hz.2 t ⟨ht.1, ht.2.trans h⟩⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S (fun i j ↦ ⟨max i j, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩)
    ne compact (fun r ↦ (compact r).isClosed)
  exact ⟨z, (mem_iInter.mp hz 0).1, fun t ht ↦ (mem_iInter.mp hz t).2 t ⟨ht, le_rfl⟩⟩

end SpiralWave
