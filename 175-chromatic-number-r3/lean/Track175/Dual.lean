module

public import Track175.Line
public import Track175.Coloring

@[expose] public section

/-! Spectral comparison. The scalar function is in integer units, which
keeps verification of the origin separate from positive-frequency bounds. -/
noncomputable section
namespace Track175

open Set Real MeasureTheory

structure Majorant (D : ℝ) (W : ℝ → ℝ) : Prop where
  origin : D ≤ W 0
  positive : ∀ t : ℝ, 0 < t → 0 ≤ W t

theorem Majorant.nonneg {D : ℝ} {W : ℝ → ℝ} (h : Majorant D W) (hD : 0 < D)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ W t := by
  rcases ht.eq_or_lt with he | hp
  · rw [← he]; exact hD.le.trans h.origin
  · exact h.positive t hp

theorem atom_bound {A : Set Torus} (hA : MeasurableSet A) (hd : 0 < density A)
    {D : ℝ} {W : ℝ → ℝ} (hD : 0 < D) (hw : Majorant D W)
    {p a : ℝ} (hs : HasSum (fun n => weight A n * W (radius p n)) a) :
    density A * D ≤ a := by
  have hn : ∀ n : Mode, 0 ≤ weight A n * W (radius p n) :=
    fun n => mul_nonneg (weight_nonneg _ _) (hw.nonneg hD (norm_nonneg _))
  have hz := hs.summable.le_tsum (0 : Mode) (fun i _ => hn i)
  rw [weight_zero hA hd, radius_zero, hs.tsum_eq] at hz
  exact (mul_le_mul_of_nonneg_left hw.origin hd.le).trans hz

/-- Only compact sets of density above the background threshold require testing. -/
def CostBound (D b threshold : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ p : ℝ, 2 < p → ∀ A : Set Torus, IsCompact A → HasGap p A → threshold < density A →
    ∃ a : ℝ, HasSum (fun n => weight A n * W (radius p n)) a ∧ a ≤ b * D

theorem dual_bound {D b threshold : ℝ} {W : ℝ → ℝ} (hD : 0 < D)
    (ht : 0 ≤ threshold) (hb : threshold ≤ b)
    (hw : Majorant D W) (hc : CostBound D b threshold W) : m₁ ≤ b := by
  apply m₁_of_periodic (ht.trans hb)
  intro p hp A hA hg
  change density A ≤ b
  rcases le_or_gt (density A) threshold with hd | hd
  · exact hd.trans hb
  obtain ⟨a,hs,hle⟩ := hc p hp A hA hg hd
  exact le_of_mul_le_mul_right ((atom_bound hA.measurableSet (ht.trans_lt hd) hD hw hs).trans hle) hD

/-- The target in the paper, with both analytic obligations explicit. -/
theorem theoremA_of_spectral {W : ℝ → ℝ}
    (hw : Majorant (10^12) W)
    (hc : CostBound (10^12) (1241 / 10000) (1234 / 10000) W) :
    m₁ ≤ 1241 / 10000 ∧ (1241 : ℝ) / 10000 < 1 / 8 ∧ 9 ≤ χₘ := by
  have h := dual_bound (by norm_num) (by norm_num) (by norm_num) hw hc
  exact ⟨h, target_lt_eighth, nine_of_density h⟩

theorem radial_sum {A : Set Torus} (hA : MeasurableSet A) (hd : 0 < density A)
    (p r : ℝ) : HasSum (fun n => weight A n * sinc (radius p n * r)) (radial p A r) :=
  (summable_multiplier hA hd fun _ => abs_sinc_le_one _).hasSum

def lineWitness (t : ℝ) : ℝ :=
  160 + 840*sinc t - 42*(1 - 2*sinc (t/8) + sinc (t/4)) -
    73*(1 - 2*sinc (t/4) + sinc (t/2))

theorem line_cost : CostBound 1000 (4/25) 0 lineWitness := by
  intro p _ A hc hg hd
  have hm := hc.measurableSet
  have hu := weight_sum hm hd
  have h₁ := line_nonneg hm hd p (r := 1/8) (by norm_num) (by norm_num)
  have h₂ := line_nonneg hm hd p (r := 1/4) (by norm_num) (by norm_num)
  norm_num at h₁ h₂
  have hs := (((hu.mul_right 160).add ((sinc_moment hm hd hg).mul_right 840)).sub
    (((hu.sub ((radial_sum hm hd p (1/8)).mul_right 2)).add
      (radial_sum hm hd p (1/4))).mul_right 42)).sub
    (((hu.sub ((radial_sum hm hd p (1/4)).mul_right 2)).add
      (radial_sum hm hd p (1/2))).mul_right 73)
  refine ⟨_, hs.congr_fun ?_, ?_⟩
  · intro n
    unfold lineWitness
    simp only [mul_one_div]
    ring
  · linarith

end Track175
