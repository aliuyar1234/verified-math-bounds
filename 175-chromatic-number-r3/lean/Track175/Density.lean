module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Lebesgue independence density in dimension three. The supremum over all
translations is taken *before* the upper limit over real side lengths. -/

noncomputable section
namespace Track175

open Set Filter MeasureTheory Topology
open scoped ENNReal

abbrev Space := EuclideanSpace ℝ (Fin 3)

def Independent (E : Set Space) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, dist x y ≠ 1

theorem Independent.mono {K E : Set Space} (h : Independent E) (hs : K ⊆ E) :
    Independent K := fun x hx y hy => h x (hs hx) y (hs hy)

/-- Measurability in the completion of Lebesgue measure. -/
def Admissible (E : Set Space) : Prop := NullMeasurableSet E volume ∧ Independent E

def cube (x : Space) (a : ℝ) : Set Space :=
  WithLp.ofLp ⁻¹' Icc x.ofLp (fun i => x i + a)

theorem mem_cube {x y : Space} {a : ℝ} :
    y ∈ cube x a ↔ (∀ i, x i ≤ y i) ∧ (∀ i, y i ≤ x i + a) := Iff.rfl

theorem measurable_cube (x : Space) (a : ℝ) : MeasurableSet (cube x a) :=
  (PiLp.volume_preserving_ofLp (Fin 3)).measurable measurableSet_Icc

theorem volume_cube (x : Space) (a : ℝ) :
    volume (cube x a) = ENNReal.ofReal a ^ 3 := by
  rw [cube, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

theorem cube_finite (x : Space) (a : ℝ) : volume (cube x a) ≠ ∞ := by
  rw [volume_cube]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

theorem cube_real (x : Space) {a : ℝ} (ha : 0 ≤ a) :
    (volume (cube x a)).toReal = a ^ 3 := by
  rw [volume_cube, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha]

theorem slice_finite (E : Set Space) (x : Space) (a : ℝ) :
    volume (E ∩ cube x a) ≠ ∞ :=
  ne_top_of_le_ne_top (cube_finite x a) (measure_mono inter_subset_right)

def fraction (E : Set Space) (x : Space) (a : ℝ) : ℝ :=
  (volume (E ∩ cube x a)).toReal / a ^ 3

def bestFraction (E : Set Space) (a : ℝ) : ℝ := ⨆ x, fraction E x a

def upperBanachDensity (E : Set Space) : ℝ := limsup (bestFraction E) atTop

def m₁ : ℝ := ⨆ E : {E : Set Space // Admissible E}, upperBanachDensity E.val

def IsMeasurableColoring {k : ℕ} (c : Space → Fin k) : Prop :=
  (∀ i, NullMeasurableSet {x | c x = i} volume) ∧
  ∀ x y, dist x y = 1 → c x ≠ c y

/-- Least size of a finite measurable palette, with infinity for the empty infimum. -/
def χₘ : ℕ∞ := ⨅ k : {k : ℕ // ∃ c : Space → Fin k, IsMeasurableColoring c}, (k.val : ℕ∞)

def target : ℝ := 1241 / 10000

theorem target_pos : 0 < target := by unfold target; norm_num

theorem target_lt_eighth : target < 1 / 8 := by unfold target; norm_num

theorem fraction_le_one (E : Set Space) (x : Space) {a : ℝ} (ha : 0 < a) :
    fraction E x a ≤ 1 := by
  rw [fraction, div_le_iff₀ (pow_pos ha 3), one_mul, ← cube_real x ha.le]
  exact ENNReal.toReal_mono (cube_finite x a) (measure_mono inter_subset_right)

theorem fraction_le_best (E : Set Space) (x : Space) {a : ℝ} (ha : 0 < a) :
    fraction E x a ≤ bestFraction E a :=
  le_ciSup (f := fun y => fraction E y a)
    ⟨1, forall_mem_range.mpr fun y => fraction_le_one E y ha⟩ x

theorem best_bounded (E : Set Space) : IsBoundedUnder (· ≤ ·) atTop (bestFraction E) :=
  isBoundedUnder_of_eventually_le (a := 1) <| (eventually_gt_atTop 0).mono
    fun _ ha => ciSup_le fun x => fraction_le_one E x ha

theorem best_cobounded (E : Set Space) : IsCoboundedUnder (· ≤ ·) atTop (bestFraction E) := by
  apply IsBoundedUnder.isCoboundedUnder_le
  apply isBoundedUnder_of_eventually_ge (a := 0)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact le_trans (div_nonneg ENNReal.toReal_nonneg (pow_nonneg ha.le 3))
    (fraction_le_best E 0 ha)

theorem upper_le_one (E : Set Space) : upperBanachDensity E ≤ 1 :=
  limsup_le_of_le (best_cobounded E) <| (eventually_gt_atTop 0).mono
    fun _ ha => ciSup_le fun x => fraction_le_one E x ha

theorem upper_le_m₁ {E : Set Space} (hE : Admissible E) : upperBanachDensity E ≤ m₁ :=
  le_ciSup (f := fun F : {F : Set Space // Admissible F} => upperBanachDensity F.val)
    ⟨1, forall_mem_range.mpr fun F => upper_le_one F.val⟩ ⟨E, hE⟩

theorem m₁_le_iff {b : ℝ} : m₁ ≤ b ↔ ∀ E, Admissible E → upperBanachDensity E ≤ b := by
  constructor
  · exact fun h _ hE => (upper_le_m₁ hE).trans h
  · intro h
    let : Nonempty {E : Set Space // Admissible E} :=
      ⟨⟨∅, MeasurableSet.empty.nullMeasurableSet, fun _ hx => False.elim hx⟩⟩
    exact ciSup_le fun E => h E.val E.property

end Track175
