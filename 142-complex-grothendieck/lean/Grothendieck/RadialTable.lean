import Grothendieck.GaussianSeeds
import Grothendieck.RadialGrid

namespace Grothendieck.Radial

def bases (g a b unit n : ℕ) : Bases :=
  ⟨expSeed g a unit n,expSeed g b unit n,(primitiveSeed g b unit n).sub (primitiveSeed g a unit n)⟩

theorem bases_valid (g a b unit n : ℕ) (hu : 0<unit) (ha : 2*((a:ℝ)/unit)^2≤n+1)
    (hb : 2*((b:ℝ)/unit)^2≤n+1) : (bases g a b unit n).Valid g ((a:ℝ)/unit) ((b:ℝ)/unit) := by
  refine ⟨expSeed_contains _ _ _ _ hu ha,expSeed_contains _ _ _ _ hu hb,?_⟩
  have hh := GridBox.sub_contains (primitiveSeed_contains g b unit n hu hb) (primitiveSeed_contains g a unit n hu ha)
  convert! hh using 1
  unfold moment
  have hc : Continuous (fun r : ℝ => r^0*Real.exp (-(r^2))) := by fun_prop
  linarith [intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (hc.intervalIntegrable 0 ((a:ℝ)/unit))
    (hc.intervalIntegrable ((a:ℝ)/unit) ((b:ℝ)/unit))]

def entry (g a b unit n m u : ℕ) : GridBox :=
  (state g ((a:ℚ)/unit) ((b:ℚ)/unit) (bases g a b unit n) m u).interval

theorem entry_contains (g a b unit n m u : ℕ) (hu : 0<unit) (ha : 2*((a:ℝ)/unit)^2≤n+1)
    (hb : 2*((b:ℝ)/unit)^2≤n+1) :
    (entry g a b unit n m u).Contains g (cell ((a:ℝ)/unit) ((b:ℝ)/unit) u m) := by
  have h := bases_valid g a b unit n hu ha hb
  have h' : (bases g a b unit n).Valid g (((a:ℚ)/unit):ℚ) (((b:ℚ)/unit):ℚ) := by
    simpa only [Rat.cast_div,Rat.cast_natCast] using h
  simpa only [entry,Rat.cast_div,Rat.cast_natCast] using state_contains ((a:ℚ)/unit) ((b:ℚ)/unit) g h' m u

/-- Compress an interval with a high-precision integer denominator to one signed
digit on a shorter grid. The positive factor restores the order normalization. -/
def fits (v : GridBox) (g unit scale : ℕ) (t : ℤ) : Prop :=
  (t-1)*g*scale≤v.lower*unit ∧ v.upper*unit≤(t+2)*g*scale

instance (v : GridBox) (g unit scale : ℕ) (t : ℤ) : Decidable (fits v g unit scale t) := by
  unfold fits; infer_instance

theorem fits_contains {v : GridBox} {g unit scale : ℕ} {t : ℤ} {x : ℝ}
    (h : v.Contains g x) (hg : 0<g) (hs : 0<scale) (hf : fits v g unit scale t) :
    (GridBox.mk (t-1) (t+2)).Contains unit (x/scale) := by
  obtain ⟨hl,hu⟩ := hf
  have hl' := (Int.cast_le (R:=ℝ)).2 hl
  have hu' := (Int.cast_le (R:=ℝ)).2 hu
  push_cast at hl' hu'
  have hg' : 0<(g:ℝ) := by exact_mod_cast hg
  have hs' : 0<(scale:ℝ) := by exact_mod_cast hs
  unfold GridBox.Contains
  push_cast
  rw [← mul_div_assoc,le_div_iff₀ hs',div_le_iff₀ hs']
  constructor
  · apply (mul_le_mul_iff_right₀ hg').mp
    calc _ = ((t:ℝ)-1)*g*scale := by ring
         _ ≤ (v.lower:ℝ)*unit := hl'
         _ ≤ ((g:ℝ)*x)*unit := mul_le_mul_of_nonneg_right h.1 (Nat.cast_nonneg _)
         _ = _ := by ring
  · apply (mul_le_mul_iff_right₀ hg').mp
    calc _ = ((g:ℝ)*x)*unit := by ring
         _ ≤ (v.upper:ℝ)*unit := mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg _)
         _ ≤ ((t:ℝ)+2)*g*scale := hu'
         _ = _ := by ring

end Grothendieck.Radial
