import Grothendieck.LayerTables
import Grothendieck.TickValidation

open Polynomial Finset
open scoped Polynomial
namespace Grothendieck.Harmonic

structure LayerBank (c : CovNumbers) (cols : Array ℤ) (cut : ℕ) where
  words : ℕ → ℤ
  checked : ∀ j<cut, words j=layerWord c cols cut j

def layerRead (c : CovNumbers) (w : ℤ) (j index : ℕ) : ℤ :=
  let bits := angularBits c.den (2*j+1)
  (w >>> (bits*index))%(2:ℤ)^bits-2^(bits-1)

theorem LayerBank.digit {c : CovNumbers} {cols : Array ℤ} {cut : ℕ} (a : LayerBank c cols cut)
    (hp : c.p≤c.den) (hq : c.q≤c.den) (hcut : cut≤610) {j n : ℕ} (hj : j<cut) (hn : n<cut-j) :
    layerRead c (a.words j) j n=(layer c cols j).coeff n := by
  rw [a.checked j hj]
  simpa only [layerRead,getDigit,Int.shiftRight_eq_div_pow,Nat.cast_pow,Nat.cast_ofNat,pow_mul] using
    layerWord_digit c hp hq cols hj hcut hn

def layerNumerator (c : CovNumbers) (cut : ℕ) (words : ℕ → ℤ) (k : ℕ) :=
  sumIndices (fun j => (c.den:ℤ)^(2*cut-1-(2*j+1))*layerRead c (words j) j (k-j)) (k+1)

private theorem covTerms_cast (den a : ℕ) (hd : 0<den) (neg : Bool) :
    (sparsePolynomial (covTerms den a neg)).map (Int.castRingHom ℚ)=C (den:ℚ)*rationalPre ((a:ℚ)/den) neg := by
  have hh : (den:ℚ)≠0 := by positivity
  have h₁ : (den:ℚ)*(1-(a:ℚ)/den)=den-a := by field_simp
  have h₂ : (den:ℚ)*((a:ℚ)/den)=a := by field_simp
  cases neg <;> simp only [covTerms,sparsePolynomial,rationalPre,Bool.false_eq_true,↓reduceIte,pow_one,
    add_zero,Polynomial.map_add,Polynomial.map_mul,map_C,map_X,Polynomial.map_pow,Int.coe_castRingHom,
    Int.cast_sub,Int.cast_natCast,Int.cast_neg,mul_sub,mul_neg,← mul_assoc,← C_mul,h₁,h₂] <;>
    simp only [map_neg,map_sub] <;> ring

theorem layerNumerator_correct (t : RadialInput) (s : Array ℤ) (c : CovNumbers) {cut : ℕ}
    (cols : EnergyColumns t s cut) (data : LayerBank c cols.words cut)
    (hd : 0<c.den) (hp : c.p≤c.den) (hq : c.q≤c.den) (hcut : cut≤610) {k : ℕ} (hk : k<cut) :
    (layerNumerator c cut data.words k:ℚ)=(c.den:ℚ)^(2*cut-1)*energyGrid*angularCenter t s c.first c.second c.neg (2*k+1) := by
  let P := sparsePolynomial (covTerms c.den c.p false)
  let Q := sparsePolynomial (covTerms c.den c.q c.neg)
  let N := 2*cut-1
  have hh : angularPolynomial P Q c.den N (columnEnergy cols.words)=angularPolynomial P Q c.den N (tickSum t s) := by
    unfold angularPolynomial
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro e _
    by_cases h : d+e≤N
    · simp only [ite_eq_left h,columnEnergy,cols.correct d e (by dsimp [N] at h; omega : d+e<2*cut)]
    · simp only [ite_eq_right h]
  have hP := covTerms_cast c.den c.p hd false
  have hQ := covTerms_cast c.den c.q hd c.neg
  have hx := angularPolynomial_coeff t s c.first c.second c.neg P Q (n:=2*k+1) (N:=N) (by dsimp [N]; omega) hP hQ
  rw [← hh] at hx
  rw [← hx]
  apply congrArg (Int.cast : ℤ → ℚ)
  rw [angularPolynomial_odd c cols.words (by omega : 0<cut),layerNumerator,sumIndices_eq]
  apply sum_subset_zero_on_sdiff (range_mono (by omega : k+1≤cut))
  · intro j hj
    have hh := (mem_sdiff.mp hj).2
    simp only [mem_range] at hh
    simp [show ¬j≤k by omega]
  · intro j hj
    have h := mem_range.mp hj
    rw [ite_eq_left (by omega : j≤k),data.digit hp hq hcut (by omega) (by omega)]

def layerDenominator (c : CovNumbers) (cut : ℕ) : ℕ := c.den^(2*cut-1)*energyGrid

def fitsLayerTick (c : CovNumbers) (cut : ℕ) (words : ℕ → ℤ) (ticks : Array ℤ) (k : ℕ) : Prop :=
  let n := layerNumerator c cut words k
  let d : ℤ := layerDenominator c cut
  let a := ticks[k]?.getD 0
  (a-1)*d≤n*compactGrid ∧ n*compactGrid≤(a+1)*d

instance (c : CovNumbers) (cut : ℕ) (words : ℕ → ℤ) (ticks : Array ℤ) (k : ℕ) : Decidable (fitsLayerTick c cut words ticks k) := by
  unfold fitsLayerTick
  infer_instance

theorem fittedLayers (t : RadialInput) (s : Array ℤ) (c : CovNumbers) {cut : ℕ} (cols : EnergyColumns t s cut)
    (data : LayerBank c cols.words cut) (ticks : Array ℤ) (hd : 0<c.den) (hp : c.p≤c.den) (hq : c.q≤c.den)
    (hcut : cut≤610) (hcount : (Row.angular c.first c.second c.neg s).count=cut)
    (cert : Checks (fitsLayerTick c cut data.words ticks) 0 cut) :
    RowFits t (.angular c.first c.second c.neg s) (.angular cut (angularTail c.first) ticks) := by
  rw [← hcount]
  apply roundedAngular_fits
  intro k hk
  rw [hcount] at hk
  let m := layerNumerator c cut data.words k
  let d := layerDenominator c cut
  let b := ticks[k]?.getD 0
  have hh := cert ⟨k,hk⟩
  simp only [Nat.zero_add, fitsLayerTick] at hh
  change (b-1)*(d:ℤ)≤m*(compactGrid:ℤ) ∧ m*(compactGrid:ℤ)≤(b+1)*(d:ℤ) at hh
  have hl : ((b:ℚ)-1)*(d:ℚ)≤(m:ℚ)*compactGrid := by exact_mod_cast hh.1
  have hu : (m:ℚ)*compactGrid≤((b:ℚ)+1)*(d:ℚ) := by exact_mod_cast hh.2
  have hdq : (0:ℚ)<d := by dsimp [d,layerDenominator,energyGrid]; positivity
  have hg : (0:ℚ)<compactGrid := by norm_num [compactGrid]
  have he : angularCenter t s c.first c.second c.neg (2*k+1)=(m:ℚ)/d := by
    apply (eq_div_iff hdq.ne').2
    have hv := layerNumerator_correct t s c cols data hd hp hq hcut hk
    simpa only [m,d,layerDenominator,Nat.cast_mul,Nat.cast_pow,mul_comm (angularCenter ..)] using hv.symm
  rw [he,abs_le]
  change -((1:ℚ)/compactGrid)≤(m:ℚ)/d-(b:ℚ)/compactGrid ∧ (m:ℚ)/d-(b:ℚ)/compactGrid≤1/compactGrid
  constructor <;> field_simp [hdq,hg] <;> linarith

end Grothendieck.Harmonic
