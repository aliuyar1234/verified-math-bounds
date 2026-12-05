import Grothendieck.CompactCoefficients
import Grothendieck.RationalDebt

open Finset
namespace Grothendieck.Harmonic

inductive RoundedRow where
  | helper (signed positive : Array ℤ)
  | angular (cut : ℕ) (tail : ℚ) (coeffs : Array ℤ)

def RoundedRow.count : RoundedRow → ℕ
  | .helper _ _ => 360
  | .angular cut _ _ => cut

def roundedValue (a : Array ℤ) (k : ℕ) : ℚ := (a[k]?.getD 0:ℤ)/ (compactGrid:ℚ)

def RoundedRow.model (k : ℕ) : RoundedRow → Affine
  | .helper a _ => ⟨0,roundedValue a k⟩
  | .angular _ _ a => ⟨roundedValue a k,0⟩

def RoundedRow.tail : RoundedRow → Affine
  | .helper _ a => ⟨1,-∑ k∈range 360,roundedValue a k⟩
  | .angular _ t _ => ⟨t,0⟩

def RoundedRow.active (r : RoundedRow) (k : ℕ) : Affine := if k<r.count then r.model k else ⟨0,0⟩

def roundedMix (r : Fin 17 → RoundedRow) (k : ℕ) : Affine :=
  ⟨∑ i,weight i*((r i).active k).constant,∑ i,weight i*((r i).active k).slope⟩

def roundedDebt (r : Fin 17 → RoundedRow) : ℚ :=
  (∑ k∈range 609,(roundedMix r (k+1)).bound)+∑ i,weight i*(r i).tail.bound+
  609*(29/10^11)+(609*4+1440)/(compactGrid:ℚ)

def Close (a b : Affine) (err : ℚ) := ∀ x : ℚ, |x|≤4 → |a.atRat x-b.atRat x|≤err

private theorem close_bound {a b : Affine} {e : ℚ} (h : Close a b e) : a.bound≤b.bound+e := by
  have one (x : ℚ) (hx : |x|≤4) (hx' : |b.atRat x|≤b.bound) : |a.atRat x|≤b.bound+e := by
    have hh := abs_add_le (a.atRat x-b.atRat x) (b.atRat x)
    rw [sub_add_cancel] at hh
    linarith [h x hx]
  exact max_le (one _ (by norm_num [piLo]) (le_max_left ..)) (one _ (by norm_num [piHi]) (le_max_right ..))

structure RowFits (t : RadialInput) (r : Row) (approx : RoundedRow) : Prop where
  counts : approx.count=r.count
  points : ∀ k, k<r.count → Close (rowModel t k r) (approx.model k) (4/(compactGrid:ℚ))
  tails : Close (tailModel r) approx.tail (1440/(compactGrid:ℚ))

private theorem sum_weights : ∑ i,weight i=1 := by decide +kernel

theorem roundedDebt_correct (t : RadialInput) (r : Fin 17 → RoundedRow) (h : ∀ i,RowFits t (rows i) (r i)) :
    rationalDebt t≤roundedDebt r := by
  let ep : ℚ := 4/compactGrid
  have hg : (0:ℚ)<compactGrid := by norm_num [compactGrid]
  have ha (k : ℕ) (i : Fin 17) : Close (activeModel t (rows i) k) ((r i).active k) ep := by
    simp only [activeModel,RoundedRow.active,(h i).counts]
    by_cases hk : k<(rows i).count
    · simpa only [ite_eq_left hk] using (h i).points k hk
    · simp only [ite_eq_right hk,Close,sub_self,abs_zero]
      exact fun _ _ => by dsimp [ep]; positivity
  have hm (k : ℕ) : Close (mixedModel t k) (roundedMix r k) ep := by
    intro x hx
    have mix (f : Fin 17 → Affine) :
        (∑ i, weight i*(f i).constant)+x*(∑ i,weight i*(f i).slope)=∑ i,weight i*(f i).atRat x := by
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold Affine.atRat
      ring
    simp only [Affine.atRat,mixedModel,roundedMix,mix,← sum_sub_distrib,← mul_sub]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ i,weight i*ep := sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg (nonneg_weight _)]
        exact mul_le_mul_of_nonneg_left (ha k i x hx) (nonneg_weight _)
      _ = ep := by rw [← sum_mul,sum_weights,one_mul]
  have hp := sum_le_sum (s:=range 609) (fun k _ => close_bound (hm (k+1)))
  have ht := sum_le_sum (s:=univ) (fun (i : Fin 17) _ => mul_le_mul_of_nonneg_left (close_bound (h i).tails) (nonneg_weight i))
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at hp
  simp only [mul_add,sum_add_distrib,← sum_mul,sum_weights,one_mul] at ht
  simp only [rationalDebt,roundedDebt]
  dsimp only [ep] at hp
  rw [show (609*4+1440)/(compactGrid:ℚ)=609*(4/(compactGrid:ℚ))+1440/(compactGrid:ℚ) by ring]
  linarith

theorem comparison_of_rounded_debt (t : RadialInput) (r : Fin 17 → RoundedRow)
    (h : ∀ i,RowFits t (rows i) (r i))
    (bound : roundedDebt r≤(999999/1000000:ℚ)*(7119744349/10000000000)-100000/140457) :
    IsGrothendieckBound (candidate:ℝ) ∧ complexGrothendieckConstant≤candidate ∧
        complexGrothendieckConstant<haagerupGamma⁻¹ := by
  apply comparison_of_finite_debt
  have hh := (roundedDebt_correct t r h).trans bound
  apply (rationalDebt_correct t).trans
  have hr := (Rat.cast_le (K:=ℝ)).2 hh
  push_cast at hr
  exact hr

end Grothendieck.Harmonic
