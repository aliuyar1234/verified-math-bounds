import Grothendieck.RoundedDebt

open Finset
namespace Grothendieck.Harmonic

theorem roundedHelper_fits (t : RadialInput) (cs : Array ℚ) (a b : Array ℤ)
    (hs : ∀ k<360, |helperFactor cs false (2*k+1)-roundedValue a k|≤1/(compactGrid:ℚ))
    (hp : ∀ k<360, |helperFactor cs true (2*k+1)-roundedValue b k|≤1/(compactGrid:ℚ)) :
    RowFits t (.helper cs) (.helper a b) := by
  refine ⟨rfl,?_,?_⟩
  · intro k hk x hx
    simp only [rowModel,RoundedRow.model,Affine.atRat,zero_add,← mul_sub,abs_mul]
    exact (mul_le_mul hx (hs k hk) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · intro x hx
    let F (i : ℕ) := helperFactor cs true (2*i+1)
    let G (i : ℕ) := roundedValue b i
    change |(1+x*(-∑ k∈range 360,F k))-(1+x*(-∑ k∈range 360,G k))|≤_
    rw [show (1+x*(-∑ k∈range 360,F k))-(1+x*(-∑ k∈range 360,G k)) =
        -(x*((∑ k∈range 360,F k)-(∑ k∈range 360,G k))) by ring,abs_neg,abs_mul]
    have ht : |(∑ k∈range 360,F k)-(∑ k∈range 360,G k)|≤360*(1/(compactGrid:ℚ)) := by
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans
      simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] using
        sum_le_sum (s:=range 360) (fun k hk => hp k (mem_range.mp hk))
    exact (mul_le_mul hx ht (abs_nonneg _) (by norm_num)).trans_eq (by ring)

def angularTail (p : ℚ) : ℚ := if p=3/40 then 86/100000000 else 856/100000000

theorem roundedAngular_fits (t : RadialInput) (s : Array ℤ) (p q : ℚ) (neg : Bool) (a : Array ℤ)
    (hc : ∀ k<(Row.angular p q neg s).count,
      |angularCenter t s p q neg (2*k+1)-roundedValue a k|≤1/(compactGrid:ℚ)) :
    RowFits t (.angular p q neg s) (.angular (Row.angular p q neg s).count (angularTail p) a) := by
  refine ⟨rfl,?_,?_⟩
  · intro k hk x _
    simp only [rowModel,RoundedRow.model,Affine.atRat,mul_zero,add_zero]
    exact (hc k hk).trans (by norm_num [compactGrid])
  · intro x _
    simp only [tailModel,RoundedRow.tail,angularTail,Affine.atRat,sub_self,abs_zero]
    norm_num [compactGrid]

theorem compactHelper_fits (t : RadialInput) (cs : Array ℚ) (hc : (Row.helper cs).Valid)
    (hi : (Row.helper cs).integralHelper) (a : HelperEncoding cs false) (b : HelperEncoding cs true)
    (sa : CompactVector a.vector 360) (sb : CompactVector b.vector 360) :
    RowFits t (.helper cs) (.helper sa.ticks sb.ticks) := by
  have prove (pos : Bool) (v : HelperEncoding cs pos) (table : CompactVector v.vector 360)
      (k : ℕ) (hk : k<360) : |helperFactor cs pos (2*k+1)-roundedValue table.ticks k|≤1/(compactGrid:ℚ) := by
    have hd := hi.1
    have hh := table.error (by unfold HelperEncoding.vector; positivity) hk
    simpa only [HelperEncoding.vector_value,show v.factor (2*k+1)=helperFactor cs pos (2*k+1) from
      v.factor_correct hc hi ⟨2*k+1,by omega⟩,roundedValue] using hh
  exact roundedHelper_fits t cs _ _ (prove false a sa) (prove true b sb)

structure AngularEncoding (c : CovNumbers) (cut : ℕ) (cols : Array ℤ) where
  word : ℤ
  checked : word=angularWord c cut cols

theorem compactAngular_fits (t : RadialInput) (s : Array ℤ) (c : CovNumbers) {cut : ℕ}
    (hi : 0<cut) (hcut : cut≤610) (hd : 0<c.den) (hp : 0≤c.first ∧ c.first≤1)
    (hq : 0≤c.second ∧ c.second≤1) (cols : EnergyColumns t s cut)
    (e : AngularEncoding c cut cols.words) (table : CompactVector (angularVector c cut e.word) cut)
    (count : (Row.angular c.first c.second c.neg s).count=cut) :
    RowFits t (.angular c.first c.second c.neg s) (.angular cut (angularTail c.first) table.ticks) := by
  have fitted := roundedAngular_fits t s c.first c.second c.neg table.ticks (by
    intro k hk
    have hk' : k<cut := by simpa only [count] using hk
    have hg : 0<energyGrid := by decide
    have hh := table.error (by unfold angularVector; positivity) hk'
    have hv : angularRead c cut e.word (2*k+1)=angularCenter t s c.first c.second c.neg (2*k+1) := by
      rw [e.checked]
      exact angularWord_correct t s c hi hcut hd hp hq cols (by omega)
    rw [angularVector_value,hv] at hh
    exact hh)
  have he := congrArg (fun n => RoundedRow.angular n (angularTail c.first) table.ticks) count
  exact he ▸ fitted

end Grothendieck.Harmonic
