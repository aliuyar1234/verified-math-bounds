import ReedConjecture.Scalar
import ReedConjecture.Cover
namespace Reed
open Lanes

/-- Exact, signed, scalar dot product on a specified orbit after common-denominator scaling. -/
def scaledNumerator (w : Witness) (i : Nat) : Int :=
  linear ((scaledTerms w).map fun (p,k) => (p,k.num)) i

def orbitSaving (w : Witness) (i : Fin 156) : Rat :=
  (scaledNumerator w i : Rat) / ((w.unit:Rat)*10^10*720)

theorem sizes_720 : ∀ i : Fin 156, orbitSizes.integer i = 720 := by
  set_option maxRecDepth 8192 in decide +kernel

theorem normalized {w : Witness} {target : Rat} {strict : Bool}
    (ok : checkCoefficients orbitSizes w target strict = true) (i : Fin 156) :
    (if strict then target < orbitSaving w i else target ≤ orbitSaving w i) := by
  obtain ⟨unit,_,den,_,accept⟩ := accepted_of_check _ _ _ _ ok
  have bound := accept.scalar i
  change (strict.toNat:Int) ≤ -(scaledTarget w target).num*orbitSizes.integer i + scaledNumerator w i at bound
  rw [sizes_720 i] at bound
  have scale : ((scaledTarget w target).num:Rat) = target*(w.unit:Rat)*10^10 := by
    change _ = scaledTarget w target
    exact Rat.ext rfl (by simpa using den.symm)
  have positiv : 0 < (w.unit:Rat)*10^10*720 := by
    have hu : (0:Rat) < (w.unit:Rat) := Rat.natCast_pos.mpr (by omega)
    grind
  have eq := Lean.Grind.Field.div_mul_cancel (x := (scaledNumerator w i:Rat)) (show (w.unit:Rat)*10^10*720 ≠ 0 by grind)
  change orbitSaving w i*((w.unit:Rat)*10^10*720) = (scaledNumerator w i:Rat) at eq
  cases strict with
  | false =>
    simp only [Bool.toNat_false] at bound
    have ineq : (scaledTarget w target).num*720 ≤ scaledNumerator w i := by omega
    have cast := Rat.intCast_le_intCast.mpr ineq
    simp only [Rat.intCast_mul] at cast
    rw [scale] at cast
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_pos (show 0 < target-orbitSaving w i by grind) positiv
    grind
  | true =>
    simp only [Bool.toNat_true] at bound
    have ineq : (scaledTarget w target).num*720 < scaledNumerator w i := by omega
    have cast := Rat.intCast_lt_intCast.mpr ineq
    simp only [Rat.intCast_mul] at cast
    rw [scale] at cast
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_nonneg (show 0 ≤ target-orbitSaving w i by grind) (show 0 ≤ (w.unit:Rat)*10^10*720 by grind)
    grind

theorem attained {w : Witness} {target : Rat}
    (ok : checksMinimum orbitSizes w target = true) :
    ∃ i : Fin 156, orbitSaving w i = target := by
  obtain ⟨unit,_,den,_,accept⟩ := accepted_of_check _ _ _ _ ok
  obtain ⟨i,hi⟩ := accept.tight rfl
  refine ⟨i,?_⟩
  let ts := termsOf orbitSizes w target
  have hz : ((packedLoop ts (bias-false.toNat)).toNat:Int) = _ := Int.toNat_of_nonneg accept.positive
  have scalar := int_digit ts (bias-false.toNat) accept.bounds i
  rw [← packed_at_zero,← hz] at scalar
  have digitEq (z : Nat) : (digit z i:Int) = (z:Int)/(radix:Int)^i.val%radix := by
    simp only [digit,up,Int.natCast_emod,Int.natCast_ediv,Int.natCast_pow]
  rw [← digitEq,hi] at scalar
  simp only [Bool.toNat_false,Nat.sub_zero] at scalar
  have raw : linear ts i = 0 := by omega
  change -(scaledTarget w target).num*orbitSizes.integer i+scaledNumerator w i = 0 at raw
  rw [sizes_720 i] at raw
  have qeq := congrArg (fun z : Int => (z:Rat)) (show scaledNumerator w i = (scaledTarget w target).num*720 by omega)
  simp only [Rat.intCast_mul] at qeq
  have scale : ((scaledTarget w target).num:Rat) = scaledTarget w target :=
    Rat.ext rfl (by simpa using den.symm)
  rw [scale] at qeq
  unfold scaledTarget at qeq
  have hu : (0:Rat) < (w.unit:Rat) := Rat.natCast_pos.mpr (by omega)
  have pos : 0 < (w.unit:Rat)*10^10*720 := by grind
  unfold orbitSaving
  rw [qeq]
  calc
    _ = (target*((w.unit:Rat)*10^10*720))/((w.unit:Rat)*10^10*720) := by congr 1; grind
    _ = _ := Rat.mul_div_cancel (by grind)

theorem reed_interval_orbits (a : Rat) (hlo : 3/5 ≤ a) (hhi : a ≤ 1) :
    ∃ w ∈ highIntervals, w.lo ≤ a ∧ a ≤ w.hi ∧ weightSum w = 10^10 ∧
      ∀ i : Fin 156, (41/250)*w.hi+1/10^6 < orbitSaving w i := by
  obtain ⟨w,hw,lo,hi,z,ok⟩ := finiteReedCover a hlo hhi
  have facts := accepted_of_check _ _ _ _ ok
  refine ⟨w,hw,lo,hi,facts.2.1,fun i => ?_⟩
  have h := normalized ok i
  change w.z*w.hi+1/1000000 < orbitSaving w i at h
  rw [z,show (1/1000000:Rat) = 1/10^6 by decide +kernel] at h
  exact h

theorem generic_exact {w : Witness} {t : Rat} (h : checksMinimum orbitSizes w t = true) :
    (∀ i : Fin 156, t ≤ orbitSaving w i) ∧ ∃ i : Fin 156, orbitSaving w i = t :=
  ⟨normalized h,attained h⟩

theorem sparse28_orbits :
    (∀ i : Fin 156, 22767117397/175000000000 ≤ orbitSaving witness31 i) ∧
    (∃ i : Fin 156, orbitSaving witness31 i = 22767117397/175000000000) ∧
    (1300975/10000000 : Rat) < 22767117397/175000000000 := by
  obtain ⟨h,lt⟩ := sparse_seven_twentyfifths
  exact ⟨(generic_exact h).1,(generic_exact h).2,lt⟩

theorem sparse50_orbits :
    (∀ i : Fin 156, 2181080783653/10^13 ≤ orbitSaving witness32 i) ∧
    (∃ i : Fin 156, orbitSaving witness32 i = 2181080783653/10^13) ∧
    (218108/1000000 : Rat) < 2181080783653/10^13 := by
  obtain ⟨h,lt⟩ := sparse_half
  exact ⟨(generic_exact h).1,(generic_exact h).2,lt⟩
end Reed
