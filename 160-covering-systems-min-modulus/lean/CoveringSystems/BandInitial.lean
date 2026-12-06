import CoveringSystems.Scalar100003

namespace CoveringSystems.BandSieve
open DivisorModel HeightAtoms

private theorem from_deduction {bs : List PrimeStage} {M t c L : Nat}
    (mean : (FixedLaw.scale : Rat)*(bs.map firstFactor).prod ≤ (M:Rat))
    (small : (L:Rat) ≤ (FixedLaw.scale : Rat)*value bs (fun n => min (n:Rat) (((t*10000:Nat):Rat)/10000)))
    (price : M≤c+L) :
    heightHinge bs 1 (t : Rat)*(FixedLaw.scale : Rat) ≤ (c : Rat) := by
  have eq : ((t*10000 : Nat):Rat)/10000=(t:Rat) := by rw [Rat.natCast_mul]; grind only
  rw [eq] at small
  have bound := mean_height bs [1]
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Rat.natCast_ofNat,Rat.one_mul] at bound
  have raw := Rat.mul_le_mul_of_nonneg_right bound (Rat.natCast_nonneg (a:=FixedLaw.scale))
  have m : value bs (fun n => (n:Rat))*(FixedLaw.scale:Rat) ≤ (M:Rat) := by unfold value; grind only
  have H := hinge_from_minimum bs m small
  have P := Rat.natCast_le_natCast.mpr price
  rw [Rat.natCast_add] at P; grind only

def initialQuoteOK (t c cuts : Nat) : Bool :=
  let v := HeightAtoms.field 16 cuts
  let w := MiddleBank.terminal.cells
  let num := t*10000
  checkCuts Initial.bank MiddleBank.geom w v num &&
    decide (655181114318944057 ≤ c+deduction Initial.bank MiddleBank.geom w v num)

theorem initialQuote_sound {H t c cuts : Nat} (depth : 60≤H) (ok : initialQuoteOK t c cuts=true) :
    heightHinge (R4.finiteStages 100003 H) 1 (t : Rat)*(FixedLaw.scale : Rat) ≤ (c : Rat) := by
  let v := HeightAtoms.field 16 cuts
  let w := MiddleBank.terminal.cells
  let L := deduction Initial.bank MiddleBank.geom w v (t*10000)
  have both : checkCuts Initial.bank MiddleBank.geom w v (t*10000)=true ∧ 655181114318944057≤c+L :=
    ⟨(Bool.and_eq_true_iff.mp ok).1,of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2⟩
  apply from_deduction (L:=L) (M:=655181114318944057) _ _ both.2
  · exact (R4.certified_initial_moments H).2.1
  · rw [R4.split_prefix (by decide : 997≤100003) H]
    exact deduction_sound Initial.bank (Initial.certified_bank depth) MiddleBank.geom w v (t*10000)
      (MiddleBank.certified_middle depth).1 MiddleBank.unique MiddleBank.positive both.1

end CoveringSystems.BandSieve
