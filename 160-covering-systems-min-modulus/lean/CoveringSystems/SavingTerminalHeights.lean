import CoveringSystems.SavingHistoryDecode
import CoveringSystems.SavingMiddleSchedule

namespace CoveringSystems.SavingLedger.Core
open DivisorModel Census.Summary RoughStage FarBand

def heightOf : List Nat → Nat → Nat
  | [],_ => 1
  | p::ps,n => let pair:=strip p n.log2 n; heightOf ps pair.1*(pair.2+1)

theorem decode_length (ps : List Nat) (n : Nat) : (decode ps n).length=heightOf ps n := by
  induction ps generalizing n with
  | nil => rfl
  | cons p ps ih => rw [decode,heightOf,length_extend,ih]

theorem History.height {ps n ds} (hist : History ps n ds) (pr : ∀ p∈ps,PrimeIndex.IsPrime p)
    (order : ps.Pairwise (·<·)) : ds.length=heightOf ps.reverse n := by
  rw [←hist.decode_eq pr order,decode_length]

def withValues (t : Table) (values : Nat → Nat) : Table := ⟨t.size,t.key,values⟩

def heightTest (ps : List Nat) (g : Grid) (row : Columns) (t : Table) (i : Nat) :=
  decide (t.value i≤1024*g.gain row.gains (heightOf ps.reverse (t.key i)))

theorem height_terminal {ps g row t H} (pr : ∀ p∈ps,PrimeIndex.IsPrime p) (order : ps.Pairwise (·<·))
    (small : ∀ p∈ps,p<29) (V : Broad.Valid g (R4.between 28 300000000 H) 29 row)
    (ck : rangeOK (heightTest ps g row t) 0 t.size=true) :
    Valid ps (R4.between 23 300000000 H) t := by
  have empty : R4.between 23 28 H=[] := List.map_eq_nil_iff.mp ((HeightAtoms.Middle.actual_keys (lo:=23) (by decide : 28≤100003) H).trans (by decide +kernel))
  rw [StrikeGrid.between_append (by decide : 23≤28) (by decide : 28≤300000000),empty,List.nil_append]
  intro i hi ds hist
  have pay:=Broad.gain_lookup V.1 ds (history_regular hist pr order small)
  have lower:=Rat.natCast_le_natCast.mpr (of_decide_eq_true (each ck i hi))
  rw [hist.height pr order] at pay
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at lower
  change _≤17592186044416*saving 13225 _ ds at pay
  change _≤18014398509481984*saving 13225 _ ds; grind only

end CoveringSystems.SavingLedger.Core

namespace CoveringSystems.SavingLedger.Broad
open RoughStage FarBand DivisorModel

theorem zero_seed (g : Grid) (bs : List PrimeStage) (next : Nat) : Valid g bs next FarBand.zero := by
  constructor
  · intro i ds interval reg
    exact Rat.mul_nonneg (Rat.natCast_nonneg (a:=W)) (saving_nonneg ..)
  · intro j layer i within r large ds reg lower
    change 0*(ds.length:Rat)≤_
    rw [Rat.zero_mul]
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=W)) (delta_nonneg ..)) Rat.natCast_nonneg

end CoveringSystems.SavingLedger.Broad
