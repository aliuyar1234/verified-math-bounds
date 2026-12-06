import CoveringSystems.SavingGenericTable
import CoveringSystems.SavingMiddleSchedule

namespace CoveringSystems.SavingLedger.NearCell
open DivisorModel RoughStage Census.Summary FarBand ProfileCell

private theorem path_small {base w hits ds} (path : Path base w hits ds) (pos : ∀ t∈base,0<t)
    {count cut h} (basis : Known count cut h base) (narrow : cut<29) : Known count cut (h*w) ds := by
  induction path with
  | start => simpa only [Nat.mul_one] using basis
  | @advance w hs ds old p e big ih =>
    rw [←Nat.mul_assoc]; exact ih.child (Nat.le_refl _) (by omega) (old.positive pos) e

def singleLabel (c : Cell) : Cell := ⟨c.gain,fun _ j => c.jet 0 j⟩

private theorem widen {bs ds c} (v : ProfileCell.Valid MiddleCell.labels 1 bs ds c)
    (labels : Nat → Nat) (width : Nat) (wide : ∀ i,i<width → 29≤labels i) :
    ProfileCell.Valid labels width bs ds (singleLabel c) := by
  refine ⟨v.1,fun i hi j hj => Rat.le_trans (v.2 0 (by decide) j hj) ?_⟩
  exact Rat.mul_le_mul_of_nonneg_left (virtual_delta 13225 (wide i hi) j bs ds) Rat.natCast_nonneg

def originTest (basis : Basis) (g : Grid) (broad : Columns) (mid : MiddleCell.Table)
    (width : Nat) (t : Table) (w : Nat) :=
  let v:=MiddleCell.lookup g broad mid (basis.height*w)
  !t.enabled w || (decide ((t.cell w).gain≤v.gain) &&
    rangeOK (fun i => rangeOK (fun j => decide ((t.cell w).jet i j≤v.jet 0 j)) 0 3) 0 width)

/-- At the middle-prime boundary all earlier rough primes exceed the largest visible divisor. -/
theorem origin {labels width bs next cut reported g broad} (univ : Broad.Valid g bs next broad)
    (wide : ∀ i,i<width → 29≤labels i) (past : Past) (basis : Basis) (prior : Nat → Nat)
    (narrow : reported<29) (small : reported≤cut) (agree : ∀ m,m≤reported → basis.count m=prior m)
    (mid : MiddleCell.Table) (M : MiddleCell.Valid prior reported bs next mid)
    (t : Table) (tests : rangeOK (originTest basis g broad mid width t) 0 (past.size+1)=true) :
    Table.Valid labels width bs next cut past basis t := by
  intro w within enabled base matchBase pos ds reg st
  obtain ⟨hs,path,_,_⟩:=st.realize
  have B : Known prior reported basis.height base := ⟨matchBase.1,fun m hm => (matchBase.2 m (Nat.le_trans hm small)).trans (agree m hm)⟩
  have point:=path_small path pos B narrow
  have coarse:=broad_valid univ MiddleCell.labels 1 (fun _ _ => Nat.le_refl _) ds reg
  rw [point.1] at coarse
  have value : ProfileCell.Valid MiddleCell.labels 1 bs ds (MiddleCell.lookup g broad mid (basis.height*w)) := by
    unfold MiddleCell.lookup; dsimp only; split
    · rename_i keep; exact combine_valid (M _ keep.1 keep.2 ds reg point) coarse
    · exact coarse
  have V:=widen value labels width wide
  have T:=each tests w (by omega); unfold originTest at T
  simp only [enabled,Bool.not_true,Bool.false_or] at T
  obtain ⟨D,J⟩:=Bool.and_eq_true_iff.mp T
  refine ⟨Rat.le_trans (Rat.natCast_le_natCast.mpr (of_decide_eq_true D)) V.1,?_⟩
  intro i hi j hj
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr (of_decide_eq_true (each (each J i hi) j hj))) (V.2 i hi j hj)

end CoveringSystems.SavingLedger.NearCell
