import CoveringSystems.SavingResponse

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel Census.Summary HeightAtoms

structure Sample where
  core : List Nat
  inserted : Nat
  layers : Nat

def Family (cases : Nat → Sample) (n hi H : Nat) (amount : Nat → Nat) :=
  ∀ i,i<n → Budget (cases i).inserted (cases i).layers 3 hi H (amount i) (cases i).core

def checkSubjects (cases : Nat → Sample) (i : Nat) :=
  decide (0<(cases i).inserted) && (cases i).core.all (fun d => decide (0<d))

def checkAdd (cases : Nat → Sample) (g : Geometry) (wt : Nat → Nat) (q a : Nat) (old new : Nat → Nat) (i : Nat) :=
  let s:=cases i
  decide (new i≤old i+subtotal g wt (model (upTo s.core) q a s.core.length s.inserted s.layers 3))

theorem family_origin (cases : Nat → Sample) (n H : Nat) : Family cases n 28 H (fun _ => 0) :=
  fun _ _ => budget_origin ..

theorem family_step {n lo hi q a H : Nat} (cases : Nat → Sample) (supports : rangeOK (checkSubjects cases) 0 n=true)
    (low : 28≤lo) (order : lo≤hi) (high : hi≤100003) (depth : 60≤H) (single : Middle.keys lo hi=[(q,a)]) (cap : a≤5000)
    (g : Geometry) (wt : Nat → Nat) (law : Good g wt (R4.between 28 lo H))
    (positive : ∀ i,i<g.size → 0<g.height i) (unique : ((List.range g.size).map g.height).Nodup)
    (old new : Nat → Nat) (checked : rangeOK (checkAdd cases g wt q a old new) 0 n=true)
    (prev : Family cases n lo H old) : Family cases n hi H new := by
  intro i ix
  obtain ⟨p,h⟩:=Bool.and_eq_true_iff.mp (each supports i ix)
  let s:=cases i
  let cost:=subtotal g wt (model (upTo s.core) q a s.core.length s.inserted s.layers 3)
  have paid : Budget s.inserted s.layers 3 hi H (old i+cost) s.core :=
    budget_step s.core (fun d hd => of_decide_eq_true (List.all_eq_true.mp h d hd)) (of_decide_eq_true p) low order high depth single cap g wt law positive unique (Nat.le_refl _) (prev i ix)
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr (of_decide_eq_true (each checked i ix))) paid

end CoveringSystems.SavingLedger.RoughStage
