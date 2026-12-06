import CoveringSystems.SavingSegments
import CoveringSystems.SavingBatch
import CoveringSystems.CensusFastSuffix

namespace CoveringSystems.SavingLedger.RoughStage
open Census.Summary HeightAtoms

structure Cut where
  x : Nat
  y : Nat
  log : Nat

def chooseCut (g : Geometry) (p a h r i limit : Nat) (base : Nat → Nat) : Cut :=
  let log:=(g.height (g.size-1)).log2
  let F:=Piece.lines ⟨0,g.size,log,false⟩ p a h r i limit base
  let x:=boundary g.height F.slope2 F.cost2 12 (boundary g.height F.slope1 F.cost1 12 0 g.size) g.size
  let y:=boundary g.height (F.slope2-F.slope1) (F.cost2-F.cost1) 12 x g.size
  ⟨x,y,log⟩

def valueIf (z : Piece) (mass : PrefixMass) (p a h r i limit : Nat) (base : Nat → Nat) :=
  if z.low<z.high then z.value mass p a h r i limit base else 0

def testIf (z : Piece) (g : Geometry) (p a h r i limit : Nat) (base : Nat → Nat) :=
  decide (z.high≤z.low) || z.test g p a h r i limit base

def cutOK (c : Cut) (g : Geometry) (p a h r i limit : Nat) (base : Nat → Nat) :=
  decide (c.x≤c.y ∧ c.y≤g.size) && testIf ⟨c.x,c.y,c.log,true⟩ g p a h r i limit base &&
    testIf ⟨c.y,g.size,c.log,false⟩ g p a h r i limit base

def cutValue (c : Cut) (g : Geometry) (mass : PrefixMass) (p a h r i limit : Nat) (base : Nat → Nat) :=
  (valueIf ⟨c.x,c.y,c.log,true⟩ mass p a h r i limit base+valueIf ⟨c.y,g.size,c.log,false⟩ mass p a h r i limit base)/layerDiv p a r i

private theorem cut_bound (c : Cut) {g : Geometry} {wt : Nat → Nat} {mass : PrefixMass} (valid : mass.Valid g wt)
    (p a h r i limit : Nat) (base : Nat → Nat) (prime : 1<p) (cap : a≤5000) (rp : 0<r) (test : cutOK c g p a h r i limit base=true) :
    cutValue c g mass p a h r i limit base≤cumul (fun j => (wt j/g.height j)*layerPrice p a h r i limit base (g.height j)) g.size := by
  obtain ⟨left,t2⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨range,t1⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨xy,yn⟩:=of_decide_eq_true range
  let D:=layerDiv p a r i
  let f:=fun j => (wt j/g.height j)*layerPrice p a h r i limit base (g.height j)
  have piece (z : Piece) (ok : testIf z g p a h r i limit base=true) :
      valueIf z mass p a h r i limit base≤D*spanSum f z.low z.high := by
    by_cases non : z.low<z.high
    · have prove := (Bool.or_eq_true_iff.mp ok).resolve_left (by simp [Nat.not_le.mpr non])
      rw [valueIf,ite_eq_left non]; exact z.sound valid p a h r i limit base prime cap rp prove
    · simp [valueIf,non]
  have l:=piece _ t1; have u:=piece _ t2
  let L:=valueIf ⟨c.x,c.y,c.log,true⟩ mass p a h r i limit base
  let U:=valueIf ⟨c.y,g.size,c.log,false⟩ mass p a h r i limit base
  change L≤D*spanSum f c.x c.y at l;change U≤D*spanSum f c.y g.size at u
  have F:=Nat.add_le_add l u; rw [←Nat.mul_add] at F
  have m:=cumul_mono f xy;have n:=cumul_mono f yn
  have s : spanSum f c.x c.y+spanSum f c.y g.size≤cumul f g.size := by unfold spanSum; omega
  have positive : 0<D := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))) (Nat.pow_pos rp)
  have T:=Nat.div_le_div_right (c:=D) (Nat.le_trans F (Nat.mul_le_mul_left D s))
  rwa [Nat.mul_div_cancel_left _ positive] at T

private theorem exchange (xs ys : List Nat) (weight : Nat → Nat) (f : Nat → Nat → Nat) :
    (xs.map (fun x => (ys.map (fun y => weight y*f x y)).sum)).sum=(ys.map (fun y => weight y*(xs.map (fun x => f x y)).sum)).sum := by
  have add (l : List Nat) (a b : Nat → Nat) : (l.map (fun t => a t+b t)).sum=(l.map a).sum+(l.map b).sum := by
    induction l with
    | nil => rfl
    | cons h t ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.mul_zero]
    induction ys with
    | nil => rfl
    | cons h t ih => simpa only [List.map_cons, List.sum_cons, Nat.zero_add] using ih
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add,add]

def fastCost (g : Geometry) (mass : PrefixMass) (s : Sample) (p a : Nat) :=
  ((List.range s.layers).map (fun i => cutValue (chooseCut g p a s.core.length s.inserted i 3 (upTo s.core))
    g mass p a s.core.length s.inserted i 3 (upTo s.core))).sum/FixedLaw.scale

def fastOK (g : Geometry) (s : Sample) (p a : Nat) :=
  (List.range s.layers).all (fun i => cutOK (chooseCut g p a s.core.length s.inserted i 3 (upTo s.core))
    g p a s.core.length s.inserted i 3 (upTo s.core))

theorem fast_stage_bound {g : Geometry} {wt : Nat → Nat} {mass : PrefixMass} (valid : mass.Valid g wt)
    (s : Sample) (p a : Nat) (prime : 1<p) (cap : a≤5000) (rp : 0<s.inserted) (ok : fastOK g s p a=true) :
    fastCost g mass s p a≤subtotal g wt (model (upTo s.core) p a s.core.length s.inserted s.layers 3) := by
  let I:=List.range s.layers; let J:=List.range g.size;let weights:=fun j => wt j/g.height j
  let f:=fun i j => layerPrice p a s.core.length s.inserted i 3 (upTo s.core) (g.height j)
  have bound (i : Nat) (hi : i∈I) := cut_bound _ valid p a s.core.length s.inserted i 3 (upTo s.core) prime cap rp (List.all_eq_true.mp ok i hi)
  have total (xs : List Nat) (u v : Nat → Nat) (H : ∀ i∈xs,u i≤v i) : (xs.map u).sum≤(xs.map v).sum := by
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons i xs ih => exact Nat.add_le_add (H i (by simp)) (ih (fun t ht => H t (by simp [ht])))
  have B:=total I _ _ bound
  simp only [cumul_eq] at B
  apply Nat.div_le_div_right
  apply Nat.le_trans B
  change (I.map (fun i => (J.map (fun j => weights j*f i j)).sum)).sum≤_
  rw [exchange]; exact Nat.le_refl _

def fastAdd (cases : Nat → Sample) (g : Geometry) (mass : PrefixMass) (q a : Nat) (old new : Nat → Nat) (i : Nat) :=
  fastOK g (cases i) q a && decide (new i≤old i+fastCost g mass (cases i) q a)

theorem fast_adds {cases : Nat → Sample} {n q a : Nat} (supports : rangeOK (checkSubjects cases) 0 n=true)
    {g : Geometry} {wt : Nat → Nat} {mass : PrefixMass} (valid : mass.Valid g wt) (prime : 1<q) (cap : a≤5000)
    {old new : Nat → Nat} (checked : rangeOK (fastAdd cases g mass q a old new) 0 n=true) : rangeOK (checkAdd cases g wt q a old new) 0 n=true := by
  unfold rangeOK; apply List.all_eq_true.mpr
  intro i hi;have index : i<n := by have := (List.mem_range'_1.mp hi).2; omega
  obtain ⟨ok,paid⟩:=Bool.and_eq_true_iff.mp (each checked i index)
  have rp:=of_decide_eq_true (Bool.and_eq_true_iff.mp (each supports i index)).1
  exact decide_eq_true (Nat.le_trans (of_decide_eq_true paid) (Nat.add_le_add_left (fast_stage_bound valid _ q a prime cap rp ok) _))

end CoveringSystems.SavingLedger.RoughStage
