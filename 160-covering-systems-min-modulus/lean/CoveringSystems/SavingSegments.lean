import CoveringSystems.SavingAffine

namespace CoveringSystems.SavingLedger.RoughStage
open Census.Summary HeightAtoms

private theorem word_decreases {p h f F s S : Nat} (le : f≤F) (lt : s≤S) : word p h F S≤word p h f s := by
  unfold word; split
  · apply Nat.sub_le_sub_right; apply Nat.div_le_div_right; apply Nat.mul_le_mul_left
    apply Nat.sub_le_sub_left; unfold missing; exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ le) lt)
  · omega

private theorem inc_decreases (p a h r j : Nat) {old new : Nat → Nat} (larger : ∀ i,old i≤new i) :
    inc p a h r new j≤inc p a h r old j := by
  have cols (v : Nat) : col p h r new v≤col p h r old v := word_decreases (larger _) (larger _)
  have cs (i : Nat) : colSum (col p h r new) i≤colSum (col p h r old) i := by
    induction i with
    | zero => exact cols 0
    | succ i ih => exact Nat.add_le_add ih (cols _)
  unfold inc hingeWord; apply Nat.div_le_div_right
  have l:=Nat.mul_le_mul_left 10000 (cols (j+1))
  have t:=Nat.sub_le_sub_right (Nat.mul_le_mul_left 10000 (Nat.add_le_add (cs j) (cols (j+1)))) (a*W)
  omega

def chargedLines (F : Lines) (m : Nat) : Lines :=
  ⟨F.slope1,F.cost1+F.divisor*(m-1),F.slope2,F.cost2+F.divisor*(m-1),F.divisor*m⟩

private theorem divide_line (F : Lines) (m w v : Nat) (pos : 0<m)
    (H : min (F.slope1*w-F.cost1) (F.slope2*w-F.cost2)≤F.divisor*v) :
    let L:=chargedLines F m
    min (L.slope1*w-L.cost1) (L.slope2*w-L.cost2)≤L.divisor*(v/m) := by
  have R:=Nat.mod_lt v pos; have balance:=Nat.div_add_mod v m
  have unit := Nat.mul_le_mul_left F.divisor (show v%m≤m-1 by omega)
  have e : F.divisor*v=(F.divisor*m)*(v/m)+F.divisor*(v%m) := by
    calc
      _ = F.divisor*(m*(v/m)+v%m) := congrArg (F.divisor*·) balance.symm
      _ = _ := by rw [Nat.mul_add,Nat.mul_assoc]
  dsimp only [chargedLines]; omega

structure Piece where
  low : Nat
  high : Nat
  log : Nat
  second : Bool

def Piece.count (z : Piece) (base : Nat → Nat) (m : Nat) := base m+z.log*base (m/29)

def Piece.lines (z : Piece) (p a h r i limit : Nat) (base : Nat → Nat) :=
  chargedLines (formula p a h r (min i limit) (z.count base)) (r^(i+1))

def Piece.slope (z : Piece) (f : Lines) := if z.second then f.slope2 else f.slope1
def Piece.cost (z : Piece) (f : Lines) := if z.second then f.cost2 else f.cost1

def Piece.test (z : Piece) (g : Geometry) (p a h r i limit : Nat) (base : Nat → Nat) :=
  let F:=z.lines p a h r i limit base
  let l:=g.height z.low; let u:=g.height (z.high-1)
  decide (z.low<z.high ∧ z.high≤g.size ∧ u.log2≤z.log ∧ h*u≤2^70 ∧ F.slope1≤F.slope2) &&
    if z.second then decide ((F.slope2-F.slope1)*u+F.cost1≤F.cost2)
    else decide (F.cost2≤(F.slope2-F.slope1)*l+F.cost1)

def Piece.value (z : Piece) (mass : PrefixMass) (p a h r i limit : Nat) (base : Nat → Nat) :=
  let F:=z.lines p a h r i limit base
  affineMass mass z.low z.high (z.slope F) (z.cost F)

def layerDiv (p a r i : Nat) := ((10000-a)*Rough.den p)*r^(i+1)
def layerPrice (p a h r i limit : Nat) (base : Nat → Nat) (w : Nat) :=
  inc p a (h*w) r (envelope base w) (min i limit)/r^(i+1)

theorem Piece.sound (z : Piece) {g : Geometry} {wt : Nat → Nat} {mass : PrefixMass} (valid : mass.Valid g wt)
    (p a h r i limit : Nat) (base : Nat → Nat) (prime : 1<p) (cap : a≤5000) (rp : 0<r) (test : z.test g p a h r i limit base=true) :
    z.value mass p a h r i limit base≤layerDiv p a r i*spanSum (fun j => (wt j/g.height j)*layerPrice p a h r i limit base (g.height j)) z.low z.high := by
  let F:=z.lines p a h r i limit base
  obtain ⟨range,side⟩:=Bool.and_eq_true_iff.mp test
  obtain ⟨lu,hi,logs,hs,grow⟩:=of_decide_eq_true range
  apply affine_mass valid (Nat.le_of_lt lu) hi
  intro j left right
  let w:=g.height j
  have upper:=valid.order j (z.high-1) (by omega) (by omega)
  have lower:=valid.order z.low j left (by omega)
  have wp:=valid.positive j (by omega)
  have wl : w.log2≤z.log := Nat.le_trans ((Nat.le_log2 (by have := valid.positive (z.high-1) (by omega); omega)).2
      (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt wp)) upper)) logs
  have more (n : Nat) : envelope base w n≤z.count base n := Nat.add_le_add_left (Nat.mul_le_mul_right _ wl) _
  let v:=inc p a (h*w) r (z.count base) (min i limit)
  have Q:=formula_lower p a h r (min i limit) w (z.count base) prime cap (Nat.le_trans (Nat.mul_le_mul_left _ upper) hs)
  have paid := divide_line _ (r^(i+1)) w v (Nat.pow_pos rp) Q
  have small := Nat.div_le_div_right (c:=r^(i+1)) (inc_decreases p a (h*w) r (min i limit) more)
  change min (F.slope1*w-F.cost1) (F.slope2*w-F.cost2)≤F.divisor*(v/r^(i+1)) at paid
  have real := Nat.le_trans paid (Nat.mul_le_mul_left F.divisor small)
  change z.slope F*w≤F.divisor*layerPrice p a h r i limit base w+z.cost F
  change F.slope1≤F.slope2 at grow
  have E := Nat.sub_add_cancel grow
  have times : F.slope2*w=(F.slope2-F.slope1)*w+F.slope1*w := by rw [← Nat.add_mul,E]
  by_cases choice : z.second=true
  · simp only [choice,ite_true] at side
    have bound:=of_decide_eq_true side
    change (F.slope2-F.slope1)*g.height (z.high-1)+F.cost1≤F.cost2 at bound
    have mul:=Nat.mul_le_mul_left (F.slope2-F.slope1) upper
    simp only [Piece.slope,Piece.cost,choice,ite_true]; change min _ _≤F.divisor*layerPrice p a h r i limit base w at real
    dsimp only [w] at times ⊢; dsimp only [w] at real; omega
  · simp only [choice,Bool.false_eq_true,ite_false] at side
    have bound:=of_decide_eq_true side
    change F.cost2≤(F.slope2-F.slope1)*g.height z.low+F.cost1 at bound
    have mul:=Nat.mul_le_mul_left (F.slope2-F.slope1) lower
    simp only [Piece.slope,Piece.cost,choice,Bool.false_eq_true,ite_false]; change min _ _≤F.divisor*layerPrice p a h r i limit base w at real
    dsimp only [w] at times ⊢; dsimp only [w] at real; omega

end CoveringSystems.SavingLedger.RoughStage
