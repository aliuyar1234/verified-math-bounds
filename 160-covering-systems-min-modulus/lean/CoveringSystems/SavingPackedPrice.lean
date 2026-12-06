import CoveringSystems.SavingShape

namespace CoveringSystems.SavingLedger.RoughStage
open Census.Summary HeightAtoms

def debits (p r : Nat) (basis : Nat → Nat) (v : Nat) : Nat × Nat :=
  let f:=13224/p/r^v
  let s:=13224/p^2/r^v
  (missing p (basis f) (basis s),missing p (basis (f/29)) (basis (s/29)))

def dataCheck (s : Sample) (p packet : Nat) :=
  rangeOK (fun v =>
    let pair:=debits p s.inserted (upTo s.core) v
    decide (field 40 packet (2*v)=pair.1 ∧ field 40 packet (2*v+1)=pair.2)) 0 5

def paidColumn (p width w packet j : Nat) :=
  if width*w≤2^70 then
    W*((width*w)*p^2-(field 40 packet (2*j)+w.log2*field 40 packet (2*j+1)))/Rough.den p-1
  else 0

def paidPrice (p a h r k packet w : Nat) :=
  let c:=paidColumn p h w packet
  let u0:=c 0;let u1:=c 1;let u2:=c 2;let u3:=c 3;let u4:=c 4
  let v0:=hingeWord a u0 u1
  let v1:=hingeWord a (u0+u1) u2
  let v2:=hingeWord a ((u0+u1)+u2) u3
  let v3:=hingeWord a (((u0+u1)+u2)+u3) u4
  ((List.range k).map (fun i => (if i=0 then v0 else if i=1 then v1 else if i=2 then v2 else v3)/r^(i+1))).sum

private theorem debit_expand (p f s x y k : Nat) :
    missing p (f+k*x) (s+k*y)=missing p f s+k*missing p x y := by
  unfold missing
  have eq : p*(f+k*x)+(s+k*y)=(p*f+s)+k*(p*x+y) := by
    simp only [Nat.mul_add]; rw [show p*(k*x)=k*(p*x) by ac_rfl]; omega
  rw [eq,Nat.mul_add]; congr 1; ac_rfl

theorem paid_eq (s : Sample) {p packet : Nat} (ok : dataCheck s p packet=true) (a w : Nat) :
    paidPrice p a s.core.length s.inserted s.layers packet w=model (upTo s.core) p a s.core.length s.inserted s.layers 3 w := by
  let f:=col p (s.core.length*w) s.inserted (envelope (upTo s.core) w)
  let c:=paidColumn p s.core.length w packet
  have E (i : Nat) (low : i<5) : c i=f i := by
    obtain ⟨l,r⟩:=of_decide_eq_true (each ok i low)
    dsimp only [c,paidColumn,f,col,word,envelope]
    rw [l,r,debit_expand]; rfl
  have cs (i : Nat) (hi : i<5) := E i hi
  unfold model price paidPrice
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  congr 1
  dsimp only [inc]
  have z:=cs 0 (by decide); have o:=cs 1 (by decide); have t:=cs 2 (by decide);have u:=cs 3 (by decide);have v:=cs 4 (by decide)
  by_cases a0 : i=0
  · subst i; change hingeWord a (c 0) (c 1)=hingeWord a (f 0) (f 1); rw [z,o]
  by_cases a1 : i=1
  · subst i; change hingeWord a (c 0+c 1) (c 2)=hingeWord a (f 0+f 1) (f 2); rw [z,o,t]
  by_cases a2 : i=2
  · subst i; change hingeWord a (c 0+c 1+c 2) (c 3)=hingeWord a (f 0+f 1+f 2) (f 3); rw [z,o,t,u]
  · simp only [ite_eq_right a0,ite_eq_right a1,ite_eq_right a2,Nat.min_eq_right (by omega : 3≤i)]
    change hingeWord a (c 0+c 1+c 2+c 3) (c 4)=hingeWord a (f 0+f 1+f 2+f 3) (f 4); rw [z,o,t,u,v]

def packedAdd (cases : Nat → Sample) (g : Geometry) (wt : Nat → Nat) (p a : Nat) (pack old new : Nat → Nat) (i : Nat) :=
  let s:=cases i
  dataCheck s p (pack i) && decide (new i≤old i+subtotal g wt (paidPrice p a s.core.length s.inserted s.layers (pack i)))

theorem packedAdds {cases g wt p a pack old new n} (ok : rangeOK (packedAdd cases g wt p a pack old new) 0 n=true) :
    rangeOK (checkAdd cases g wt p a old new) 0 n=true := by
  unfold rangeOK; apply List.all_eq_true.mpr
  intro i hi;have inRange : i<n := by have := (List.mem_range'_1.mp hi).2; omega
  obtain ⟨data,quote⟩:=Bool.and_eq_true_iff.mp (each ok i inRange)
  have prices:=funext (paid_eq (cases i) data a)
  change decide (_≤_+subtotal g wt _) = true at quote ⊢
  rwa [prices] at quote

end CoveringSystems.SavingLedger.RoughStage
