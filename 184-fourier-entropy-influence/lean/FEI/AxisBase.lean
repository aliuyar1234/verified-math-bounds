module

public import FEI.FairPivot

/-! A coordinate of a product, its complementary cube, and the two sections. -/
@[expose] public section
noncomputable section
namespace FEI
open Cube

@[reducible] def Axis : Cube → Type
  | unit => Empty
  | bit => Unit
  | pair a b => Axis a ⊕ Axis b

instance axisFin : (a : Cube) → Fintype (Axis a)
  | unit => inferInstanceAs (Fintype Empty)
  | bit => inferInstanceAs (Fintype Unit)
  | pair a b => @instFintypeSum _ _ (axisFin a) (axisFin b)

namespace Axis
variable {a : Cube}

def rest : {a : Cube} → Axis a → Cube
  | unit, i => nomatch i
  | bit, _ => unit
  | pair a b, .inl i => rest (a := a) i ⊗ᶜ b
  | pair a b, .inr i => a ⊗ᶜ rest (a := b) i

def split : {a : Cube} → (i : Axis a) → a.X ≃ Bool × i.rest.X
  | unit, i => nomatch i
  | bit, _ =>
    { toFun := fun x => (x,())
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  | pair a b, .inl i =>
    { toFun := fun (x,y) => ((split (a := a) i x).1,(split (a := a) i x).2,y)
      invFun := fun (z,x,y) => ((split (a := a) i).symm (z,x),y)
      left_inv := by rintro ⟨x,y⟩; simp
      right_inv := by rintro ⟨z,x,y⟩; simp }
  | pair a b, .inr i =>
    { toFun := fun (x,y) => ((split (a := b) i y).1,x,(split (a := b) i y).2)
      invFun := fun (z,x,y) => (x,(split (a := b) i).symm (z,y))
      left_inv := by rintro ⟨x,y⟩; simp
      right_inv := by rintro ⟨z,x,y⟩; simp }

def bias : {a : Cube} → Axis a → Law a → Bias
  | unit, i, _ => nomatch i
  | bit, _, p => p
  | pair a _, .inl i, (p,_) => bias (a := a) i p
  | pair _ b, .inr i, (_,q) => bias (a := b) i q

def law : {a : Cube} → (i : Axis a) → Law a → Law i.rest
  | unit, i, _ => nomatch i
  | bit, _, _ => ()
  | pair a _, .inl i, (p,q) => (law (a := a) i p,q)
  | pair _ b, .inr i, (p,q) => (p,law (a := b) i q)

def slice (i : Axis a) (f : Fn a) (z : Bool) : Fn i.rest :=
  fun x => f (i.split.symm (z,x))

def pull (i : Axis a) (f : Fn a) : Fn (bit ⊗ᶜ i.rest) :=
  mux (i.slice f false) (i.slice f true)

def set : {a : Cube} → Axis a → Pins a → Bool → Pins a
  | unit, i, _, _ => nomatch i
  | bit, _, some x, _ => some x
  | bit, _, none, z => some z
  | pair a _, .inl i, (r,s), z => (set (a := a) i r z,s)
  | pair _ b, .inr i, (r,s), z => (r,set (a := b) i s z)

end Axis
end FEI
