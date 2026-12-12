module

public import FEI.AxisBase

/-! An ordered list of coordinates extracted from a cube. At each step
either bijection of a bit is allowed, so inputs may change orientation. -/
@[expose] public section
noncomputable section
namespace FEI
open Cube

inductive Relabel : Cube → Cube → Type
  | empty {a : Cube} (h : ∀ x : a.X, x = a.nil) : Relabel a unit
  | snoc {a b : Cube} (i : Axis a) (r : Relabel i.rest b) (p : Bool ≃ Bool) :
      Relabel a (b ⊗ᶜ bit)

namespace Relabel
variable {a b : Cube}

def e : {a b : Cube} → Relabel a b → (b.X ≃ a.X)
  | _, _, .empty h =>
      { toFun := fun _ => Cube.nil _
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun x => (h x).symm }
  | _, _, .snoc i r p =>
      { toFun := fun x => i.split.symm (p x.2, r.e x.1)
        invFun := fun x => (r.e.symm (i.split x).2,p.symm (i.split x).1)
        left_inv := by rintro ⟨x,z⟩; simp
        right_inv := by intro x; simp }

theorem snoc_apply (i : Axis a) (r : Relabel i.rest b) (p : Bool ≃ Bool)
    (x : b.X) (z : Bool) : (snoc i r p).e (x,z) = i.split.symm (p z, r.e x) := rfl

end Relabel
end FEI
