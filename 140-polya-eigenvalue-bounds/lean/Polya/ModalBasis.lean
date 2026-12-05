import Polya.GlobalSupport

namespace Polya.GramReplay

/-- Coordinate in the one-variable or symmetric two-variable polynomial
basis. Distinct groups store different physical moments. -/
structure Slot where
  group : ℕ
  degree : ℕ
  second : ℕ
  tensor : Bool
deriving DecidableEq

private def linearSlots (g degree : ℕ) : List Slot :=
  (List.range (degree+1)).map fun i=>⟨g,i,0,false⟩

private def tensorSlots (g width : ℕ) (keep : ℕ → ℕ → Bool) : List Slot :=
  (List.range (width+1)).flatMap fun i=>
    (((List.range (width+1)).filter fun j=>decide (i≤j) && keep i j).map fun j=>⟨g,i,j,true⟩)

def localSlots (D : ℕ) : List Slot :=
  linearSlots 0 0 ++ linearSlots 1 (2*D+1) ++
  (List.range 4).flatMap (fun g=>tensorSlots (2+g) D fun _ _=>true) ++
  (linearSlots 6 D).reverse ++ linearSlots 7 0

def globalSlots (D : ℕ) : List Slot :=
  linearSlots 0 (2*D+2) ++ tensorSlots 1 (2*D+2) (fun i j=>decide (i+j≤2*D+2)) ++
    linearSlots 2 0 ++ linearSlots 3 0

/-- Coefficient of shifted Legendre mode i in the monomial of degree m. -/
def modeCoeff (m i : ℕ) : ℚ := if i≤m then
  ((2*i+1)*m.factorial^2:ℕ)/(((m-i).factorial*(m+i+1).factorial:ℕ):ℚ) else 0

def slotCoeff (v w : Slot) : ℚ :=
  if v.group ≠ w.group then 0 else
    if v.tensor then modeCoeff v.degree w.degree*modeCoeff v.second w.second+
      (if w.degree=w.second then 0 else modeCoeff v.degree w.second*modeCoeff v.second w.degree)
    else modeCoeff v.degree w.degree

/-- Comparing scaled integer rows with rational coefficients avoids any
trust in the basis conversion used to prepare a certificate. -/
def canonicalRows (b : Basis) (slots : List Slot) : Bool :=
  b.rows.length==slots.length && (List.zip b.rows slots).all fun (terms,w)=>
    let actual := terms.map fun (j,c)=>(j,(c:ℚ))
    let expected := slots.zipIdx.filterMap fun (v,j)=>
      let c := (b.scale:ℚ)*slotCoeff v w
      if c=0 then none else some (j,c)
    actual==expected

end Polya.GramReplay

