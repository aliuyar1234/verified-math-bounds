import Grothendieck.LineTables

open Finset
namespace Grothendieck.Harmonic

def listDot (v : ℕ) : List ℤ → List ℕ → ℤ
  | x::xs,y::ys => x*Radial.columnDigit y v+listDot v xs ys
  | _,_ => 0

private theorem listDot_ofFn (v n : ℕ) (x : Fin n → ℤ) (y : Fin n → ℕ) :
    listDot v (List.ofFn x) (List.ofFn y)=∑ i, x i*Radial.columnDigit (y i) v := by
  induction n with
  | zero => simp [listDot]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,listDot,ih,Fin.sum_univ_succ]

private theorem tableList {α : Type} (a : Array α) (z : α) {n : ℕ} (h : a.size=n) :
    a.toList=List.ofFn (fun j : Fin n => a[j.val]?.getD z) := by
  subst n
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp

def listProjection (N v : ℕ) (cols : Array ℤ) (right : Array ℕ) :=
  listDot v cols.toList right.toList+fastOffset N

theorem listProjection_eq (N v : ℕ) (cols : Array ℤ) (right : Array ℕ)
    (hc : cols.size=96) (hr : right.size=96) :
    listProjection N v cols right=columnSum N cols right v := by
  rw [listProjection,tableList cols 0 hc,tableList right 0 hr,listDot_ofFn,columnSum,sumIndices_eq]
  rw [← Fin.sum_univ_eq_sum_range]

def listLine (N m v h count : ℕ) (cols : Array ℤ) (right : Array ℕ) : ℤ :=
  let r := (v+1).ascFactorial h
  fastLine m r (2*r.log2.div2) count 0 m.factorial (listProjection N v cols right)

theorem listLine_eq (N m v h count : ℕ) (cols : Array ℤ) (right : Array ℕ)
    (hc : cols.size=96) (hr : right.size=96) :
    listLine N m v h count cols right=sampledLine N m v h count cols right := by
  rw [listLine,sampledLine,listProjection_eq _ _ _ _ hc hr]

end Grothendieck.Harmonic
