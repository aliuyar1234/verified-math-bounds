import ReedConjecture.Hermite
namespace Reed.Hermite
open Std Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The integrated cubic used in the offer, with coefficients c_m/(m+1). -/
def integrated (d : Data K) (x y : K) :=
  d.t0+d.t1*(x+y)/2+d.t2*(x^2+x*y+y^2)/3+d.t3*(x^3+x^2*y+x*y^2+y^3)/4

theorem cubic_quadrature (d : Data K) (x y : K) :
    6*integrated d x y = triple d x+4*triple d ((x+y)/2)+triple d y := by
  unfold integrated triple
  grind

/-- Simpson's reciprocal-square error, with denominators cleared, is a fourth power.
This transfers the scalar Hermite sign to the exact bivariate triple offer. -/
theorem integrated_majorant (n : Node) (x y : K) (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hy : 0 ≤ y) (hy' : y ≤ 2/3) :
    1 ≤ integrated (data n) x y*(1-x)*(1-y) := by
  let d := data (K := K) n
  let m := (x+y)/2
  let A := 1-x
  let B := 1-y
  have hm : 0 ≤ m := by dsimp [m]; grind
  have hm' : m ≤ 2/3 := by dsimp [m]; grind
  have ex := (remainderSigns n x hx (by grind)).2.1 (by grind)
  have ey := (remainderSigns n y hy (by grind)).2.1 hy'
  have em := (remainderSigns n m hm (by grind)).2.1 hm'
  have wx := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := B)) (OrderedRing.sq_nonneg (a := A+B))
  have wy := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := A)) (OrderedRing.sq_nonneg (a := A+B))
  have wm := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := A)) (OrderedRing.sq_nonneg (a := B))
  have Sx := OrderedRing.mul_nonneg (show 0 ≤ triple d x*A^2-1 by exact OrderedAdd.sub_nonneg_iff.mpr ex) wx
  have Sy := OrderedRing.mul_nonneg (show 0 ≤ triple d y*B^2-1 by exact OrderedAdd.sub_nonneg_iff.mpr ey) wy
  have Sm := OrderedRing.mul_nonneg (show 0 ≤ triple d m*(1-m)^2-1 by exact OrderedAdd.sub_nonneg_iff.mpr em) wm
  have fourth := OrderedRing.sq_nonneg (a := (A-B)^2)
  have quad := cubic_quadrature d x y
  have id : (triple d x*A^2-1)*(B^2*(A+B)^2) + (triple d y*B^2-1)*(A^2*(A+B)^2)
      + 16*(triple d m*(1-m)^2-1)*(A^2*B^2)+((A-B)^2)^2 =
      (6*integrated d x y*A*B-6)*(A*B*(A+B)^2) := by
    rw [quad]; dsimp [m,A,B]; grind
  have pa : 0 < A := by dsimp [A]; grind
  have pb : 0 < B := by dsimp [B]; grind
  have wpos := OrderedRing.mul_pos (OrderedRing.mul_pos pa pb)
    (OrderedRing.sq_pos (a := A+B) (by grind))
  apply Classical.byContradiction
  intro hn
  have neg := OrderedRing.mul_pos (show 0 < 6-6*integrated d x y*A*B by change ¬1 ≤ integrated d x y*A*B at hn; grind) wpos
  grind

theorem reciprocal_offers (n : Node) (x : K) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    pair (data n) x ≤ 1/(1-x/2) ∧
    quartet (data n) x ≤ 1/((1-x/2)*(1-2*x/3)*(1-3*x/4)) := by
  obtain ⟨p,_,q⟩ := remainderSigns n x hx h1
  have a : 0 < 1-x/2 := by grind
  have b : 0 < 1-2*x/3 := by grind
  have c : 0 < 1-3*x/4 := by grind
  have prod := OrderedRing.mul_pos (OrderedRing.mul_pos a b) c
  constructor
  · have eq := Field.div_mul_cancel (x := (1:K)) (show 1-x/2 ≠ 0 by grind)
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos (show 0 < pair (data n) x-1/(1-x/2) by grind) a
    grind
  · have eq := Field.div_mul_cancel (x := (1:K)) (show (1-x/2)*(1-2*x/3)*(1-3*x/4) ≠ 0 by grind)
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos (show 0 < quartet (data n) x - 1/((1-x/2)*(1-2*x/3)*(1-3*x/4)) by grind) prod
    grind
end Reed.Hermite
