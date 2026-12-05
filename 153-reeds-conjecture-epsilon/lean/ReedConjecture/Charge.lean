import ReedConjecture.Curve
namespace Reed.Curve
open Std Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def phi (x : K) := x^2/(2-x)

private theorem phi_law (x : K) (h : x ≤ 1) : phi x*(2-x) = x^2 :=
  Field.div_mul_cancel (by grind)

theorem charge_monotone (x y : K) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : phi x ≤ phi y := by
  have ex := phi_law x (by grind)
  have ey := phi_law y hy
  have factor : (phi y-phi x)*(2-x)*(2-y) = (y-x)*(2*x+2*y-x*y) := by
    calc
      _ = phi y*(2-y)*(2-x)-phi x*(2-x)*(2-y) := by grind
      _ = _ := by rw [ex,ey]; grind
  have := OrderedRing.mul_nonneg hx (show 0 ≤ 2-y by grind)
  have pos := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ 2*x+2*y-x*y by grind)
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (OrderedRing.mul_pos (show 0 < phi x-phi y by grind)
    (show 0 < 2-x by grind)) (show 0 < 2-y by grind)
  grind

theorem charge_lipschitz (x y : K) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/4) :
    phi y-phi x ≤ y-x := by
  have ex := phi_law x (by grind)
  have ey := phi_law y (by grind)
  have factor : ((y-x)-(phi y-phi x))*(2-x)*(2-y) = (y-x)*(4-4*x-4*y+2*x*y) := by
    calc
      _ = (y-x)*(2-x)*(2-y)-phi y*(2-y)*(2-x)+phi x*(2-x)*(2-y) := by grind
      _ = _ := by rw [ex,ey]; grind
  have := OrderedRing.mul_nonneg hx (show 0 ≤ y by grind)
  have pos := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ 4-4*x-4*y+2*x*y by grind)
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (OrderedRing.mul_pos (show 0 < (phi y-phi x)-(y-x) by grind)
    (show 0 < 2-x by grind)) (show 0 < 2-y by grind)
  grind

/-- Substitution of the extremal triangle density t=r³ when s=r², with the positive part
of t−s². This form uses the actual overlap B as an input. -/
theorem triangle_substitution (r t B : K) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : t ≤ r^3) (hB : 0 ≤ B) (hB' : B ≤ r^2) (overlap : t-r^4 ≤ B) :
    smooth r ≤ r^2/2-t/6+r^2*phi (B/r^2)/6 := by
  let s := r^2
  let q := r-r^2
  let b := B/s
  have sp := OrderedRing.sq_pos (a := r) (by grind)
  have be : b*s = B := Field.div_mul_cancel (by dsimp [s]; grind)
  have b0 : 0 ≤ b := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos (show 0 < -b by grind) sp
    change b*r^2 = B at be
    grind
  have b1 : b ≤ 1 := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos (show 0 < b-1 by grind) sp
    change b*r^2 = B at be
    grind
  obtain ⟨q0,q1⟩ := overlapRange r (by grind) hr'
  change 0 ≤ q at q0
  change q ≤ 1/4 at q1
  have sPh : smooth r = s/2-r^3/6+s*phi q/6 := by
    have D : d r = 2-q := by dsimp [d,q]; grind
    have E := phi_law q (by grind)
    have D' : 0 < 6*d r := by grind
    have fr := Field.div_mul_cancel (x := r^2*(r-r^2)^2) (show 6*d r ≠ 0 by grind)
    have hh : r^2*(r-r^2)^2/(6*d r) = s*phi q/6 := by
      have prod : s*phi q/6*(6*d r) = r^2*(r-r^2)^2 := by
        calc
          _ = s*(phi q*(2-q)) := by rw [D]; grind
          _ = _ := by rw [E]
      apply Classical.byContradiction
      intro hn
      rcases LinearOrder.trichotomy (r^2*(r-r^2)^2/(6*d r)) (s*phi q/6) with less | eq | more
      · have := OrderedRing.mul_lt_mul_of_pos_right less D'; grind
      · exact hn eq
      · have := OrderedRing.mul_lt_mul_of_pos_right more D'; grind
    unfold smooth
    rw [hh]
  rw [sPh]
  change s/2-r^3/6+s*phi q/6 ≤ s/2-t/6+s*phi b/6
  by_cases hbq : q ≤ b
  · have h := charge_monotone q b q0 hbq b1
    have := OrderedRing.mul_nonneg (show 0 ≤ s by exact OrderedRing.sq_nonneg)
      (show 0 ≤ phi b-phi q by grind)
    grind
  · have lip := charge_lipschitz b q b0 (by grind) q1
    have hh := OrderedRing.mul_nonneg (show 0 ≤ s by exact OrderedRing.sq_nonneg)
      (show 0 ≤ (q-b)-(phi q-phi b) by grind)
    have qs : q*s = r^3-r^4 := by dsimp [q,s]; grind
    grind
end Reed.Curve
