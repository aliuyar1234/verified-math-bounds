import CrossingLemma.FivePlaneBudget
namespace CrossingLemma
namespace FivePlane

theorem weighted_euler {fs n e X c} (D : EulerIncidences fs n e X c) (η : Q) :
    total fs (faceCharge (1+η) (1-η) 4) = 4*(n-2)+4*η*X := by
  rw [euler_charge_identity D]; grind

theorem rail_euler {fs n e X c} (D : EulerIncidences fs n e X c) :
    total fs (faceCharge 3 1 11) = 11*(n-2)-3*e+X := by
  rw [euler_charge_identity D]; grind

def available (a w η : Q) (x y sides : Nat) :=
  (x : Q)*(1-η-a)+(y : Q)*(1+η-w)-4+(sides : Q)*w

/-- All paying side occurrences of a long face can receive this amount
simultaneously. The proof uses only the distinct tail corner per occurrence. -/
theorem long_face_donation {a w η : Q} {x y sides : Nat}
    (corners : sides ≤ x) (long : 5 ≤ y) (X : 0 ≤ 1-η-a) (Y : 0 ≤ 1+η-w) (P : 0 ≤ pentagon w η) :
    (sides : Q)*(1-η-a+w) ≤ available a w η x y sides := by
  have xc := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr corners) X
  have yc := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr long) Y
  unfold available pentagon at *; grind

def quadCorners : Nat → Nat | 1 => 2 | 2 => 3 | _ => 4
def quadShare (a w η : Q) (k : Nat) := available a w η (quadCorners k) 4 k / k

theorem quad_donation {a w η : Q} {x k : Nat} (sides : 0 < k) (corners : quadCorners k ≤ x)
    (X : 0 ≤ 1-η-a) : (k : Q)*quadShare a w η k ≤ available a w η x 4 k := by
  have xc := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr corners) X
  have nk : (k : Q) ≠ 0 := by exact_mod_cast Nat.ne_of_gt sides
  have e := Rat.div_mul_cancel (a := available a w η (quadCorners k) 4 k) nk
  unfold quadShare; rw [Rat.mul_comm (k : Q), e]; unfold available; grind

theorem quad_shares (a w η : Q) :
    quadShare a w η 1 = 2*(1-η-a)+4*η-3*w ∧
    quadShare a w η 2 = (3*(1-η-a)+4*η-2*w)/2 ∧
    quadShare a w η 3 = (4*(1-η-a)+4*η-w)/3 ∧
    quadShare a w η 4 = 1-a := by
  unfold quadShare available; simp [quadCorners]; grind

/-- Up to three uncancelled side payments at a 2-triangle with a real
charging side. Distinct case counts 3, 2 and 1 give u, v and z. -/
theorem triangle_shares (a w η : Q) :
    weak a w η = 1+η-2*a-3*side a w η ∧
    multi a w η = 1+η-2*a-2*side a w η ∧
    strong a w η = 1+η-2*a-side a w η := by unfold strong multi weak generic; grind
end FivePlane
end CrossingLemma
