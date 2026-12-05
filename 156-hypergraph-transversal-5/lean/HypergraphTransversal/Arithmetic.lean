import HypergraphTransversal.Certificates
import HypergraphTransversal.Weights

namespace HypergraphTransversal
namespace Arithmetic

open Profiles

/-- Twice Equation (1), with the marginal weights taken from the full table.
    The factor of two also covers the half-integral six-uniform threshold. -/
def ExactPayment (r : Row) (scale : Nat) (w : Nat → Nat) : Prop :=
  let step := w r.D - w (r.D-1)
  let previous := w (r.D-1) - w (r.D-2)
  let M := r.D*(r.k-1)
  step = r.step*scale ∧
  2*(r.denom*scale) = 2*(w r.D + M*step) + (M+2-r.t)*(previous-step)

theorem payment_identities :
    ExactPayment elementary4 19 elementaryWeight ∧
    ExactPayment elementary5 1 elementaryWeight ∧
    ExactPayment five5 7 fiveWeight ∧
    ExactPayment six5 228 sixWeight ∧
    ExactPayment six6 4 sixWeight := by
  unfold ExactPayment
  decide

/-- Index zero denotes the first increment, from degree zero to degree one. -/
def Marginals (k : Nat) (w : Nat → Nat) : Prop :=
  (∀ i : Fin k, 0 < w (i.val+1) - w i) ∧
  ∀ i j : Fin k, i.val ≤ j.val → w (j.val+1) - w j ≤ w (i.val+1) - w i

theorem positive_nonincreasing_increments :
    Marginals 5 elementaryWeight ∧ Marginals 5 fiveWeight ∧ Marginals 6 sixWeight := by
  unfold Marginals
  decide

/-- With vertex and edge coefficients A/Q and B/Q, respectively, the
    endpoint is (A+B)/Q = w(k)/den = topNum/topDen. The last identity
    is the exact payment for deleting a vertex of degree k+1. -/
def AffineIdentities (k den Q A B topNum topDen : Nat) (w : Nat → Nat) : Prop :=
  0 < A ∧ 0 < B ∧
  (A+B)*den = Q*w k ∧ (A+B)*topDen = Q*topNum ∧
  k*B*den = Q*(den-w k) ∧ A+(k+1)*B = Q

theorem affine_coefficient_identities :
    AffineIdentities 5 1995 1425 369 176 109 285 elementaryWeight ∧
    AffineIdentities 5 129675 92625 23373 11542 6983 18525 fiveWeight ∧
    AffineIdentities 6 675108 1012662 226387 112325 56452 168777 sixWeight := by
  unfold AffineIdentities
  decide

theorem exact_weight_arithmetic :
    (ExactPayment elementary4 19 elementaryWeight ∧
     ExactPayment elementary5 1 elementaryWeight ∧ ExactPayment five5 7 fiveWeight ∧
     ExactPayment six5 228 sixWeight ∧ ExactPayment six6 4 sixWeight) ∧
    (Marginals 5 elementaryWeight ∧ Marginals 5 fiveWeight ∧ Marginals 6 sixWeight) ∧
    (AffineIdentities 5 1995 1425 369 176 109 285 elementaryWeight ∧
     AffineIdentities 5 129675 92625 23373 11542 6983 18525 fiveWeight ∧
     AffineIdentities 6 675108 1012662 226387 112325 56452 168777 sixWeight) :=
  ⟨payment_identities,positive_nonincreasing_increments,affine_coefficient_identities⟩

end Arithmetic
end HypergraphTransversal
