import CrossingLemma.Sum

namespace CrossingLemma

structure Face where
  y : Nat
  x : Nat
  holes : Nat
  deriving DecidableEq

def faceCharge (A B C : Q) (f : Face) : Q := A*f.y+B*f.x-C+C*f.holes

structure EulerIncidences (faces : List Face) (n e X components : Q) : Prop where
  sides : total faces (fun f => (f.y : Q)) = 2*e+4*X
  corners : total faces (fun f => (f.x : Q)) = 2*e
  faceCount : (faces.length : Q) = e+X-n+1+components
  excessBoundaries : total faces (fun f => (f.holes : Q)) = components-1

theorem euler_charge_identity {fs n e X c} (D : EulerIncidences fs n e X c) (A B C : Q) :
    total fs (faceCharge A B C) = C*(n-2)+(2*A+2*B-C)*e+(4*A-C)*X := by
  have aux (l : List Face) : total l (faceCharge A B C) =
      A*total l (fun f => (f.y : Q)) + B*total l (fun f => (f.x : Q)) -
      C*l.length + C*total l (fun f => (f.holes : Q)) := by
    induction l with
    | nil => simp [total]; grind
    | cons x xs ih => simp only [total_cons, List.length_cons, faceCharge]; rw [ih]; grind
  rw [aux,D.sides,D.corners,D.excessBoundaries,D.faceCount]; grind

/-- Local geometry of the rail and wedge transfers in a pentagram-free drawing.
The second parameter is total receipts minus total payments at this face. -/
inductive RailCase (f : Face) (net : Q) : Prop where
  | holes : 1 ≤ (f.holes : Q) → -(f.y : Q) ≤ net → RailCase f net
  | emptyTriangle : (f.y : Q) = 3 → (f.x : Q) = 0 → 3*(2/3 : Q) ≤ net → RailCase f net
  | oneTriangle : (f.y : Q) = 3 → (f.x : Q) = 1 → 1 ≤ net → RailCase f net
  | otherTriangle : (f.y : Q) = 3 → 2 ≤ (f.x : Q) → 0 ≤ net → RailCase f net
  | relay : (f.y : Q) = 4 → (f.x : Q) = 0 → 0 ≤ net → RailCase f net
  | oneQuad : (f.y : Q) = 4 → (f.x : Q) = 1 → -2 ≤ net → RailCase f net
  | otherQuad : (f.y : Q) = 4 → 2 ≤ (f.x : Q) → -(4-(f.x : Q)) ≤ net → RailCase f net
  | emptyPentagon : (f.y : Q) = 5 → (f.x : Q) = 0 → -4 ≤ net → RailCase f net
  | otherPentagon : (f.y : Q) = 5 → 1 ≤ (f.x : Q) → -5 ≤ net → RailCase f net
  | large : 6 ≤ (f.y : Q) → -(f.y : Q) ≤ net → RailCase f net

theorem rail_budget {f net} (h : RailCase f net) : 0 ≤ faceCharge 3 1 11 f + net := by
  unfold faceCharge
  have lift (a b : Nat) (h : a ≤ b) := Rat.natCast_le_natCast.mpr h
  have hx := lift 0 f.x (Nat.zero_le _)
  have hy := lift 0 f.y (Nat.zero_le _)
  have hh := lift 0 f.holes (Nat.zero_le _)
  cases h <;> grind [Rat.natCast_le_natCast]

/-- The drawing supplies the Euler incidences, the local geometry and a
conserved transfer ledger. Faces with identical dimensions can have distinct entries. -/
structure TwoPlaneFaces (n e X : Q) where
  faces : List Nat
  face : Nat → Face
  components : Q
  euler : EulerIncidences (faces.map face) n e X components
  transfer : Nat → Nat → Q
  localCase : ∀ i ∈ faces, RailCase (face i)
    (total faces (fun j => transfer j i)-total faces (transfer i))

theorem weighted_two_plane {n e X} (D : TwoPlaneFaces n e X) : 3*e-11*(n-2) ≤ X := by
  have hp := total_nonneg D.faces fun i hi => rail_budget (D.localCase i hi)
  have he := euler_charge_identity D.euler 3 1 11
  have aux (l : List Nat) : total l (fun i => faceCharge 3 1 11 (D.face i)+
        (total D.faces (fun j => D.transfer j i)-total D.faces (D.transfer i))) =
      total (l.map D.face) (faceCharge 3 1 11) +
        total l (fun i => total D.faces (fun j => D.transfer j i))-total l (fun i => total D.faces (D.transfer i)) := by
    induction l with
    | nil => simp; grind
    | cons x xs ih => simp only [total_cons,List.map_cons]; rw [ih]; grind
  have cancel := total_swap D.faces D.faces D.transfer
  rw [aux,he] at hp; grind

/-- BK deletion counts, packing incidences and the crossings of the auxiliary drawing. -/
structure BKPackingHypothesis (n m X : Q) where
  A : Nat
  B : Nat
  C : Nat
  U : Nat
  P : Nat
  H : Nat
  L : Nat
  T : Nat
  residualX : Q
  auxiliaryX : Q
  count : m = 5*(n-2)+A+B+C
  tiles : 3*(P : Q)+4*H+4*C+T ≤ 2*(n-2)
  fourDeletes : (B : Q) ≤ C+(H : Q)+4*L+2*T
  deletionCost : residualX+5*A+4*B+9*C+3*U ≤ X
  localSurgery : auxiliaryX ≤ residualX+4*C-2*((P : Q)+H)
  faces : TwoPlaneFaces (n+C) (5*(n-2)-2*C-U+L+5*C-P-H) auxiliaryX

theorem packing_slack_identity (N A B C U P H L T : Q) :
    (5*A+4*B+9*C+3*U + 3*(5*N-2*C-U+L+5*C-P-H)-11*(N+C)-4*C+2*(P+H)) -
      (25/6*(5*N+A+B+C)-35/2*N) =
    5/6*A+H/6+7/3*L+(C+H+4*L+2*T-B)/6+(2*N-3*P-4*H-4*C-T)/3 := by grind

theorem sparse_packing {n m X} (D : BKPackingHypothesis n m X) :
    25/6*m-35/2*(n-2) ≤ X := by
  have hf := weighted_two_plane D.faces
  have h₁ := D.tiles; have h₂ := D.fourDeletes
  have h₃ := D.deletionCost; have h₄ := D.localSurgery
  have nonneg (k : Nat) : (0 : Q) ≤ k := by exact_mod_cast Nat.zero_le k
  have := nonneg D.A; have := nonneg D.H; have := nonneg D.L
  rw [D.count]; grind

inductive SparseDrawingInput (n m X : Q) : Prop where
  | low : m ≤ 5*(n-2) → 7/3*m-25/3*(n-2) ≤ X → SparseDrawingInput n m X
  | packed : BKPackingHypothesis n m X → SparseDrawingInput n m X

theorem prtt_conjecture_5_7 {n m X} (D : SparseDrawingInput n m X) :
    25/6*m-35/2*(n-2) ≤ X := by
  cases D with
  | low hm h => grind
  | packed d => exact sparse_packing d

theorem four_plane_deduction {n m X r R : Q} (residual : SparseDrawingInput n r R)
    (cap : r ≤ 6*(n-2)) (removed : R+5*(m-r) ≤ X) :
    5*m-45/2*(n-2) ≤ X := by have := prtt_conjecture_5_7 residual; grind

end CrossingLemma
