import HypergraphTransversal.Counting
import HypergraphTransversal.Profiles

namespace HypergraphTransversal

def highList (H : Hypergraph n) (D : Nat) :=
  (List.finRange n).filter (fun v => degree H v == D)

@[simp] theorem mem_highList {H : Hypergraph n} {v D} : v ∈ highList H D ↔ degree H v = D := by
  simp [highList, List.mem_finRange]

def share (H : Hypergraph n) (x y : Fin n) : Bool :=
  decide (x ≠ y) && H.edges.any (fun e => decide (x ∈ e) && decide (y ∈ e))

@[simp] theorem share_eq_true {H : Hypergraph n} {x y} :
    share H x y = true ↔ x ≠ y ∧ ∃ e ∈ H.edges, x ∈ e ∧ y ∈ e := by
  simp [share]

theorem share_symm (H : Hypergraph n) (x y : Fin n) : share H x y = share H y x := by
  apply Bool.eq_iff_iff.mpr
  simp only [share_eq_true, ne_comm (a := x), and_comm (a := x ∈ _)]

def neighborCount (H : Hypergraph n) (x : Fin n) :=
  ((List.finRange n).filter (share H x)).length

def repeats (H : Hypergraph n) (k D : Nat) (x : Fin n) :=
  D*(k-1)-neighborCount H x

structure LiftWeights (r : Profiles.Row) (scale prev : Nat) (w : Nat → Nat) : Prop where
  zero : w 0 = 0
  top : w r.D = r.weight * scale
  marginal : ∀ i j, i ≤ j → j ≤ r.D →
    w i + (r.step*scale)*(j-i) + (prev-r.step*scale)*(j-i) ≤
      w j + (if i < j ∧ j = r.D then prev-r.step*scale else 0)
  price : 2*(r.denom*scale) ≤ 2*(w r.D + (r.step*scale)*(r.D*(r.k-1))) +
    (r.D*(r.k-1)+2-r.t)*(prev-r.step*scale)

end HypergraphTransversal
