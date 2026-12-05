import Std

namespace HypergraphTransversal

structure Hypergraph (n : Nat) where
  edges : List (List (Fin n))
  nodup : ∀ e ∈ edges, e.Nodup

abbrev IndexedHypergraph := Hypergraph

def Uniform (H : Hypergraph n) (k : Nat) : Prop := ∀ e ∈ H.edges, e.length = k

def MinSize (H : Hypergraph n) (k : Nat) : Prop := ∀ e ∈ H.edges, k ≤ e.length

def IsTransversal (H : Hypergraph n) (T : List (Fin n)) : Prop :=
  ∀ e ∈ H.edges, ∃ v ∈ T, v ∈ e

def degree (H : Hypergraph n) (v : Fin n) : Nat :=
  H.edges.countP (fun e => v ∈ e)

def MaxDegree (H : Hypergraph n) (D : Nat) : Prop := ∀ v, degree H v ≤ D

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ v u, adj v u = adj u v
  loopless : ∀ v, adj v v = false

def neighbors (G : SimpleGraph n) (v : Fin n) := (List.finRange n).filter (G.adj v)

def graphDegree (G : SimpleGraph n) (v : Fin n) := (neighbors G v).length

def IsTotalDominating (G : SimpleGraph n) (T : List (Fin n)) : Prop :=
  ∀ v : Fin n, ∃ u ∈ T, G.adj v u = true

def potential (H : Hypergraph n) (w : Nat → Nat) :=
  ((List.finRange n).map (fun v => w (degree H v))).sum

def DegreeBound (k D denom : Nat) (w : Nat → Nat) : Prop :=
  ∀ {n} (H : Hypergraph n), Uniform H k → MaxDegree H D →
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ denom * T.length ≤ potential H w

def Deg4BaseFive := DegreeBound 5 4 6825 (fun i => [0,1365,1755,2100,2366][i]?.getD 0)

def Deg4BaseSix := DegreeBound 6 4 252 (fun i => [0,45,56,64,72][i]?.getD 0)

def AffineBound (k Q A B : Nat) : Prop :=
  ∀ {n} (H : Hypergraph n), MinSize H k →
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ Q * T.length ≤ A * n + B * H.edges.length

def HasTau (H : Hypergraph n) (b : Nat) : Prop :=
  (∃ T, T.Nodup ∧ IsTransversal H T ∧ T.length = b) ∧
  ∀ T, IsTransversal H T → b ≤ T.length

end HypergraphTransversal
