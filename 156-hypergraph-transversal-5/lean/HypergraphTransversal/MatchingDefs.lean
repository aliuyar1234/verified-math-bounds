import Std

namespace HypergraphTransversal.Matching

variable {α : Type u} [DecidableEq α]

def touch (v : α) (e : α × α) : Bool := v == e.1 || v == e.2

def ends (M : List (α × α)) : List α := M.flatMap (fun e => [e.1,e.2])

def samePair (p q : α × α) : Bool := p == q || (p.1 == q.2 && p.2 == q.1)

def external (M : List (α × α)) (e : α × α) : Bool :=
  !(ends M).contains e.1 || !(ends M).contains e.2

def MatchingIn (E M : List (α × α)) : Prop := M ⊆ E ∧ (ends M).Nodup

def IsMaximum (E M : List (α × α)) : Prop :=
  MatchingIn E M ∧ ∀ N, MatchingIn E N → N.length ≤ M.length

end HypergraphTransversal.Matching
