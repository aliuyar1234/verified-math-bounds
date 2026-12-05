import Std

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

def TriangleFree {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v w : Fin n, G.adj u v = true → G.adj v w = true → G.adj w u = false

def degree {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  (List.finRange n).countP (fun u => G.adj v u)

def IsIndep {n : Nat} (G : SimpleGraph n) (I : List (Fin n)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, G.adj u v = false

def weightSum {n : Nat} (w : Fin n → Nat) (S : List (Fin n)) : Nat :=
  S.foldl (fun acc v => acc + w v) 0

theorem weightSum_eq_sum {n : Nat} (w : Fin n → Nat) (S : List (Fin n)) :
    weightSum w S = (S.map w).sum := by
  suffices ∀ a : Nat, S.foldl (fun b v => b + w v) a = a + (S.map w).sum by
    simpa [weightSum] using this 0
  induction S with
  | nil => simp
  | cons v S ih => simp [ih, Nat.add_assoc]

@[simp] theorem weightSum_one {n : Nat} (S : List (Fin n)) :
    weightSum (fun _ => 1) S = S.length := by
  rw [weightSum_eq_sum]
  induction S with
  | nil => rfl
  | cons x xs ih => simp [ih, Nat.add_comm]
