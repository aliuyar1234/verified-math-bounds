import Init
namespace Reed.Pairing
open Std Lean.Grind
variable {V : Type} [DecidableEq V]

/-- Histories are stored newest first. The first coordinate of each pair was processed first. -/
inductive Trace (adj : V → V → Bool) :
    List V → List V → List V → List (V × V) → Prop where
  | start : Trace adj [] [] [] []
  | newPart {xs u heads pairs} (v : V) : Trace adj xs u heads pairs →
      (∀ a ∈ u, adj v a = false) →
      Trace adj (v::xs) (v::u) (v::heads) pairs
  | pair {xs u heads pairs} (v a : V) : Trace adj xs u heads pairs →
      a ∈ u → adj v a = true →
      Trace adj (v::xs) (u.erase a) heads ((a,v)::pairs)

structure Parts (V : Type) where
  singles : List V
  heads : List V
  pairs : List (V × V)

def greedy (adj : V → V → Bool) : List V → Parts V
  | [] => ⟨[],[],[]⟩
  | v::xs =>
    let p := greedy adj xs
    match p.singles.find? (adj v) with
    | none => ⟨v::p.singles,v::p.heads,p.pairs⟩
    | some a => ⟨p.singles.erase a,p.heads,(a,v)::p.pairs⟩

theorem greedy_trace (adj : V → V → Bool) (xs : List V) :
    let p := greedy adj xs
    Trace adj xs p.singles p.heads p.pairs := by
  induction xs with
  | nil => exact .start
  | cons v xs ih =>
    simp only [greedy]
    split
    next h => exact .newPart v ih (by simpa using List.find?_eq_none.mp h)
    next a h => exact .pair v a ih (List.mem_of_find?_eq_some h) (List.find?_some h)

variable {adj : V → V → Bool} {xs u hs : List V} {ps : List (V × V)}

theorem Trace.subset (t : Trace adj xs u hs ps) : ∀ a ∈ u, a ∈ xs := by
  induction t with
  | start => simp
  | newPart v _ _ ih => grind
  | pair v a _ _ _ ih =>
    intro b hb
    exact .tail _ (ih b (List.mem_of_mem_erase hb))

theorem Trace.independent (t : Trace adj xs u hs ps) (hd : xs.Nodup) :
    u.Pairwise (fun a b => a ≠ b ∧ adj a b = false) := by
  induction t with
  | start => exact .nil
  | newPart v t none ih =>
    obtain ⟨hnot,hd⟩ := List.nodup_cons.mp hd
    exact .cons (fun a ha => ⟨fun h => hnot (h ▸ t.subset a ha),none a ha⟩) (ih hd)
  | pair v a t _ _ ih => exact List.Pairwise.erase a (ih (List.nodup_cons.mp hd).2)

def IndependenceBound (adj : V → V → Bool) (W : Nat) :=
  ∀ s : List V, s.Pairwise (fun a b => a ≠ b ∧ adj a b = false) → s.length ≤ W

theorem Trace.counts (t : Trace adj xs u hs ps) :
    xs.length = u.length + 2*ps.length ∧ hs.length = u.length+ps.length := by
  induction t with
  | start => exact ⟨rfl,rfl⟩
  | newPart _ _ _ ih => simp only [List.length_cons]; omega
  | pair v a t ha _ ih =>
    have hp := List.length_pos_of_mem ha
    simp only [List.length_cons,List.length_erase_of_mem ha]
    omega

theorem prefixCount {W : Nat} (bound : IndependenceBound adj W)
    (t : Trace adj xs u hs ps) (hd : xs.Nodup) :
    2*hs.length ≤ xs.length+W := by
  have := t.counts
  have := bound u (t.independent hd)
  omega

section
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def mass (a : V → K) : List V → K
  | [] => 0
  | v::l => a v + mass a l

theorem eraseMass (a : V → K) {v : V} {u : List V} (hv : v ∈ u) :
    mass a u = a v + mass a (u.erase v) := by
  induction u with
  | nil => simp at hv
  | cons w u ih =>
    by_cases h : w = v
    · subst w; simp [List.erase_cons_head, mass]
    · have h' : v ∈ u := by grind
      rw [List.erase_cons_tail (by simpa using h)]
      simp only [mass]
      grind

/-- Each opening contributes once, either as a singleton or as the older member of a pair. -/
theorem headMass (a : V → K) (t : Trace adj xs u hs ps) :
    mass a hs = mass a u + mass (fun p : V × V => a p.1) ps := by
  induction t with
  | start => simp only [mass]; grind
  | newPart _ _ _ ih => simp only [mass]; grind
  | pair v b _ hb _ ih =>
    have := eraseMass a hb
    simp only [mass]
    grind

omit [Field K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem olderHeavier (a : V → K) (t : Trace adj xs u hs ps)
    (sorted : xs.Pairwise (fun v w => a v ≤ a w)) :
    ∀ p ∈ ps, a p.2 ≤ a p.1 := by
  induction t with
  | start => simp
  | newPart _ _ _ ih => exact ih (List.pairwise_cons.mp sorted).2
  | pair v b t hb _ ih =>
    obtain ⟨low,tail⟩ := List.pairwise_cons.mp sorted
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact low b (t.subset b hb)
    · exact ih tail p hp

omit [DecidableEq V] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem massCongr (a b : V → K) (l : List V) (h : ∀ x ∈ l, a x = b x) :
    mass a l = mass b l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [mass]
    rw [h v (.head _), ih (fun x hx => h x (.tail _ hx))]

/-- Abel summation with the remaining capacity W-|u| kept as an explicit term. -/
theorem abel (a : V → K) {W : Nat} (bound : IndependenceBound adj W)
    (t : Trace adj xs u hs ps) (hd : xs.Nodup)
    (sorted : xs.Pairwise (fun v w => a v ≤ a w))
    (M floor : K) (hm : floor ≤ M)
    (range : ∀ x ∈ xs, floor ≤ a x ∧ a x ≤ M) :
    2*mass a hs ≤ mass a xs + (W:K)*M - ((W:K)-(u.length:K))*floor := by
  induction t generalizing floor with
  | start =>
    have hW : (0 : K) ≤ (W:K) := by
      have hn := OrderedRing.natCast_le_natCast_of_le (R := K) 0 W (Nat.zero_le W)
      rwa [Semiring.natCast_zero] at hn
    have := OrderedRing.mul_nonneg hW (show 0 ≤ M-floor by grind)
    simp only [mass, List.length_nil]
    grind
  | @newPart vs u heads pairs v t none ih =>
    obtain ⟨hv, hvM⟩ := range v (.head _)
    obtain ⟨low, tail⟩ := List.pairwise_cons.mp sorted
    have H := ih (List.nodup_cons.mp hd).2 tail (a v) hvM
      (fun x hx => ⟨low x hx, (range x (.tail _ hx)).2⟩)
    have cap := bound _ ((t.newPart v none).independent hd)
    have cap' := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ cap
    simp only [List.length_cons,Semiring.natCast_succ] at cap'
    have := OrderedRing.mul_nonneg (show 0 ≤ (W:K)-(u.length:K)-1 by grind)
      (show 0 ≤ a v-floor by grind)
    simp only [mass,List.length_cons,Semiring.natCast_succ]
    grind
  | @pair vs u heads pairs v b t hb edge ih =>
    obtain ⟨hv, hvM⟩ := range v (.head _)
    obtain ⟨low, tail⟩ := List.pairwise_cons.mp sorted
    have H := ih (List.nodup_cons.mp hd).2 tail (a v) hvM
      (fun x hx => ⟨low x hx, (range x (.tail _ hx)).2⟩)
    have cap := bound _ ((t.pair v b hb edge).independent hd)
    have cap' := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ cap
    have leq : (u.erase b).length + 1 = u.length := by
      have := List.length_pos_of_mem hb
      simp only [List.length_erase_of_mem hb]
      omega
    have := OrderedRing.mul_nonneg (show 0 ≤ (W:K)-((u.erase b).length:K) by grind)
      (show 0 ≤ a v-floor by grind)
    have heq := congrArg (fun n : Nat => (n : K)) leq
    simp only [Semiring.natCast_succ] at heq
    rw [← heq] at H
    simp only [mass]
    grind

variable [DecidableLE K]
theorem weightedPairing (a : V → K) {W : Nat} (bound : IndependenceBound adj W)
    (t : Trace adj xs u hs ps) (hd : xs.Nodup)
    (sorted : xs.Pairwise (fun v w => a v ≤ a w))
    (M : K) (hM : 0 ≤ M) (range : ∀ x ∈ xs, 0 ≤ a x ∧ a x ≤ M) :
    2*(mass a u + mass (fun p : V × V => if a p.2 ≤ a p.1 then a p.1 else a p.2) ps) ≤
      mass a xs + (W:K)*M := by
  have h := abel a bound t hd sorted M 0 hM range
  have eq := massCongr (fun p : V × V => if a p.2 ≤ a p.1 then a p.1 else a p.2)
    (fun p => a p.1) ps (fun p hp => by simp [olderHeavier a t sorted p hp])
  rw [eq, ← headMass a t]
  grind
end
end Reed.Pairing
