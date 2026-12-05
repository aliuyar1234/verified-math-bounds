import ShortestCycleCover.Graph

namespace ShortestCycleCover

def nsum (xs : List α) (f : α → Nat) := (xs.map f).sum
@[simp] theorem nsum_nil (f : α → Nat) : nsum [] f=0 := rfl
@[simp] theorem nsum_cons (x : α) (xs : List α) (f : α → Nat) :
    nsum (x::xs) f = f x + nsum xs f := rfl

theorem nsum_add (xs : List α) (f g : α → Nat) :
    nsum xs (fun x => f x+g x) = nsum xs f+nsum xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [nsum_cons, ih]; omega

theorem nsum_scale (xs : List α) (c : Nat) (f : α → Nat) :
    nsum xs (fun x => c*f x) = c*nsum xs f := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.mul_add]

theorem nsum_zero (xs : List α) (f : α → Nat) (h : ∀ a ∈ xs, f a=0) :
    nsum xs f=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [nsum_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem nsum_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    nsum xs (fun x => nsum ys (f x)) = nsum ys (fun y => nsum xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [nsum_nil]; exact (nsum_zero _ _ (by simp)).symm
  | cons a xs ih => simp only [nsum_cons, nsum_add, ih]

theorem nsum_congr {f g : α → Nat} (xs : List α) (h : ∀ a ∈ xs, f a=g a) :
    nsum xs f = nsum xs g := congrArg List.sum (List.map_congr_left h)

theorem nsum_member {xs : List α} {x : α} (h : x ∈ xs) (f : α → Nat) : f x ≤ nsum xs f := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl|hx
    · simp
    · have := ih hx; rw [nsum_cons]; omega

theorem nsum_pick [DecidableEq α] (xs : List α) (h : xs.Nodup) (x : α) (f : α → Nat) :
    nsum xs (fun a => if x=a then f a else 0) = if x ∈ xs then f x else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    rw [nsum_cons, ih tail]
    by_cases same : x=a
    · subst a; simp [fresh]
    · simp [same]

theorem nsum_bool (xs : List α) (f : α → Bool) :
    nsum xs (fun x => (f x).toNat) = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [h,ih] <;> omega

theorem rat_nsum (xs : List α) (f : α → Nat) :
    (nsum xs f : Rat)=total xs (fun x => (f x : Rat)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [nsum_cons, total_cons]; push_cast; rw [ih]

namespace Graph

def crossing (G : Graph) (F : G.Mask) (S : G.Vertex → Bool) := G.size (fun e => F e && G.cut S e)
def internal (G : Graph) (F : G.Mask) (S : G.Vertex → Bool) :=
  G.size (fun e => F e && S (G.tail e) && S (G.head e))

theorem endpoint_count (G : Graph) (e : G.Edge) (F : G.Mask) (S : G.Vertex → Bool) :
    nsum G.vertices (fun v => (S v).toNat *
      (if F e then (decide (G.tail e=v)).toNat + (decide (G.head e=v)).toNat else 0)) =
    2*(F e && S (G.tail e) && S (G.head e)).toNat + (F e && G.cut S e).toNat := by
  have pick (u : G.Vertex) : nsum G.vertices (fun v => (S v).toNat*(decide (u=v)).toNat) = (S u).toNat := by
    have eq (v : G.Vertex) : (S v).toNat*(decide (u=v)).toNat = if u=v then (S v).toNat else 0 := by
      by_cases h : u=v <;> simp [h]
    simp only [eq, nsum_pick _ (List.nodup_finRange _) u, List.mem_finRange, ↓reduceIte]
  cases h : F e with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]; exact nsum_zero _ _ (by simp)
  | true =>
    simp only [↓reduceIte, Nat.mul_add, nsum_add, pick, Bool.true_and, cut]
    cases S (G.tail e) <;> cases S (G.head e) <;> rfl

theorem handshake (G : Graph) (F : G.Mask) (S : G.Vertex → Bool) :
    nsum G.vertices (fun v => (S v).toNat * G.degree F v) =
    2*G.internal F S + G.crossing F S := by
  unfold degree
  change nsum G.vertices (fun v => (S v).toNat * nsum G.edges _) = _
  simp only [← nsum_scale]
  rw [nsum_swap]
  simp only [endpoint_count, nsum_add, nsum_scale, nsum_bool, internal, crossing, size]

theorem regular_cut {G : Graph} {F : G.Mask} {b : Nat} (reg : ∀ v, G.degree F v=b)
    (S : G.Vertex → Bool) :
    b*(G.vertices.filter S).length=2*G.internal F S+G.crossing F S := by
  have h := G.handshake F S
  simp only [reg, Nat.mul_comm _ b, nsum_scale, nsum_bool] at h
  exact h

theorem cubic_cut {G : Graph} (c : G.Cubic) (S : G.Vertex → Bool) :
    3*(G.vertices.filter S).length=2*G.internal (fun _ => true) S + G.size (G.cut S) := by
  simpa [crossing] using regular_cut c S

theorem cubic_order {G : Graph} (c : G.Cubic) : 3*G.n=2*G.m := by
  have h := cubic_cut c (fun _ => true)
  have alltrue {α : Type} (xs : List α) : xs.filter (fun _ => true) = xs := List.filter_eq_self.mpr (by simp)
  have allfalse : G.size (G.cut (fun _ => true)) = 0 := by
    unfold size; rw [List.filter_eq_nil_iff.mpr (by simp [cut])]; rfl
  rw [allfalse] at h
  simpa [internal, size, alltrue, vertices, edges] using h

theorem cubic_loopless {G : Graph} (c : G.Cubic) (br : G.Bridgeless) (e : G.Edge) :
    G.head e ≠ G.tail e := by
  intro loopEdge
  let S := fun v => decide (G.tail e=v)
  have sizeS : (G.vertices.filter S).length = 1 := by
    rw [← nsum_bool]
    have eq (v : G.Vertex) : (S v).toNat = if G.tail e=v then 1 else 0 := by
      by_cases h : G.tail e=v <;> simp [S,h]
    simp only [eq, nsum_pick _ (List.nodup_finRange _) (G.tail e), List.mem_finRange, ↓reduceIte]
  have h := cubic_cut c S
  rw [sizeS] at h
  have inside : 1 ≤ G.internal (fun _ => true) S := by
    unfold internal size
    rw [← nsum_bool]
    apply Nat.le_trans _ (nsum_member (List.mem_finRange e) _)
    simp [S, loopEdge]
  have := br S
  omega

theorem rat_size (G : Graph) (F : G.Mask) :
    (G.size F : Rat) = total G.edges (fun e => indicator (F e)) := by
  unfold size; rw [← nsum_bool, rat_nsum]
  congr 1; funext e; cases F e <;> rfl

theorem uniform_fractional {G : Graph} (c : G.Cubic) (br : G.Bridgeless) :
    G.fractional (fun _ => 1/3) := by
  have odd (S : G.Vertex → Bool) (hs : (G.vertices.filter S).length%2=1) :
      3 ≤ G.size (G.cut S) := by
    have := cubic_cut c S; have := br S; omega
  refine ⟨fun _ => by grind, ?_, ?_⟩
  · intro v
    rw [total_scale, ← rat_size]
    have deg := c v
    have eq : G.degree (fun _ => true) v = G.size (G.endParity v) := by
      unfold degree size
      rw [← nsum_bool]
      apply nsum_congr
      intro e _
      have h := cubic_loopless c br e
      unfold endParity cut
      by_cases a : G.tail e=v <;> by_cases b : G.head e=v <;> simp_all
    rw [eq] at deg; rw [deg]; grind
  · intro S hs
    rw [total_scale, ← rat_size]
    have h : (3:Rat) ≤ (G.size (G.cut S):Rat) := by exact_mod_cast odd S hs
    grind

theorem uniform_matchings (ed : Edmonds) (G : Graph) (c : G.Cubic) (br : G.Bridgeless) :
    ∃ d : Distribution G.Mask, (∀ M ∈ d.outcomes, G.Matching M ∧ 0<d.weight M) ∧
      ∀ e, d.mean (fun M => indicator (M e))=1/3 := by
  have := cubic_order c
  exact ed.decompose G _ (cubic_loopless c br) (by omega) (uniform_fractional c br)

end Graph
end ShortestCycleCover
