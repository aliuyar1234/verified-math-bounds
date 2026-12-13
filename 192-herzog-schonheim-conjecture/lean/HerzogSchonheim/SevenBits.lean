module

public import HerzogSchonheim.SevenBook
public import HerzogSchonheim.Triple2520

/-! # Simultaneous lower bounds on translated intersections

Bit j is set when at least d elements of the row could lie in column j.
Only the forward implication is needed.
-/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
open scoped Classical Pointwise

def threshold (n : ℕ) (f : ℕ → ℕ) : Row → ℕ → ℕ
  | [], 0 => 2^n-1
  | [], _+1 => 0
  | _::_, 0 => 2^n-1
  | x::xs, d+1 => (f x &&& threshold n f xs d) ||| threshold n f xs (d+1)

theorem threshold_bit {n j : ℕ} (hj : j < n) (f : ℕ → ℕ)
    (l : Row) (s : Set ℕ) (hs : s.Finite) (hl : ∀ i ∈ s, i ∈ l)
    (hf : ∀ i ∈ s, (f i).testBit j) (d : ℕ) (hd : d ≤ s.ncard) :
    (threshold n f l d).testBit j := by
  induction l generalizing s d with
  | nil =>
    have he : s = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun i hi => List.not_mem_nil (hl i hi)
    subst s
    simp at hd
    subst d
    simp [threshold,hj]
  | cons x l ih =>
    cases d with
    | zero => simp [threshold,hj]
    | succ d =>
      rw [threshold,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
      by_cases hx : x ∈ s
      · refine .inl ⟨hf x hx,ih (s \ {x}) hs.sdiff ?_ (fun i hi => hf i hi.1) d ?_⟩
        · intro i hi
          exact (List.mem_cons.mp (hl _ hi.1)).resolve_left hi.2
        rw [Set.ncard_sdiff_singleton_of_mem hx]
        omega
      refine .inr (ih s hs ?_ hf _ hd)
      intro i hi
      exact (List.mem_cons.mp (hl _ hi)).resolve_left fun e => hx (e ▸ hi)

def Listed (A : Piece Alt7) (g : Alt7) (T : Book) (i : ℕ) : Prop :=
  i < T.count ∧ ∀ x ∈ A.group, idx (g*x*g⁻¹) ∈ T.row i

theorem listing {n : ℕ} {T : Book} (ht : T.Covers n) {A : Piece Alt7}
    (h : A.size = n) (g : Alt7) : ∃ i, Listed A g T i := by
  let f := (MulAut.conj g).toMonoidHom
  obtain ⟨i,hi,hu⟩ := ht.2.1 (A.group.map f) ((Subgroup.card_map_of_injective
    (MulAut.conj g).injective).trans h)
  exact ⟨i,hi,fun x hx => hu _ ⟨x,hx,rfl⟩⟩

def offset (g x y : Alt7) := g*(y⁻¹*x)*g⁻¹

theorem offset_chain (g x y z : Alt7) :
    offset g x z = offset g y z * offset g x y := by
  simp [offset,mul_assoc]

theorem Listed.member {A : Piece Alt7} {g : Alt7} {T : Book} {i : ℕ}
    (h : Listed A g T i) {x y : Alt7} (hx : x ∈ A.set) (hy : y ∈ A.set) :
    idx (offset g x y) ∈ T.row i :=
  h.2 _ ((mem_leftCoset_iff _).mp ((Piece.translate hy) ▸ hx : x ∈ y • (A.group : Set Alt7)))

def hits (S T : Book) (f : ℕ → ℕ) (d i : ℕ) :=
  threshold T.count (fun x => T.column (f x)) (S.row i) d

theorem hits_bit {A B : Piece Alt7} {g x y : Alt7} {S T : Book} {i j d n : ℕ}
    (ht : T.Covers n) (ha : Listed A g S i) (hb : Listed B g T j)
    (hx : x ∈ A.set) (hy : y ∈ B.set) (hd : d ≤ A.meet B)
    {f : ℕ → ℕ} (hf : ∀ t : Alt7, idx (offset g x y * t) = f (idx t)) :
    (hits S T f d i).testBit j := by
  let e (z : Alt7) := idx (offset g z x)
  have he : Function.Injective e := by
    intro a b hab
    exact mul_left_cancel (mul_left_cancel (mul_right_cancel (idx_injective hab)))
  let s := A.set ∩ B.set
  refine threshold_bit hb.1 _ _ (e '' s) ((Set.toFinite s).image _) ?_ ?_ _ ?_
  · rintro _ ⟨t,ht',rfl⟩
    exact ha.member ht'.1 hx
  · rintro _ ⟨t,ht',rfl⟩
    change (T.column (f (idx (offset g t x)))).testBit j
    rw [← hf,← offset_chain]
    exact ht.2.2 _ hb.1 _ (hb.member ht'.2 hy)
  rwa [Set.ncard_image_of_injective _ he]

end HerzogSchonheim.Exponents.Alt7
