module

public import HerzogSchonheim.SevenLines

/-! # Enumerating three distinct contacts on a line -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
open scoped Classical Pointwise

def eachBit (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, m => Nat.beq m 0
  | k+1, m => Nat.beq m 0 || (f m.log2 && eachBit f k (m % 2^m.log2))

theorem eachBit_sound {f : ℕ → Bool} {k m i : ℕ} (h : eachBit f k m)
    (hi : m.testBit i) : f i = true := by
  induction k generalizing m with
  | zero =>
    rw [eachBit,Nat.beq_eq] at h
    simp [h] at hi
  | succ k ih =>
    rw [eachBit,Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true] at h
    rcases h with rfl|⟨hx,hh⟩
    · simp at hi
    have hu : i ≤ m.log2 := by
      by_contra! he
      have := Nat.testBit_lt_two_pow ((Nat.log2_lt (show m ≠ 0 by rintro rfl;simp at hi)).mp he)
      simp [this] at hi
    rcases hu.eq_or_lt with he|hl
    · rwa [he]
    exact ih hh (by simpa [hl])

def delta (p u v : ℕ) := if u < v then v-u-1 else p+v-u-1

theorem delta_step {p u v : ℕ} {z : Alt7} (hz : orderOf z = p)
    (hu : u ∈ List.range (p-1)) (hv : v ∈ List.range (p-1)) (he : u ≠ v) :
    delta p u v ∈ List.range (p-1) ∧ z^(delta p u v+1) * z^(u+1) = z^(v+1) := by
  rw [List.mem_range] at hu hv ⊢
  rw [← pow_add]
  unfold delta
  split
  · exact ⟨by omega,congrArg (z^·) (by omega : _ = v+1)⟩
  refine ⟨by omega,?_⟩
  rw [show p+v-u-1+1+(u+1) = p+(v+1) by omega,pow_add,
    show z^p = 1 from hz ▸ pow_orderOf_eq_one _,one_mul]

abbrev Policy := ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def triangles (p : ℕ) (f : ℕ → ℕ → ℕ) (S T U : Book) (a b c : ℕ)
    (ok : Policy) : Bool :=
  (List.range (p-1)).all fun u => every S.count fun i =>
    eachBit (fun j => (List.range (p-1)).all fun v => Nat.beq u v ||
      eachBit (ok u v i j) U.count (hits S U (f v) b i &&& hits T U (f (delta p u v)) c j))
      T.count (hits S T (f u) a i)

variable {A B C D : Piece Alt7} {p a b c r s t : ℕ} {S T U : Book}
    {z g x y w : Alt7} {f : ℕ → ℕ → ℕ} {ok : Policy}

structure Placed (A B C : Piece Alt7) (S T U : Book) (g z x y w : Alt7)
    (u v i j k : ℕ) : Prop where
  first : Listed A g S i
  second : Listed B g T j
  third : Listed C g U k
  one : offset g x y = z^(u+1)
  two : offset g x w = z^(v+1)

theorem triangles_sound (hz : orderOf z = p) (hf : Shifted z p f)
    (hs : S.Covers r) (ht : T.Covers s) (hu : U.Covers t)
    (h : triangles p f S T U a b c ok)
    (ha : A.size = r) (hb : B.size = s) (hc : C.size = t)
    (hab : a ≤ A.meet B) (hac : b ≤ A.meet C) (hbc : c ≤ B.meet C)
    (hg : Along D g z p) (h1 : x ∈ D.set) (hx : x ∈ A.set)
    (h2 : y ∈ D.set) (hy : y ∈ B.set) (h3 : w ∈ D.set) (hw : w ∈ C.set)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) :
    ∃ u v i j k, Placed A B C S T U g z x y w u v i j k ∧
      u ∈ List.range (p-1) ∧ v ∈ List.range (p-1) ∧ ok u v i j k = true := by
  obtain ⟨u,hU,e⟩ := hg x h1 y h2 hxy
  obtain ⟨v,hV,e'⟩ := hg x h1 w h3 hxw
  have huv : u ≠ v := by
    intro he
    rw [he,← e'] at e
    exact hyw (inv_injective (mul_right_cancel (mul_left_cancel (mul_right_cancel e))))
  obtain ⟨hd,he⟩ := delta_step hz hU hV huv
  have e'' : offset g y w = z^(delta p u v+1) := by
    apply mul_right_cancel (b := z^(u+1))
    rw [he,← e,← offset_chain,e']
  obtain ⟨i,hi⟩ := listing hs ha g
  obtain ⟨j,hj⟩ := listing ht hb g
  obtain ⟨k,hk⟩ := listing hu hc g
  refine ⟨u,v,i,j,k,⟨hi,hj,hk,e,e'⟩,hU,hV,?_⟩
  have hleft := hits_bit ht hi hj hx hy hab (f := f u) (by rw [e];exact hf _ hU)
  have hright := hits_bit hu hi hk hx hw hac (f := f v) (by rw [e'];exact hf _ hV)
  have hcross := hits_bit hu hj hk hy hw hbc (f := f _) (by rw [e''];exact hf _ hd)
  have hrow := (every_iff _ _).mp (List.all_eq_true.mp h _ hU) i hi.1
  have hcell := List.all_eq_true.mp (eachBit_sound hrow hleft) _ hV
  rw [Bool.or_eq_true,Nat.beq_eq] at hcell
  exact eachBit_sound (hcell.resolve_left huv) (by rw [Nat.testBit_and,hright,hcross];rfl)

end HerzogSchonheim.Exponents.Alt7
