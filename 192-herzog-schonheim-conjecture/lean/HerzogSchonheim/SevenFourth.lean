module

public import HerzogSchonheim.SevenCommon

/-! # Testing a fourth coset through the other three

A fourth subgroup must occur in all three intersection masks. When
two of the cosets meet the fourth, their two points differ by an
element of that same subgroup.
-/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
open scoped Classical Pointwise

variable {A B C E : Piece Alt7} {p a b c r s t u v i j k l d e h m : ℕ} {S T U R : Book}
    {z g x y w : Alt7} {f : ℕ → ℕ → ℕ}

def eligible (S T U R : Book) (d e h i j k : ℕ) :=
  hits S R id d i &&& hits T R id e j &&& hits U R id h k

def fourth (p : ℕ) (f : ℕ → ℕ → ℕ) (S T U R : Book) (d e h : ℕ) : Policy :=
  fun u v i j k =>
    let opts := eligible S T U R d e h i j k
    coincide f S T U u v i j k || Nat.beq opts 0 ||
      (T.row j).all fun a => (U.row k).all fun b =>
        Nat.beq (opts &&& R.column (times (back b) (f (delta p u v) a))) 0

theorem same_bit (hr : R.Covers m) (ha : Listed A g S i) (he : Listed E g R l)
    (hd : 0 < d) (hm : d ≤ A.meet E) : (hits S R id d i).testBit l := by
  obtain ⟨q,hq,hu⟩ := Set.nonempty_of_ncard_ne_zero (hd.trans_le hm).ne'
  exact hits_bit hr ha he hq hu hm (fun x => by simp [offset])

theorem linked (hz : orderOf z = p) (hf : Shifted z p f) (hr : R.Covers m)
    (hy : y ∈ B.set) (hw : w ∈ C.set) (hs : Placed A B C S T U g z x y w u v i j k)
    (hu : u ∈ List.range (p-1)) (hv : v ∈ List.range (p-1)) (hne : u ≠ v)
    (hl : Listed E g R l) (hb : 0 < B.meet E) (hc : 0 < C.meet E) :
    ∃ a ∈ T.row j, ∃ b ∈ U.row k, (R.column (times (back b) (f (delta p u v) a))).testBit l := by
  obtain ⟨P,hP,hE⟩ := Set.nonempty_of_ncard_ne_zero hb.ne'
  obtain ⟨Q,hQ,hF⟩ := Set.nonempty_of_ncard_ne_zero hc.ne'
  refine ⟨_,hs.second.member hP hy,_,hs.third.member hQ hw,?_⟩
  obtain ⟨hd,he⟩ := delta_step hz hu hv hne
  have he' : offset g y w = z^(delta p u v+1) := by
    apply mul_right_cancel (b := z^(u+1))
    rw [he,← hs.one,← offset_chain,hs.two]
  rw [← hf _ hd,← he',← offset_chain,← idx_inv,← idx_mul,
    show (offset g Q w)⁻¹ * offset g P w = offset g P Q by simp [offset,mul_assoc]]
  exact hr.2.2 _ hl.1 _ (hl.member hE hF)

theorem pinned_fourth (hp : p = 5 ∨ p = 7) (hz : orderOf z = p)
    (hf : Shifted z p f) (hs : S.Covers r) (ht : T.Covers s) (hu : U.Covers t) (hr : R.Covers m)
    (check : triangles p f S T U a b c (fourth p f S T U R d e h))
    (ha : A.size = r) (hb : B.size = s) (hc : C.size = t) (he : E.size = m)
    (hab : a ≤ A.meet B) (hac : b ≤ A.meet C) (hbc : c ≤ B.meet C)
    (hp' : 0 < d ∧ 0 < e ∧ 0 < h) (had : d ≤ A.meet E) (hbe : e ≤ B.meet E)
    (hch : h ≤ C.meet E) : Pinned p A B C (Common A B C) := by
  refine pinned hp hz hf hs ht hu check ha hb hc hab hac hbc ?_
  intro g x y w u v i j k hx hy hw h' hU hV hne hok
  obtain ⟨l,hl⟩ := listing hr he g
  have hh : (eligible S T U R d e h i j k).testBit l := by
    simp only [eligible,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨⟨same_bit hr h'.first hl hp'.1 had,same_bit hr h'.second hl hp'.2.1 hbe⟩,
      same_bit hr h'.third hl hp'.2.2 hch⟩
  simp only [fourth,Bool.or_eq_true,Nat.beq_eq,List.all_eq_true] at hok
  rcases hok with (hok|hok)|hok
  · exact h'.coincidence hs ht hu ha hb hc hx hy hw hf hU hV hok
  · simp [hok] at hh
  obtain ⟨i',hi,j',hj,hj'⟩ := linked hz hf hr hy hw h' hU hV hne hl
    (hp'.2.1.trans_le hbe) (hp'.2.2.trans_le hch)
  have := congrArg (fun x : ℕ => x.testBit l) (hok i' hi j' hj)
  simp [hh,hj'] at this

theorem pinned_common (hp : p = 5 ∨ p = 7) (hz : orderOf z = p)
    (hf : Shifted z p f) (hs : S.Covers r) (ht : T.Covers s) (hu : U.Covers t)
    (check : triangles p f S T U a b c (coincide f S T U))
    (ha : A.size = r) (hb : B.size = s) (hc : C.size = t)
    (hab : a ≤ A.meet B) (hac : b ≤ A.meet C) (hbc : c ≤ B.meet C) :
    Pinned p A B C (Common A B C) := by
  refine pinned hp hz hf hs ht hu check ha hb hc hab hac hbc ?_
  intro g x y w u v i j k hx hy hw h' hU hV _ hok
  exact h'.coincidence hs ht hu ha hb hc hx hy hw hf hU hV hok

end HerzogSchonheim.Exponents.Alt7
