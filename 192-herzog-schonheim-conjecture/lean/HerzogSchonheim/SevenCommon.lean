module

public import HerzogSchonheim.SevenTriangle

/-! # A common point detected by the translated rows -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
open scoped Classical Pointwise

variable {A B C D : Piece Alt7} {p a b c r s t u v i j k : ℕ} {S T U : Book}
    {z g x y w : Alt7} {f : ℕ → ℕ → ℕ}

theorem Listed.recognize (h : Listed A g S i) (hs : S.Covers r) (ha : A.size = r)
    (hx : x ∈ A.set) (q : Alt7) (hm : idx (offset g q x) ∈ S.row i) : q ∈ A.set := by
  have he : (S.row i).length ≤ Nat.card A.group := by
    rw [Book.row,unpack_length,hs.1,← ha];exact le_rfl
  have hb : RowBound A.group g (S.row i) := h.2
  obtain ⟨d,hd,hd'⟩ := hb.onto he _ hm
  have hd'' : d = x⁻¹*q := mul_left_cancel (mul_right_cancel (idx_injective hd'))
  rw [Piece.translate hx,mem_leftCoset_iff,← hd'']
  exact hd

def coincide (f : ℕ → ℕ → ℕ) (S T U : Book) : Policy :=
  fun u v i j k => (S.row i).any fun a =>
    (T.row j).contains (f u a) && (U.row k).contains (f v a)

def Common (A B C : Piece Alt7) := 1 ≤ (A.set ∩ B.set ∩ C.set).ncard

theorem Placed.coincidence (hs : S.Covers r) (ht : T.Covers s) (hu : U.Covers t)
    (ha : A.size = r) (hb : B.size = s) (hc : C.size = t)
    (hx : x ∈ A.set) (hy : y ∈ B.set) (hw : w ∈ C.set)
    (hf : Shifted z p f) (h : Placed A B C S T U g z x y w u v i j k)
    (hU : u ∈ List.range (p-1)) (hV : v ∈ List.range (p-1))
    (he : coincide f S T U u v i j k) : Common A B C := by
  simp only [coincide,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem] at he
  obtain ⟨a,ha',hb',hc'⟩ := he
  have hh : RowBound A.group g (S.row i) := h.first.2
  have hl : (S.row i).length ≤ Nat.card A.group := by
    rw [Book.row,unpack_length,hs.1,← ha];exact le_rfl
  obtain ⟨q,hq,rfl⟩ := hh.onto hl _ ha'
  have eq : offset g (x*q) x = g*q*g⁻¹ := by simp [offset]
  refine (Set.ncard_pos (s := A.set ∩ B.set ∩ C.set)).mpr ⟨x*q,⟨?_,h.second.recognize ht hb hy _ ?_⟩,
    h.third.recognize hu hc hw _ ?_⟩
  · rw [Piece.translate hx]
    exact ⟨q,hq,rfl⟩
  · rwa [offset_chain g (x*q) x y,h.one,eq,hf _ hU]
  rwa [offset_chain g (x*q) x w,h.two,eq,hf _ hV]

def Pinned (p : ℕ) (A B C : Piece Alt7) (X : Prop) :=
  ∀ D : Piece Alt7, D.size = p → ∀ x ∈ D.set, x ∈ A.set → ∀ y ∈ D.set, y ∈ B.set →
    ∀ w ∈ D.set, w ∈ C.set → x ≠ y → x ≠ w → y ≠ w → X

theorem pinned {ok : Policy} {X : Prop} (hp : p = 5 ∨ p = 7) (hz : orderOf z = p)
    (hf : Shifted z p f) (hs : S.Covers r) (ht : T.Covers s) (hu : U.Covers t)
    (h : triangles p f S T U a b c ok)
    (ha : A.size = r) (hb : B.size = s) (hc : C.size = t)
    (hab : a ≤ A.meet B) (hac : b ≤ A.meet C) (hbc : c ≤ B.meet C)
    (endgame : ∀ {g x y w : Alt7} {u v i j k : ℕ},
      x ∈ A.set → y ∈ B.set → w ∈ C.set → Placed A B C S T U g z x y w u v i j k →
      u ∈ List.range (p-1) → v ∈ List.range (p-1) → u ≠ v → ok u v i j k = true → X) :
    Pinned p A B C X := by
  intro D hD x h1 hx y h2 hy w h3 hw hxy hxw hyw
  obtain ⟨g,hg⟩ := align hp hz hD
  obtain ⟨u,v,i,j,k,h',hU,hV,hok⟩ := triangles_sound hz hf hs ht hu h ha hb hc hab hac hbc
    hg h1 hx h2 hy h3 hw hxy hxw hyw
  refine endgame hx hy hw h' hU hV ?_ hok
  intro he
  have e := h'.one
  rw [he,← h'.two] at e
  exact hyw (inv_injective (mul_right_cancel (mul_left_cancel (mul_right_cancel e))))

theorem excluded (hp : p = 5 ∨ p = 7) (hz : orderOf z = p)
    (hf : Shifted z p f) (hs : S.Covers r) (ht : T.Covers s) (hu : U.Covers t)
    (h : triangles p f S T U a b c (fun _ _ _ _ _ => false))
    (ha : A.size = r) (hb : B.size = s) (hc : C.size = t)
    (hab : a ≤ A.meet B) (hac : b ≤ A.meet C) (hbc : c ≤ B.meet C) :
    Pinned p A B C False := by
  refine pinned hp hz hf hs ht hu h ha hb hc hab hac hbc ?_
  intros
  contradiction

end HerzogSchonheim.Exponents.Alt7
