module

public import HerzogSchonheim.SevenCommon
import Mathlib.Data.Set.Card.Arithmetic

/-! # Charging an intersection one prime-order coset at a time -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
open Subgroup Finset
open scoped Classical Pointwise

variable {A B C D : Piece Alt7} {p a b c k : ℕ} {X : Set Alt7}

def Limit (p : ℕ) (X : Set Alt7) (k : ℕ) := ∀ D : Piece Alt7, D.size = p → (D.set ∩ X).ncard ≤ k

theorem Limit.extend (h : Limit p X k) (hp : p.Prime) (hd : p ∣ D.size) :
    (D.set ∩ X).ncard ≤ D.size/p * k := by
  let G := D.group
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p (G := G) hd
  let P := zpowers z
  let L := P.map G.subtype
  have he : Nat.card L = p := by
    rw [show L = _ from rfl,card_map_of_injective G.subtype_injective,Nat.card_zpowers,hz]
  let F (i : G ⧸ P) : Piece Alt7 := ⟨L,D.rep*i.out.val⟩
  let := Fintype.ofFinite (G ⧸ P)
  have hc : Fintype.card (G ⧸ P) = D.size/p := by
    rw [← Nat.card_eq_fintype_card]
    change P.index = Nat.card G / p
    have hu := P.index_mul_card
    rw [Nat.card_zpowers,hz] at hu
    rw [← hu,Nat.mul_div_cancel _ hp.pos]
  have hs : D.set ∩ X ⊆ ⋃ i, (F i).set ∩ X := by
    rintro _ ⟨⟨y,hy,rfl⟩,hx⟩
    let u : G := ⟨y,hy⟩
    let i : G ⧸ P := u
    have hu : i.out⁻¹*u ∈ P := QuotientGroup.eq.mp (Quotient.out_eq' i)
    refine Set.mem_iUnion.mpr ⟨i,?_,hx⟩
    rw [Piece.set,mem_leftCoset_iff]
    change (D.rep*i.out.val)⁻¹*(D.rep*y) ∈ L
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact ⟨_,hu,rfl⟩
  refine (Set.ncard_le_ncard hs).trans ((Set.ncard_iUnion_le_of_fintype _).trans ?_)
  exact (sum_le_sum (s := univ) (fun i _ => h (F i) he)).trans_eq (by simp [hc])

theorem limit_pair (h : Separate p A B) (ha : Nat.gcd p A.size = 1)
    (hb : Nat.gcd p B.size = 1) : Limit p (A.set ∪ B.set) 1 := by
  intro D hd
  have hu := (Piece.meet_le D A).trans_eq (hd ▸ ha : D.size.gcd A.size = 1)
  have hv := (Piece.meet_le D B).trans_eq (hd ▸ hb : D.size.gcd B.size = 1)
  apply (Set.ncard_le_one_iff (s := D.set ∩ (A.set ∪ B.set))).mpr
  rintro x y ⟨hx,ha'|hb'⟩ ⟨hy,hc'|hd'⟩
  · exact (Set.ncard_le_one_iff (s := D.set ∩ A.set)).mp hu ⟨hx,ha'⟩ ⟨hy,hc'⟩
  · exact h D hd _ hx ha' _ hy hd'
  · exact (h D hd _ hy hc' _ hx hb').symm
  exact (Set.ncard_le_one_iff (s := D.set ∩ B.set)).mp hv ⟨hx,hb'⟩ ⟨hy,hd'⟩

private theorem three_sets {U V W : Set Alt7} (ha : U.ncard ≤ 1) (hb : V.ncard ≤ 1)
    (hc : W.ncard ≤ 1) (h : ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W, x ≠ y → x ≠ z → y ≠ z → False) :
    (U ∪ V ∪ W).ncard ≤ 2 := by
  have h1 := Set.ncard_union_le U V
  have h2 := Set.ncard_union_le (U ∪ V) W
  by_contra! hlt
  obtain ⟨x,he⟩ := Set.ncard_eq_one.mp (show U.ncard = 1 by omega)
  obtain ⟨y,hf⟩ := Set.ncard_eq_one.mp (show V.ncard = 1 by omega)
  obtain ⟨z,hg⟩ := Set.ncard_eq_one.mp (show W.ncard = 1 by omega)
  subst U V W
  refine h x rfl y rfl z rfl ?_ ?_ ?_
  · rintro rfl
    rw [Set.union_self] at h2 hlt
    simp only [Set.ncard_singleton] at h2
    omega
  · rintro rfl
    rw [Set.union_right_comm,Set.union_self] at hlt
    omega
  rintro rfl
  rw [Set.union_assoc,Set.union_self] at hlt
  omega

theorem limit_triple (h : Pinned p A B C False) (ha : Nat.gcd p A.size = 1)
    (hb : Nat.gcd p B.size = 1) (hc : Nat.gcd p C.size = 1) :
    Limit p (A.set ∪ B.set ∪ C.set) 2 := by
  intro D hd
  rw [Set.inter_union_distrib_left,Set.inter_union_distrib_left]
  refine three_sets ((Piece.meet_le D A).trans_eq (by rw [hd,ha]))
    ((Piece.meet_le D B).trans_eq (by rw [hd,hb])) ((Piece.meet_le D C).trans_eq (by rw [hd,hc])) ?_
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ w ⟨hw,hw'⟩
  exact h D hd x hx hx' y hy hy' w hw hw'

end HerzogSchonheim.Exponents.Alt7
