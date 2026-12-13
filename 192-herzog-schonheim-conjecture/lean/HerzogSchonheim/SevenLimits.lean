module

public import HerzogSchonheim.SevenCosts
public import HerzogSchonheim.SevenFourth

/-! # Inserting cosets under the pair and triple restrictions -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7.Costs
open Piece
open scoped Classical Pointwise

def Ban (F : Family) (p : ℕ) (l : Row) (k : ℕ) := Limit p (pile F l) k
def Join (F : Family) (p a b c : ℕ) := Pinned p (F a) (F b) (F c) (Common (F a) (F b) (F c))

variable {F : Family} {a b c d k r s t u n p : ℕ} {l m : Row}

theorem ban_two (ha : Size F a) (hb : Size F b) (h : Separate p (F a) (F b))
    (ht : p.gcd a = 1 ∧ p.gcd b = 1) : Ban F p [a,b] 1 := by
  have he : pile F [a,b] = (F a).set ∪ (F b).set := by ext;simp [pile]
  rw [Ban,he]
  exact limit_pair h ((congrArg (Nat.gcd p) ha).trans ht.1) ((congrArg (Nat.gcd p) hb).trans ht.2)

theorem ban_three (ha : Size F a) (hb : Size F b) (hc : Size F c)
    (h : Pinned p (F a) (F b) (F c) False)
    (ht : p.gcd a = 1 ∧ p.gcd b = 1 ∧ p.gcd c = 1) : Ban F p [a,b,c] 2 := by
  have he : pile F [a,b,c] = (F a).set ∪ (F b).set ∪ (F c).set := by ext;simp [pile,or_assoc]
  rw [Ban,he]
  exact limit_triple h ((congrArg (Nat.gcd p) ha).trans ht.1)
    ((congrArg (Nat.gcd p) hb).trans ht.2.1) ((congrArg (Nat.gcd p) hc).trans ht.2.2)

theorem Join.ban (h : Join F p a b c) (ha : Size F a) (hb : Size F b) (hc : Size F c)
    (ht : p.gcd a = 1 ∧ p.gcd b = 1 ∧ p.gcd c = 1) (hn : Hit F a b c 1 → False) :
    Ban F p [a,b,c] 2 := by
  refine ban_three ha hb hc ?_ ht
  intro D hD x hx hx' y hy hy' w hw hw' hxy hxw hyw
  exact hn (h D hD x hx hx' y hy hy' w hw hw' hxy hxw hyw)

theorem Ban.sub (h : Ban F p l k) (t : Row) (hs : ∀ i ∈ t, i ∈ l) : Ban F p t k := by
  intro D hD
  refine (Set.ncard_le_ncard (Set.inter_subset_inter_right D.set ?_)).trans (h D hD)
  rintro x ⟨i,hi,hx⟩
  exact ⟨i,hs _ hi,hx⟩

theorem Ban.more (h : Ban F p l k) (ha : Size F a) (ht : p.gcd a = 1) : Ban F p (a::l) (k+1) := by
  intro D hD
  have he : pile F (a::l) = (F a).set ∪ pile F l := by ext;simp [pile]
  rw [he,Set.inter_union_distrib_left,add_comm]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add
    ((meet_le D (F a)).trans_eq ((congrArg₂ Nat.gcd hD ha).trans ht)) (h D hD))

theorem Ban.cap (h : Ban F p l k) (hd : Size F d) (ht : p.Prime ∧ p ∣ d) :
    Cap F d l (d/p*k) := by
  have he : (F d).size = d := hd
  have hu := Limit.extend (D := F d) h ht.1 (by rw [he];exact ht.2)
  rwa [he] at hu

private theorem four_sets {A B C D : Set Alt7}
    (h1 : (A ∪ B ∪ C).ncard ≤ 2) (h2 : (A ∪ B ∪ D).ncard ≤ 2)
    (h3 : (A ∪ C ∪ D).ncard ≤ 2) (h4 : (B ∪ C ∪ D).ncard ≤ 2) :
    (A ∪ B ∪ C ∪ D).ncard ≤ 2 := by
  by_cases hab : 2 ≤ (A ∪ B).ncard
  · have hc : A ∪ B = A ∪ B ∪ C := Set.eq_of_subset_of_ncard_le Set.subset_union_left (h1.trans hab)
    rw [← hc]
    exact h2
  rcases A.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simpa only [h,Set.empty_union] using h4
  have he : A = A ∪ B := Set.eq_of_subset_of_ncard_le Set.subset_union_left
    (by have := (Set.ncard_pos (s := A)).mpr ⟨x,hx⟩;omega)
  rw [← he]
  exact h3

theorem four_ban (h1 : Ban F p [a,b,c] 2) (h2 : Ban F p [a,b,d] 2)
    (h3 : Ban F p [a,c,d] 2) (h4 : Ban F p [b,c,d] 2) : Ban F p [a,b,c,d] 2 := by
  intro D hD
  have he (a b c : ℕ) : D.set ∩ pile F [a,b,c] =
      D.set ∩ (F a).set ∪ D.set ∩ (F b).set ∪ D.set ∩ (F c).set := by
    ext x; simp [pile,and_or_left,or_assoc]
  have hu : D.set ∩ pile F [a,b,c,d] =
      D.set ∩ (F a).set ∪ D.set ∩ (F b).set ∪ D.set ∩ (F c).set ∪ D.set ∩ (F d).set := by
    ext x; simp [pile,and_or_left,or_assoc]
  rw [hu]
  exact four_sets (by rw [← he];exact h1 D hD) (by rw [← he];exact h2 D hD)
    (by rw [← he];exact h3 D hD) (by rw [← he];exact h4 D hD)

theorem improve (hd : Size F 7) (h : Low F l k) (ht : n ≤ k+7-2)
    (hb : Ban F 7 l 3) (hu : (pile F l).ncard + 7 < n+3 → Ban F 7 l 2) :
    Low F (7::l) n := by
  have he : pile F (7::l) = (F 7).set ∪ pile F l := by ext;simp [pile]
  have hsum := Set.ncard_union_add_ncard_inter (F 7).set (pile F l)
  rw [size_set,show (F 7).size = 7 from hd] at hsum
  rw [Low,he]
  unfold Low at h
  by_cases hs : (pile F l).ncard + 7 < n+3
  · have := hu hs (F 7) hd
    omega
  have := hb (F 7) hd
  omega

end HerzogSchonheim.Exponents.Alt7.Costs
