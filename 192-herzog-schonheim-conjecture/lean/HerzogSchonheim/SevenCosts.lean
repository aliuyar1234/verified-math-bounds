module

public import HerzogSchonheim.SevenCap

/-! # Lower bounds on a union from the price of each insertion -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7.Costs
open Piece
open scoped Classical Pointwise

abbrev Family := ℕ → Piece Alt7
def Size (F : Family) (a : ℕ) := (F a).size = a
def Up (F : Family) (a b k : ℕ) := (F a).meet (F b) ≤ k
def Eqn (F : Family) (a b k : ℕ) := (F a).meet (F b) = k
def Down (F : Family) (a b k : ℕ) := k ≤ (F a).meet (F b)
def Cap (F : Family) (a : ℕ) (l : Row) (k : ℕ) := ((F a).set ∩ pile F l).ncard ≤ k
def Low (F : Family) (l : Row) (n : ℕ) := n ≤ (pile F l).ncard
def Hit (F : Family) (a b c k : ℕ) := k ≤ ((F a).set ∩ (F b).set ∩ (F c).set).ncard

variable {F : Family} {a b c d k r s t u n p : ℕ} {l m : Row}

theorem top (ha : Size F a) (hb : Size F b) : Up F a b (a.gcd b) :=
  (meet_le _ _).trans_eq (congrArg₂ Nat.gcd ha hb)

theorem Up.flip (h : Up F a b k) : Up F b a k := by
  rwa [Up,meet,Set.inter_comm]

theorem Eqn.flip (h : Eqn F a b k) : Eqn F b a k := by
  rwa [Eqn,meet,Set.inter_comm]

theorem Eqn.up (h : Eqn F a b k) : Up F a b k := le_of_eq h
theorem Eqn.down (h : Eqn F a b k) (t : ℕ) (ht : t ≤ k) : Down F a b t := ht.trans_eq (Eq.symm h)
theorem zero (F : Family) (a b : ℕ) : Down F a b 0 := Nat.zero_le _

theorem fork {X : Prop} (ha : Size F a) (hb : Size F b) (hu : Up F a b u)
    (k : ℕ) (test : ∀ i ∈ List.range u, i ∣ a.gcd b → i ≤ k)
    (yes : Eqn F a b u → X) (no : Up F a b k → X) : X := by
  rcases Nat.eq_or_lt_of_le hu with h|h
  · exact yes h
  apply no
  by_cases ht : 0 < (F a).meet (F b)
  · apply test _ (List.mem_range.mpr h)
    change (F a).size = a at ha
    change (F b).size = b at hb
    rw [meet_eq ht,← congrArg₂ Nat.gcd ha hb]
    exact Nat.dvd_gcd (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)
  exact (not_lt.mp ht).trans (Nat.zero_le _)

theorem one (ha : Size F a) : Low F [a] a := by
  have he : pile F [a] = (F a).set := by ext;simp [pile]
  rw [Low,he,size_set]
  exact le_of_eq (Eq.symm ha)

theorem contact (h : Up F a b k) : Cap F a [b] k := by
  have he : pile F [b] = (F b).set := by ext;simp [pile]
  rw [Cap,he]
  exact h

theorem together (h : Cap F a l r) (h' : Cap F a m s) : Cap F a (l++m) (r+s) := by
  have he : pile F (l++m) = pile F l ∪ pile F m := by
    ext x; simp [pile,or_and_right,exists_or]
  rw [Cap,he,Set.inter_union_distrib_left]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add h h')

theorem raise (ha : Size F a) (h : Low F l n) (hu : Cap F a m k)
    (hm : ∀ i ∈ l, i ∈ m) : Low F (a::l) (n+a-k) := by
  have he : pile F (a::l) = (F a).set ∪ pile F l := by ext;simp [pile]
  have hs : pile F l ⊆ pile F m := by
    rintro x ⟨i,hi,hx⟩
    exact ⟨i,hm i hi,hx⟩
  have ht := (Set.ncard_le_ncard (Set.inter_subset_inter_right (F a).set hs)).trans hu
  have hv := Set.ncard_union_add_ncard_inter (F a).set (pile F l)
  rw [size_set,show (F a).size = a from ha] at hv
  rw [Low,he]
  unfold Low at h
  omega

theorem finish (h : Low F m k) (ht : (∀ i ∈ m, i ∈ l) ∧ n ≤ k) : n ≤ (pile F l).ncard := by
  refine ht.2.trans ((show k ≤ (pile F m).ncard from h).trans (Set.ncard_le_ncard ?_))
  rintro x ⟨i,hi,hx⟩
  exact ⟨i,ht.1 i hi,hx⟩

theorem forced (ha : Size F a) (hb : Eqn F a b r) (hc : Eqn F a c s) (k : ℕ)
    (ht : 0 < r ∧ 0 < s ∧ (a/r).Coprime (a/s) ∧ 0 < a/s ∧ (a/s)*k ≤ r) :
    Hit F a b c k := by
  unfold Eqn at hb hc
  unfold Size at ha
  have hh := Piece.triple_count (A := F a) (B := F b) (C := F c) (by omega) (by omega)
    (by rw [ha,hb,hc];exact ht.2.2.1)
  rw [ha,hb,hc] at hh
  exact Nat.le_of_mul_le_mul_left (ht.2.2.2.2.trans hh) ht.2.2.2.1

theorem Hit.swap (h : Hit F a b c k) : Hit F b a c k := by
  rwa [Hit,Set.inter_comm (F b).set]

theorem Hit.last (h : Hit F a b c k) : Hit F a c b k := by
  rwa [Hit,Set.inter_right_comm]

theorem rebate (hb : Up F a b r) (hc : Up F a c s) (h : Hit F a b c k) :
    Cap F a [b,c] (r+s-k) := by
  have he : pile F [b,c] = (F b).set ∪ (F c).set := by ext;simp [pile]
  have hi := Set.ncard_union_add_ncard_inter ((F a).set ∩ (F b).set) ((F a).set ∩ (F c).set)
  have he' : ((F a).set ∩ (F b).set) ∩ ((F a).set ∩ (F c).set) =
      (F a).set ∩ (F b).set ∩ (F c).set := by ext;simp;tauto
  rw [he'] at hi
  rw [Cap,he,Set.inter_union_distrib_left]
  unfold Up Piece.meet at hb hc
  unfold Hit at h
  omega

end HerzogSchonheim.Exponents.Alt7.Costs
