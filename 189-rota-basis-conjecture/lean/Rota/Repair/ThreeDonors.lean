import Rota.Repair.FourChoice
import Rota.Repair.PairBound

namespace Rota.Fifteen.Repair
open Set Initial Reduction Function
variable {M : Board} {T : Set Point} {p : Layout 5} {y : Color}

def ThreeDonors (M : Board) (p : Layout 5) (T : Set Point) (y b c : Color) : Prop :=
  let n (j X) := (column p j \ M.closure X).ncard
  let sum (X) := n b X + n c X
  2 ≤ n b (column p y) ∧ n c (column p y) ≤ n b (column p y) ∧
  4 ≤ sum (column p y) ∧ 8 ≤ sum T ∧ ∀ x ∈ column p y \ T, 5 ≤ sum (insert x T)

theorem choose_three (h : Input M) (hs : Sparse M) (s : Shape M p 3 y T) :
    ∃ b c, b ≠ y ∧ c ≠ y ∧ c ≠ b ∧ ThreeDonors M p T y b c := by
  let Y := column p y
  let H := M.closure Y
  let K := M.closure T
  let J (x : Point) := M.closure (insert x T)
  let D := Finset.univ.erase y
  let hits (S : Set Point) (i : Color) := (column p i ∩ S).ncard
  have dm (i) : i ∈ D ↔ i ≠ y := by simp [D]
  have sz : D.card = 4 := by unfold D; simp [Color]
  have rh : rk M H = 4 := by rw [rk_cl]; exact s.rkH (by decide)
  have rt : rk M T = 2 := s.rankT (by decide)
  have rkK : rk M K = 2 := by rw [rk_cl,rt]
  have rkJ (x) : 1 ≤ rk M (J x) ∧ rk M (J x) ≤ 3 := by
    rw [rk_cl]
    have ge := rk_mono M (subset_insert x T)
    have le : rk M (insert x T) ≤ rk M T + 1 := by
      rw [← Nat.cast_le (α := ℕ∞),Nat.cast_add,Nat.cast_one,cast_rk,cast_rk]
      exact M.eRk_insert_le_add_one _ _
    omega
  have sh : (∑ i ∈ D, hits H i) ≤ 12 := by
    have ub := donor_sum (p := p) (y := y) (u := 5) h hs rh (by decide) (by decide)
      ((col_card _ _).ge.trans (ncard_le_ncard (subset_inter Subset.rfl (h.inside _))))
    exact Nat.le_of_add_le_add_right ub
  have sk : (∑ i ∈ D, hits K i) ≤ 4 := by
    have ub := donor_sum (p := p) (y := y) (u := 3) h hs rkK (by decide) (by decide)
      (s.size.ge.trans (ncard_le_ncard (subset_inter s.sub (h.inside T))))
    exact Nat.le_of_add_le_add_right ub
  have sj (x) (hx : x ∈ Y \ T) : (∑ i ∈ D, hits (J x) i) ≤ 8 := by
    have card : (insert x T).ncard = 4 := by rw [ncard_insert_of_notMem hx.2,s.size]
    have ub := donor_sum (H := J x) (p := p) (y := y) (u := 4) h hs rfl
      (rkJ x).1 ((rkJ x).2.trans (by decide))
      (card.ge.trans (ncard_le_ncard (subset_inter (insert_subset_iff.mpr ⟨hx.1,s.sub⟩) (h.inside _))))
    change (∑ i ∈ D, hits (J x) i) + 4 ≤ _ at ub
    have := (rkJ x).2
    omega
  have card : (Y \ T).ncard = 2 := by unfold Y; rw [ncard_sdiff s.sub,col_card,s.size]
  obtain ⟨x,z,_,eq⟩ := ncard_eq_two.mp card
  have hx : x ∈ Y \ T := eq.symm ▸ mem_insert _ _
  have hz : z ∈ Y \ T := eq.symm ▸ mem_insert_of_mem _ (mem_singleton _)
  have bound (i) (hi : i ∈ D) (A : Set Point) : hits A i ≤ rk M A :=
    ind_le ((s.rest i ((dm _).mp hi)).subset inter_subset_left) inter_subset_right
  have mono (i x) (hx : x ∈ Y \ T) : hits (J x) i ≤ hits H i :=
    ncard_le_ncard (inter_subset_inter_right _ (M.closure_subset_closure
      (insert_subset_iff.mpr ⟨hx.1,s.sub⟩)))
  obtain ⟨b,hb,c,hc,cb,le,hh,kk,jj,ll⟩ :=
    pair_bounds D sz (hits K) (hits (J x)) (hits (J z)) (hits H)
      (fun i hi => ⟨(bound i hi K).trans rkK.le,(bound i hi _).trans (rkJ x).2,
        (bound i hi _).trans (rkJ z).2,(bound i hi H).trans rh.le,mono i x hx,mono i z hz⟩)
      sk (sj x hx) (sj z hz) sh
  have count (A i) : (column p i \ A).ncard + hits A i = 5 :=
    (cut_count _ _).trans (col_card _ _)
  have bh := count H b
  have ch := count H c
  have bk := count K b
  have ck := count K c
  refine ⟨b,c,(dm _).mp hb,(dm _).mp hc,cb,?_⟩
  change 2 ≤ (column p b \ H).ncard ∧ (column p c \ H).ncard ≤ (column p b \ H).ncard ∧
    4 ≤ (column p b \ H).ncard + (column p c \ H).ncard ∧
    8 ≤ (column p b \ K).ncard + (column p c \ K).ncard ∧
    ∀ a ∈ Y \ T, 5 ≤ (column p b \ J a).ncard + (column p c \ J a).ncard
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro a ha
  have ba := count (J a) b
  have ca := count (J a) c
  rw [eq,mem_insert_iff,mem_singleton_iff] at ha
  rcases ha with rfl|rfl <;> omega

end Rota.Fifteen.Repair
