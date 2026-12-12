import Rota.Repair.Arrange
import Rota.Repair.FourCounts
import Rota.Repair.Isolated
import Rota.Repair.Exposure
import Rota.Repair.FourRules

namespace Rota.Fifteen.Repair
open Set Initial Reduction Function Two
variable {M : Board} {d : Nat} {T : Set Point} {p : Layout 5} {y : Color}

theorem donor_sum {H : Set Point} {u r : Nat} (h : Input M) (hs : Sparse M)
    (rank : rk M H = r) (lo : 1 ≤ r) (hi : r ≤ 4) (hit : u ≤ (column p y ∩ H).ncard) :
    (∑ j ∈ Finset.univ.erase y, (column p j ∩ H).ncard) + u ≤ 5 * (r-1) + 2 := by
  have b := hs.bound h rank lo hi
  rw [count_col p,← Finset.sum_erase_add _ _ (Finset.mem_univ y)] at b
  exact (Nat.add_le_add_left hit _).trans b

def FourDonors (M : Board) (p : Layout 5) (T : Set Point) (y b c : Color) : Prop :=
  let H := M.closure (column p y)
  let n (j) := (column p j \ H).ncard
  2 ≤ n b ∧ n c ≤ n b ∧ 3 ≤ (column p b \ M.closure T).ncard ∧
  ∀ i j, i ≠ j → ((atRow p y i ∈ T ∧ atRow p y j ∈ T) ∨ 3 ≤ n b) → Cross M p y b c i j

theorem choose_four (h : Input M) (hs : Sparse M) (s : Shape M p 4 y T) :
    ∃ b c, b ≠ y ∧ c ≠ y ∧ c ≠ b ∧ FourDonors M p T y b c := by
  let H := M.closure (column p y)
  let K := M.closure T
  let D := Finset.univ.erase y
  let n (j) := (column p j \ H).ncard
  have dm (j) : j ∈ D ↔ j ≠ y := by simp [D]
  have sz : D.card = 4 := by unfold D; simp [Color]
  have q := s.quality
  obtain ⟨b,hb,max⟩ := Finset.exists_max_image D n (Finset.card_pos.mp (by omega))
  have by' := (dm _).mp hb
  by_cases many : 3 ≤ n b
  · have cut := cut_count (column p b) H
    rw [col_card] at cut
    have few : (column p b ∩ H).ncard ≤ 2 := by unfold n at many; omega
    obtain ⟨c,cy,cb,cross⟩ := avoid_crossings h q by' few univ
      (fun i _ j _ => M.closure_subset_closure
        (insert_subset_iff.mpr ⟨at_mem _ _ _,singleton_subset_iff.mpr (at_mem _ _ _)⟩))
    exact ⟨b,c,by',cy,cb,(by decide : 2 ≤ 3).trans many,max c ((dm _).mpr cy),
      many.trans (ncard_le_ncard (sdiff_subset_sdiff_right (M.closure_subset_closure s.sub))),
      fun i j ne _ => cross i (mem_univ _) j (mem_univ _) ne⟩
  have small (i) (hi : i ≠ y) : (column p i \ H).ncard ≤ 2 :=
    (max i ((dm _).mpr hi)).trans (Nat.le_of_lt_succ (lt_of_not_ge many))
  obtain ⟨all,_⟩ := two_each h hs (show rk M H = 4 by rw [rk_cl,s.rkH (by decide)]) (h.inside _) small
  have bound := donor_sum (H := K) (y := y) (p := p) (u := 4) h hs
    (show rk M K = 3 by rw [rk_cl,s.rankT (by decide)]) (by decide) (by decide)
    (s.size.ge.trans (ncard_le_ncard (subset_inter s.sub (h.inside T))))
  obtain ⟨a,ay,few⟩ : ∃ a, a ≠ y ∧ (column p a ∩ K).ncard ≤ 2 := by
    by_contra! contra
    have lt : ∑ _j ∈ D, (3:Nat) ≤ ∑ j ∈ D, (column p j ∩ K).ncard :=
      Finset.sum_le_sum (fun j hj => contra j ((dm _).mp hj))
    rw [Finset.sum_const,sz,smul_eq_mul] at lt
    change (∑ j ∈ D, (column p j ∩ K).ncard) + 4 ≤ _ at bound
    omega
  have cut := cut_count (column p a) K
  rw [col_card] at cut
  let S := {i | atRow p y i ∈ T}
  obtain ⟨c,cy,ca,cross⟩ := avoid_crossings h q ay few S
    (fun _ mi _ mj => M.closure_subset_closure
      (insert_subset_iff.mpr ⟨mi,singleton_subset_iff.mpr mj⟩))
  refine ⟨a,c,ay,cy,ca,(all _ ay).ge,(all _ cy).le.trans (all _ ay).ge,
    (show 3 ≤ (column p a \ K).ncard by omega),fun i j ne alt => ?_⟩
  rcases alt with hit|big
  · exact cross i hit.1 j hit.2 ne
  exact ((by decide : ¬ 3 ≤ (2:Nat)) (big.trans (all a ay).le)).elim

theorem repair_four (h : Input M) (hs : Sparse M) (st : Stage M p 4)
    (q : Quality M p 4) : ∃ p', Stage M p' 4 ∧ Quality M p' 5 := by
  by_contra hn
  obtain ⟨y,T,s⟩ := shape_of_failure h st q hn
  obtain ⟨b,c,by',cy,cb,lo,hi,out,cross⟩ := choose_four h hs s
  let g := Split.three y b c
  have gi : Injective g := three_inj by' cy cb
  have sh : Shape M p 4 (g 0) T := s
  obtain ⟨e,fr,opt⟩ := minimal_front M gi sh
  have hd : (4:Nat) = 3 ∨ (4:Nat) = 4 := .inr rfl
  have f := middle_frame h hs gi hd sh fr
  obtain ⟨hb,hc,_⟩ := hyper_tests h gi e (s.rkH (by decide)) (f.deletions 0 (by decide))
  have sel : FourSelected (interpretation M (window p g e)) := by
    refine ⟨by rw [hb]; exact lo,by rw [hb,hc]; exact hi,?_,?_⟩
    · obtain ⟨ind,sub,eq⟩ := front_basis gi hd sh fr
      have cnt := (count_out h (window_inj p gi e) ind sub).1
      rw [eq,window_stack] at cnt
      exact out.trans cnt.ge
    intro i j ij cases
    apply (line_masks i j).mpr
    apply cross (e i) (e j) (e.injective.ne ij)
    rcases cases with a|a
    · exact .inl ⟨(fr i).mpr a.1,(fr j).mpr a.2⟩
    exact .inr (a.trans hb.le)
  have no := exclude_isolated h hs hd hn
  exact Four.impossible _ f (stuck st gi e s.bad hn) (no_gain st gi e s.bad hd hn)
    (no_exposure h st gi e s.bad hd no) opt (four_special f sel)

end Rota.Fifteen.Repair
