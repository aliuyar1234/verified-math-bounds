import Rota.Repair.ThreeDonors
import Rota.Repair.ThreeCounts
import Rota.Repair.ThreeRules

namespace Rota.Fifteen.Repair
open Set Initial Reduction Function Two
variable {M : Board} {T : Set Point} {p : Layout 5} {g : Fin 3 → Color} {e : Equiv.Perm Color}

theorem three_tests (h : Input M) (gi : Injective g) (s : Shape M p 3 (g 0) T)
    (fr : Front p 3 (g 0) T e) (ind : interpretation M (window p g e) 30)
    (donors : ThreeDonors M p T (g 0) (g 1) (g 2)) :
    ThreeSelected (interpretation M (window p g e)) := by
  let f := window p g e
  let I := interpretation M f
  have fi := window_inj p gi e
  obtain ⟨hb,hc,_⟩ := hyper_tests h gi e (s.rkH (by decide)) ind
  obtain ⟨lo,hi,out,away,planes⟩ := donors
  obtain ⟨ind',sub',eq⟩ := front_basis gi (.inl rfl) s fr
  change M.closure (window p g e '' pts 6) = M.closure T at eq
  have test (i : Color) (lt : 3 ≤ i.val) (mask : Nat)
      (hm : mask = 6 ||| bit (addr (i,0))) (inc : sub mask 30) :
      5 ≤ tally (ob I mask) + tally (oz I mask) := by
    have mem : f (i,0) ∈ column p (g 0) \ T :=
      ⟨at_mem p (g 0) (e i),mt (fr i).mp (not_lt.mpr lt)⟩
    have sp : M.closure (window p g e '' pts mask) = M.closure (insert (f (i,0)) T) := by
      rw [hm,union_pts,single,image_union,image_singleton,union_singleton,
        ← M.closure_insert_closure_eq_closure_insert,eq,M.closure_insert_closure_eq_closure_insert]
    have sub30 : f '' pts 30 ⊆ stack f 0 := by
      rw [show f '' pts 30 = stack f 0 \ {f (0,0)} from del_mask fi 0 0]; exact sdiff_subset
    have m : f '' pts mask ⊆ f '' pts 30 := image_mono (mono_pts inc)
    obtain ⟨b,c⟩ := count_out h fi (s := mask) (Matroid.Indep.subset ind m) (m.trans sub30)
    rw [sp,window_stack] at b c
    unfold I f; rw [b,c]; exact planes _ mem
  refine ⟨by rw [hb]; exact lo,by rw [hb,hc]; exact hi,?_,
    test 3 (by decide) 14 rfl (by decide),test 4 (by decide) 22 rfl (by decide),?_⟩
  · obtain ⟨b,c⟩ := count_out h fi (s := 6) ind' sub'
    rw [eq,window_stack] at b c
    rw [b,c]; exact away
  rw [hb,hc]; exact out

theorem repair_three (h : Input M) (hs : Sparse M) (st : Stage M p 4)
    (q : Quality M p 3) : ∃ p', Stage M p' 4 ∧ Quality M p' 4 := by
  by_contra hn
  obtain ⟨y,T,s⟩ := shape_of_failure h st q hn
  obtain ⟨b,c,by',cy,cb,donors⟩ := choose_three h hs s
  let g := Split.three y b c
  have gi : Injective g := three_inj by' cy cb
  have sh : Shape M p 3 (g 0) T := s
  obtain ⟨e,fr,opt⟩ := minimal_front M gi sh
  have hd : (3:Nat) = 3 ∨ (3:Nat) = 4 := .inl rfl
  have f := middle_frame h hs gi hd sh fr
  have sel := three_tests h gi sh fr (f.deletions 0 (by decide)) donors
  have no := exclude_isolated h hs hd hn
  exact Three.impossible _ f (stuck st gi e s.bad hn) (no_gain st gi e s.bad hd hn)
    (no_exposure h st gi e s.bad hd no) opt (three_special f sel)

end Rota.Fifteen.Repair
