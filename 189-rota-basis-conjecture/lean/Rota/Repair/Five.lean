import Rota.Repair.FiveRules
import Rota.Repair.FiveSpecial
import Rota.Repair.Donors
import Rota.Repair.Order

/-! When the smallest dependence has size five, the next rearrangement
produces a square. -/
namespace Rota.Fifteen.Repair
open Set Initial Reduction Function Two

variable {M : Board} {p : Layout 5} {g : Fin 3 → Color} {e : Equiv.Perm Color}

theorem line_masks {f : Pos → Point} (i j : Color) :
    clearLine (interpretation M f) i j ↔
      M.Indep {f (i,0),f (j,0),f (j,1)} ∨ M.Indep {f (i,0),f (j,0),f (i,2)} := by
  have a (k : Color) : pts (bit k.val) = {(k,0)} := single (k,0)
  have b (k : Color) : pts (bit (5+k.val)) = {(k,1)} := by rw [Nat.add_comm]; exact single (k,1)
  have c (k : Color) : pts (bit (10+k.val)) = {(k,2)} := by rw [Nat.add_comm]; exact single (k,2)
  simp only [clearLine,interpretation,union_pts,a,b,c,union_singleton,image_insert_eq,image_singleton]
  have rev (x y z : Point) : ({z,y,x} : Set Point) = {x,y,z} := by
    ext w; simp only [mem_insert_iff,mem_singleton_iff]; grind
  rw [rev (f (i,0)) (f (j,0)) (f (j,1)),rev (f (i,0)) (f (j,0)) (f (i,2))]

theorem hyper_tests (h : Input M) (gi : Injective g) (e : Equiv.Perm Color)
    (r : rk M (column p (g 0)) = 4) (ind : interpretation M (window p g e) 30) :
    let I := interpretation M (window p g e)
    let H := M.closure (column p (g 0))
    tally (ob I 30) = (column p (g 1) \ H).ncard ∧
    tally (oz I 30) = (column p (g 2) \ H).ncard ∧
    (∀ i, ob I 30 i ↔ atRow p (g 1) (e i) ∉ H) ∧
    (∀ i, oz I 30 i ↔ atRow p (g 2) (e i) ∉ H) := by
  let f := window p g e
  have fi := window_inj p gi e
  have eq : f '' pts 30 = stack f 0 \ {f (0,0)} := del_mask fi 0 0
  have sub : f '' pts 30 ⊆ stack f 0 := by rw [eq]; exact sdiff_subset
  have card : (f '' pts 30).ncard = 4 := by
    rw [eq,ncard_sdiff_singleton_of_mem (stack_mem _ _ _),stack_size fi]
  have sp : M.closure (f '' pts 30) = M.closure (column p (g 0)) := by
    rw [← window_stack p g e 0]
    apply same_span sub
    rw [rk_ind ind,card,window_stack,r]
  obtain ⟨cb,cz⟩ := count_out h fi ind sub
  change M.closure (window p g e '' pts 30) = _ at sp
  rw [sp,window_stack] at cb cz
  refine ⟨cb,cz,fun i => ?_,fun i => ?_⟩
  · rw [ob,← sp,Nat.add_comm 5]
    exact escape h fi ind sub 1 (by decide) i
  rw [oz,← sp,Nat.add_comm 10]
  exact escape h fi ind sub 2 (by decide) i

theorem selected_five (h : Input M) (gi : Injective g) (e : Equiv.Perm Color)
    (r : rk M (column p (g 0)) = 4) (ind : interpretation M (window p g e) 30)
    (donors : FiveDonors M p (g 0) (g 1) (g 2)) : FiveSelected (interpretation M (window p g e)) := by
  obtain ⟨b,z,hb,hz⟩ := hyper_tests h gi e r ind
  obtain ⟨lo,hi,few,many⟩ := donors
  refine ⟨by rw [b]; exact lo,by rw [b,z]; exact hi,?_,?_⟩
  · rw [b,z]
    intro lt
    exact ⟨(few lt).1,fun i hi => (few lt).2 (e i) ⟨(hb i).mp hi.1,(hz i).mp hi.2⟩⟩
  rw [b]
  intro ge i j ne
  exact (line_masks i j).mpr (many ge (e i) (e j) (e.injective.ne ne))

theorem five_frame (h : Input M) (hs : Sparse M) (st : Stage M p 4)
    (q : Quality M p 5) (gi : Injective g) (bad : g 0 ∉ good M p) (e : Equiv.Perm Color) :
    Frame 5 (interpretation M (window p g e)) := by
  let f := window p g e
  have fi := window_inj p gi e
  have del (x) (hx : x < 5) : interpretation M f (31 ^^^ bit x) := by
    let i : Color := ⟨x,hx⟩
    have eq : f '' pts (31 ^^^ bit x) = column p (g 0) \ {f (i,0)} := by
      rw [← window_stack p g e 0]; exact del_mask fi i 0
    rw [interpretation,eq]
    apply q (g 0) _ sdiff_subset
    have mem : f (i,0) ∈ column p (g 0) := at_mem p (g 0) (e i)
    rw [← (Set.toFinite _).cast_ncard_eq,ncard_sdiff_singleton_of_mem mem,col_card]
    decide
  have b : interpretation M f 992 := by
    change M.Indep (window p g e '' pts (31 <<< (5*(1:Fin 3).val)))
    rw [stack_mask,window_stack]; exact four_others st bad (gi.ne (by decide))
  have c : interpretation M f 31744 := by
    change M.Indep (window p g e '' pts (31 <<< (5*(2:Fin 3).val)))
    rw [stack_mask,window_stack]; exact four_others st bad (gi.ne (by decide))
  have y : ¬ interpretation M f 31 := by
    change ¬ M.Indep (window p g e '' pts (31 <<< (5*(0:Fin 3).val)))
    rw [stack_mask,window_stack]; exact bad
  exact ⟨local_laws h hs fi (p := e) (fun _ _ => rfl) b (del 0 (by decide)) (del 1 (by decide)),
    c,del,y,y⟩

end Rota.Fifteen.Repair

namespace Rota.Reduction
open Initial Function Fifteen Fifteen.Repair

theorem repair_five {M : Board} {p : Layout 5} (h : Input M) (hs : Sparse M) (st : Stage M p 4)
    (q : Quality M p 5) : ∃ p', Stage M p' 4 ∧ Quality M p' 6 := by
  classical
  by_contra hn
  obtain ⟨y,hy⟩ : ∃ y, y ∉ good M p := by
    by_contra! all
    exact hn ⟨p,st,fun i _ sub _ => Matroid.Indep.subset (all i) sub⟩
  have r := rank_bad st hy
  have q4 : Quality M p 4 := fun j X sub lt => q j X sub (lt_trans lt (by decide))
  obtain ⟨b,c,by',cy,cb,donors⟩ := five_donors h hs q4 r
  let g := Split.three y b c
  have gi : Injective g := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> norm_num [g,Split.three] at eq ⊢ <;> grind
  obtain ⟨e,_,opt⟩ := order_window M p gi 5 (Equiv.refl _)
  have frame := five_frame h hs st q gi hy e
  have sel := selected_five h gi e r (frame.deletions 0 (by decide)) donors
  exact Five.impossible _ frame (stuck st gi e hy hn) opt (Five.special frame sel)

end Rota.Reduction
