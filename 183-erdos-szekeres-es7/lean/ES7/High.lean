import ES7.Ordered
import ES7.ModelH12
import ES7.ModelK10

/-! The two large-high cases, including all rank and clause checks. -/
noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {K R W M : Finset ℝ} {a b e v z : ℝ} {m : ℕ}

theorem high_selection (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (sw : W ⊆ R) (no : ¬ F.Has true W 6)
    (early : ∀ i ∈ W, i < a) (ea : F.Ends true (insert a W) 6 a)
    (size : m = 14 ∨ m = 16) (count : m-4 ≤ (F.high W).card)
    (ms : M ⊆ R) (ml : M.card = 17-m) (mb : Between M a z) (mc : F.chain true M)
    (me : ∀ i ∈ M, i < z → F.Ends true R 6 i) :
    ∃ p, F.Selection K R W m p := by
  obtain ⟨v,hv,mx⟩ := exists_max_image (F.high W) id (card_pos.mp (by omega))
  obtain ⟨H,vh,sh,lh⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hv)
    (by rw [card_singleton]; omega) count
  obtain ⟨y,hy,my⟩ := exists_min_image H id (card_pos.mp (by omega))
  obtain ⟨A,sa,la,ca,ya,ma⟩ := (mem_high.mp (sh hy)).2
  obtain ⟨x,hx,xm⟩ := exists_min_image A id (card_pos.mp (by omega))
  have aspan : Between A x y := ⟨hx,ya,fun i hi => ⟨xm i hi,ma i hi⟩⟩
  have hspan : Between H y v :=
    ⟨hy,singleton_subset_iff.mp vh,fun i hi => ⟨my i hi,mx _ (sh hi)⟩⟩
  have vw := (mem_high.mp hv).1
  have ar := ms mb.1
  have zr := ms mb.2.1
  have fall := fall_of_end w gp avoid sw no early ea (w.sub ar) vw mx
  obtain ⟨B,hb,u,uk,lb,cb,bs⟩ := w.retained (sw vw)
  obtain ⟨C,hc,t,_,lc,cc,cs⟩ := w.retained zr
  have bq := Subset.trans hb (insert_subset (w.sub (sw vw)) w.bal.1)
  have cq := Subset.trans hc (insert_subset (w.sub zr) w.bal.1)
  have ua : u < a := by
    rcases lt_trichotomy u a with ua | eq | au
    · exact ua
    · exact (disjoint_left.mp w.disj uk (eq.symm ▸ ar)).elim
    exact ((chord gp avoid bq lb cb bs (w.sub ar) (early _ vw) au).flip
      (fall u (w.bal.1 uk) au)).elim
  obtain ⟨p,pa,ph,pb,pm,pc,pz,ord⟩ :=
    stitch size la aspan lh hspan lb bs ml mb lc cs ua
  have core : ∀ i, i < m → p i ∈ W := by
    intro i hi
    by_cases h : i ≤ 4
    · exact sa (pa.mem i (by omega) h)
    exact (mem_high.mp (sh (ph.mem i (by omega) (by omega)))).1
  refine ⟨p,size,sw,no,?_,ord,core,?_,?_,?_,?_⟩
  · intro i hi
    by_cases h : i < m
    · exact w.sub (sw (core i h))
    by_cases g : i ≤ m+4
    · exact bq (pb.mem _ (by omega) g)
    by_cases j : i ≤ 21
    · exact w.sub (ms (pm.mem _ (by omega) j))
    exact cq (pc.mem _ (by omega) (by omega))
  · intro i li hi
    exact sh (ph.mem i li (by omega))
  · intro i li hi
    exact ms (pm.mem i li hi)
  · intro i li hi
    exact me _ (pm.mem i li hi.le) ((ord i 21 hi (by decide)).trans_eq pz)
  intro i j k ij jk hk h
  rcases h with h | ⟨lo,hi⟩ | lo | ⟨eq,lo,hi⟩
  · exact pa.turn ca ij jk (by omega) h
  · exact pb.turn cb ij jk (by omega) (by omega)
  · exact pc.turn cc ij jk lo (by omega)
  exact pm.turn mc ij jk (by omega) hi

theorem ForbiddenF.high_bound (pat : F.ForbiddenF K W e) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) : (F.high W).card < 12 := by
  obtain ⟨w,_,early,no,ea⟩ := pat
  by_contra! h
  have sm : ({e} : Finset ℝ) ⊆ insert e W := singleton_subset_iff.mpr (mem_insert_self _ _)
  have span : Between {e} e e := by simp [Between]
  have mc : F.chain true {e} := by
    intro i hi j hj k hk ij _
    simp only [mem_singleton] at hi hj hk
    exact (ij.ne (hi.trans hj.symm)).elim
  obtain ⟨p,d⟩ := high_selection w gp avoid (subset_insert _ _) no early ea
    (m := 16) (.inr rfl) h sm (by simp) span mc (by simp)
  exact H12.excluded (d.model gp avoid w)

theorem ForbiddenJ.high_bound (pat : F.ForbiddenJ K W a b z) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) : (F.high W).card < 10 := by
  obtain ⟨w,_,early,ab,bz,no,x,hx,i,hi,j,hj,k,hk,p,hp,ca,cb⟩ := pat
  by_contra! h
  let R := insert a (insert b (insert z W))
  have sub : W ⊆ R := Subset.trans (subset_insert _ _) (Subset.trans (subset_insert _ _) (subset_insert _ _))
  have ar : a ∈ R := by simp [R]
  have br : b ∈ R := by simp [R]
  have zr : z ∈ R := by simp [R]
  have ea := ca.toEnd (sub hx) (sub hi) (sub hj) (sub hk) (sub hp) ar
  have eb := cb.toEnd (sub hx) (sub hi) (sub hj) (sub hk) (sub hp) br
  have st : W ⊆ insert a W := subset_insert _ _
  have ea' := ca.toEnd (st hx) (st hi) (st hj) (st hk) (st hp) (mem_insert_self _ _)
  have cup : F.Path3 true a b z :=
    ⟨ca.mg,cb.mg,w.sub zr,ab,bz,w.root_turn gp avoid ea br zr ab bz⟩
  have sm : ({a,b,z} : Finset ℝ) ⊆ R :=
    insert_subset ar (insert_subset br (singleton_subset_iff.mpr zr))
  have ends : ∀ t ∈ ({a,b,z} : Finset ℝ), t < z → F.Ends true R 6 t := by
    intro t ht tz
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ea
    · exact eb
    exact tz.false.elim
  obtain ⟨p',d⟩ := high_selection w gp avoid sub no early ea' (m := 14)
    (.inl rfl) h sm cup.card cup.span cup.chain ends
  exact K10.excluded (d.model gp avoid w)

end ES7.Frame
