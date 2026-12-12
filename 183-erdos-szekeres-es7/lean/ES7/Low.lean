import ES7.Contact

noncomputable section
namespace ES7
open Finset Frame
namespace Frame
variable {S : Finset Point} {F : Frame S} {K W : Finset ℝ} {a b e z : ℝ}

theorem ForbiddenF.contact (pat : F.ForbiddenF K W e) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (lo : 3 ≤ (F.high W).card) :
    Nonempty (Contact false (F.high W).card) := by
  have hi := pat.high_bound gp avoid
  obtain ⟨w,sz,early,no,ed⟩ := pat
  have er : e ∈ insert e W := mem_insert_self _ _
  refine make_contact w gp avoid (subset_insert _ _) sz no early rfl
    ⟨lo,show (F.high W).card ≤ 11 by omega⟩ er er (b := e) (.inl ⟨rfl,rfl⟩) ?_
  obtain ⟨x,hx,i,hi,j,hj,d,hd,f,hf,p⟩ := end_path w.sub ed
  have fw := (mem_insert.mp hf).resolve_left p.lfg.ne
  have dw := (mem_insert.mp hd).resolve_left (p.lef.trans p.lfg).ne
  have jw := (mem_insert.mp hj).resolve_left (p.lde.trans (p.lef.trans p.lfg)).ne
  have iw := (mem_insert.mp hi).resolve_left (p.lbd.trans (p.lde.trans (p.lef.trans p.lfg))).ne
  have xw := (mem_insert.mp hx).resolve_left
    (p.lab.trans (p.lbd.trans (p.lde.trans (p.lef.trans p.lfg)))).ne
  exact ⟨x,xw,i,iw,j,jw,d,dw,f,fw,p,fun _ => p⟩

theorem ForbiddenJ.contact (pat : F.ForbiddenJ K W a b z) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (lo : 1 ≤ (F.high W).card) :
    Nonempty (Contact true (F.high W).card) := by
  have high := pat.high_bound gp avoid
  obtain ⟨w,sz,early,ab,bz,no,x,hx,i,hi,j,hj,d,hd,f,hf,pa,pb⟩ := pat
  let R := insert a (insert b (insert z W))
  have sub : W ⊆ R := Subset.trans (subset_insert _ _) (Subset.trans (subset_insert _ _) (subset_insert _ _))
  have ar : a ∈ R := by simp [R]
  have br : b ∈ R := by simp [R]
  have zr : z ∈ R := by simp [R]
  have ea := pa.toEnd (sub hx) (sub hi) (sub hj) (sub hd) (sub hf) ar
  exact make_contact w gp avoid sub sz no early rfl ⟨lo,show (F.high W).card ≤ 9 by omega⟩ ar zr
    (.inr ⟨rfl,br,ab,bz,w.root_turn gp avoid ea br zr ab bz⟩)
    ⟨x,hx,i,hi,j,hj,d,hd,f,hf,pa,fun _ => pb⟩

end Frame
namespace Contact
variable {β : Bool} {n : ℕ} (D : Contact β n)

def low := D.W \ D.F.high D.W
def core := D.W ∪ (Finset.range (lastIdx β+6)).image D.q

theorem lim : lastIdx β = 6 ∨ lastIdx β = 8 := by cases β <;> simp [lastIdx]

theorem counts : 1 ≤ n ∧ n ≤ 11 ∧ D.low.card = ordinary β - n ∧ D.low.card ≤ 20 := by
  have sub : D.F.high D.W ⊆ D.W := fun _ h => (mem_high.mp h).1
  have range := D.highRange
  rw [low,card_sdiff_of_subset sub,D.size,D.highSize]
  have h : ordinary β = 23 ∨ ordinary β = 21 := by cases β <;> simp [ordinary]
  omega

theorem lowW : D.low ⊆ D.W := sdiff_subset
theorem Wcore : D.W ⊆ D.core := subset_union_left
theorem WQ : D.W ⊆ D.F.Q := Subset.trans D.sub D.w.sub

theorem qMem {i : ℕ} (h : i ≤ lastIdx β+5) : D.q i ∈ D.core :=
  mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (by omega)))

theorem qQ {i : ℕ} (h : i ≤ lastIdx β+5) : D.q i ∈ D.F.Q := by
  have b := lim (β := β)
  by_cases e : i = 0
  · subst i
    exact D.WQ D.last
  by_cases z : 6 ≤ i ∧ i ≤ lastIdx β
  · exact D.w.sub (D.rejected i z.1 z.2)
  exact D.w.bal.1 (D.kept i (by omega))

theorem coreQ : D.core ⊆ D.F.Q := by
  intro i hi
  rcases mem_union.mp hi with h | h
  · exact D.WQ h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact D.qQ (Nat.le_of_lt_succ (mem_range.mp hj))

theorem early {x : ℝ} (hx : x ∈ D.core) (le : x ≤ D.q 0) : x ∈ D.W := by
  rcases mem_union.mp hx with h | h
  · exact h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  by_cases j0 : j = 0
  · exact j0.symm ▸ D.last
  exact (le.not_gt (D.mono 0 j (by omega) (Nat.le_of_lt_succ (mem_range.mp hj)))).elim

theorem coreBefore {x y : ℝ} (hx : x ∈ D.core) (hy : y ∈ D.W) (xy : x < y) : x ∈ D.W :=
  D.early hx (xy.le.trans (D.mx _ hy))

theorem incW {x y : ℝ} {c : Bool} {r : ℕ} (hx : x ∈ D.W) (h : D.F.inc D.core c r x y) :
    D.F.inc D.W c r x y := h.restrict (fun _ hi ix => D.coreBefore hi hx ix)

theorem no_three {x y : ℝ} (hx : x ∈ D.W) (hy : y ∈ D.W) (xy : x < y) :
    ¬ D.F.inc D.core false 3 x y := by
  intro h
  exact D.w.no_cap_end D.gp D.avoid y (D.sub hy) (((D.incW hx h).witness D.WQ hx hy xy).1.mono D.WQ)

theorem no_high {x y : ℝ} (hx : x ∈ D.W) (hy : y ∈ D.low) (xy : x < y) :
    ¬ D.F.inc D.core true 3 x y := by
  intro h
  have yw := D.lowW hy
  exact (mem_sdiff.mp hy).2 (mem_high.mpr ⟨yw,((D.incW hx h).witness D.WQ hx yw xy).1⟩)

theorem no_r4 {x y : ℝ} (hx : x ∈ D.W) (hy : y ∈ D.W) (xy : x < y) :
    ¬ D.F.inc D.core true 4 x y :=
  fun h => D.no ((D.incW hx h).witness D.WQ hx hy xy).1.has

def hit (y : ℝ) (r s : ℕ) : Prop :=
  ∃ x ∈ D.W, x < y ∧ D.F.inc D.core true r x y ∧ D.F.inc D.core false s x y

def col (y : ℝ) (r : ℕ) := Threshold.stop (D.hit y r)

theorem col_spec {y : ℝ} (hy : y ∈ D.W) (r : ℕ) :
    D.col y r ≤ 3 ∧ ∀ s, D.hit y r s ↔ s < D.col y r := by
  apply Threshold.exact_stop
  · rintro ⟨x,hx,xy,_,c⟩
    exact D.no_three hx hy xy c
  rintro i ⟨x,hx,xy,h,k⟩
  exact ⟨x,hx,xy,h,k.shrink⟩

theorem col_dec {y : ℝ} (hy : y ∈ D.W) (r : ℕ) : D.col y (r+1) ≤ D.col y r := by
  by_contra! h
  obtain ⟨x,hx,xy,hi,hj⟩ := (D.col_spec hy (r+1)).2 _ |>.mpr h
  exact (lt_irrefl _) (((D.col_spec hy r).2 _).mp ⟨x,hx,xy,hi.shrink,hj⟩)

theorem cell_bounds {y : ℝ} (hy : y ∈ D.low) {r s : ℕ} (h : D.hit y r s) : r < 3 ∧ s < 3 := by
  refine ⟨?_,lt_of_lt_of_le (((D.col_spec (D.lowW hy) r).2 _).mp h) (D.col_spec (D.lowW hy) r).1⟩
  obtain ⟨x,hx,xy,u,_⟩ := h
  obtain ⟨le,hiff⟩ := Threshold.exact_stop (p := fun n => D.F.inc D.core true n x y)
    (D.no_high hx hy xy) (fun _ => inc.shrink)
  exact ((hiff _).mp u).trans_le le

theorem different_label {x y : ℝ} (hx : x ∈ D.W) (hy : y ∈ D.W) (xy : x < y) :
    ∃ r s, D.hit y r s ∧ ¬ D.hit x r s := by
  obtain ⟨r,_,r1,r2⟩ := Threshold.last (p := fun n => D.F.inc D.core true n x y)
    (D.no_r4 hx hy xy) inc.zero (fun _ => inc.shrink)
  obtain ⟨s,_,s1,s2⟩ := Threshold.last (p := fun n => D.F.inc D.core false n x y)
    (D.no_three hx hy xy) inc.zero (fun _ => inc.shrink)
  refine ⟨r,s,⟨x,hx,xy,r1,s1⟩,?_⟩
  rintro ⟨z,hz,zx,u,v⟩
  rcases turn_cases D.gp true (D.WQ hz) (D.WQ hx) (D.WQ hy) zx xy with t | t
  · exact r2 (u.next (D.Wcore hz) zx t)
  exact s2 (v.next (D.Wcore hz) zx t)

end Contact
end ES7
