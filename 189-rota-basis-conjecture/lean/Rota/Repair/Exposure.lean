import Rota.Repair.Shape

namespace Rota.Fifteen.Repair
open Set Initial Reduction Function Two

variable {M : Board} {p : Layout 5} {d y b c z x i : Nat} {g : Fin 3 → Color} {f : Pos → Point}

theorem index_of_mem {a : Pos} {s : Nat} (ha : a ∈ pts s) : addr a ∈ indices s :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (addr_lt _),ha⟩

theorem avoids (fi : Injective f) {a : Pos} {s : Nat} (hs : a ∉ pts s) (h : Input M)
    (hi : interpretation M f (s ||| bit (addr a))) : f a ∉ M.closure (f '' pts s) := by
  rw [interpretation,union_pts,single,image_union,image_singleton,union_singleton] at hi
  exact ((hi.subset (subset_insert _ _)).notMem_closure_iff (h.ground _ (mem_singleton _))).mpr
    ⟨hi,fun mem => hs (fi.mem_set_image.mp mem)⟩

theorem no_exposure (h : Input M) (st : Stage M p 4) (gi : Injective g) (e : Equiv.Perm Color)
    (bad : g 0 ∉ good M p) (hd : d = 3 ∨ d = 4) (no : ¬ Isolated M d) :
    NoExposure d (interpretation M (window p g e)) := by
  intro y b c z x i trig yes neg
  simp only [trigger,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq,beq_iff_eq] at trig
  obtain ⟨⟨⟨⟨⟨hp,mz⟩,hx⟩,mx⟩,hi⟩,empty⟩ := trig
  let f := window p g e
  have fi := window_inj p gi e
  have ib : interpretation M f b := yes b (by simp [guard])
  have ic : interpretation M f c := yes c (by simp [guard])
  obtain ⟨p',eqb,eqy,rest⟩ := two_left st gi e bad hp ib ic
  let T := f '' pts z
  have nz : ¬ M.Indep T := neg z (by simp [escapes])
  obtain ⟨sub,card⟩ := sub_count mz
  have ty : T ⊆ column p' (g 2) := by rw [eqy]; exact image_mono sub
  have sz : T.ncard = d := by rw [show T = f '' pts z from rfl,ncard_image_of_injective _ fi,card]
  have del (a) (ha : a ∈ T) : M.Indep (column p' (g 2) \ {a}) := by
    obtain ⟨v,hv,rfl⟩ := ha
    rw [eqy,← remove fi y v (sub hv)]
    exact yes _ (by unfold guard; simp only [List.mem_append]; exact .inl (.inr (List.mem_map.mpr
      ⟨addr v,index_of_mem hv,rfl⟩)))
  have shape : Shape M p' d (g 2) T := ⟨rest,ty,sz,nz,del⟩
  let w : Color := ⟨i,hi⟩
  obtain ⟨u,rfl⟩ := allbits hx
  have uzt : u ∈ pts z := mx
  have um : f u ∈ T := mem_image_of_mem _ uzt
  have spT : M.closure (f '' pts (z ^^^ bit (addr u))) = M.closure T := by
    rw [remove fi _ _ uzt]
    apply same_span sdiff_subset
    rw [shape.rankT (by omega),rk_ind ((del _ um).subset (sdiff_subset_sdiff_left ty)),
      ncard_sdiff_singleton_of_mem um,sz]
  have spY : M.closure (f '' pts (y ^^^ bit (addr u))) = M.closure (column p' (g 2)) := by
    rw [remove fi _ _ (sub uzt),← eqy]
    apply same_span sdiff_subset
    rw [shape.rkH (by omega),rk_ind (del _ um),ncard_sdiff_singleton_of_mem (ty um),col_card]
  have sep : Disjoint (pts b) (pts y) := by
    apply disjoint_left.mpr
    intro v hv hy
    have m := disjoint_left.mp (col_disjoint (p := p') (gi.ne (by decide : (0:Fin 3) ≠ 2)))
    exact m (eqb.symm ▸ mem_image_of_mem f hv) (eqy.symm ▸ mem_image_of_mem f hy)
  apply no
  refine ⟨p',g 2,g 0,e w,T,shape,gi.ne (by decide),?_,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩ eq
    have a : v.1 = w := e.injective eq
    have m : v ∈ pts z ∩ strip w := ⟨hv,⟨v.2,by rw [← a]⟩⟩
    have ct := strip_count z w
    have ep : pts z ∩ strip w = ∅ := (ncard_eq_zero (Set.toFinite _)).mp (ct.trans empty)
    exact (show v ∈ (∅ : Set Pos) from ep ▸ m).elim
  · rw [eqb,← spT]
    rintro _ ⟨v,hv,rfl⟩
    apply avoids fi _ h
    · exact yes _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨addr v,index_of_mem hv,rfl⟩)))
    intro mv
    have eq := congrArg (fun S : Set Point => f v ∈ S) (remove fi z u uzt)
    have mm : f v ∈ T \ {f u} := eq.mp (mem_image_of_mem f mv)
    exact disjoint_left.mp sep hv (sub (fi.mem_set_image.mp mm.1))
  rw [eqb,← spY]
  rintro _ ⟨v,hv,rfl⟩ ne
  by_contra outside
  have ind : M.Indep (f '' pts (y ^^^ bit (addr u))) := by
    rw [remove fi _ _ (sub uzt),← eqy]; exact del _ um
  have ins := ((ind.notMem_closure_iff (h.ground _ (mem_singleton _))).mp outside).1
  have n : addr v % 5 ≠ i := by
    have nv : v.1 ≠ w := fun eq => ne (congrArg e eq)
    have nz : v.1.val ≠ i := fun hv => nv (Fin.ext hv)
    simpa [addr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v.1.isLt] using nz
  have test : interpretation M f ((y ^^^ bit (addr u)) ||| bit (addr v)) := by
    rw [interpretation,union_pts,single,image_union,image_singleton,union_singleton]; exact ins
  exact neg _ (List.mem_cons.mpr (.inr (List.mem_map.mpr
    ⟨addr v,List.mem_filter.mpr ⟨index_of_mem hv,bne_iff_ne.mpr n⟩,rfl⟩))) test

end Rota.Fifteen.Repair
