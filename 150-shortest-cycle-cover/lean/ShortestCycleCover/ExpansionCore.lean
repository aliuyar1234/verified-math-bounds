import ShortestCycleCover.BaselineProjection
import ShortestCycleCover.Ownership

namespace ShortestCycleCover.Graph

/-- The same expansion determines the forest and the surviving edge IDs. -/
theorem Expansion.forest_embedding {G H : Graph} {k} (x : Expansion G H k)
    (start : G.Mask) (forest : G.Forest start) :
    ∃ (embed : G.Edge → H.Edge) (D : H.Mask),
      (∀ i j, embed i=embed j → i=j) ∧ (∀ f, H.Even f → G.Even (fun i => f (embed i))) ∧
      H.Forest D ∧ (∀ i, D (embed i)=start i) ∧ (∀ e, D e=false → ∃ i, embed i=e) ∧ H.size D=G.size start+k := by
  induction x with
  | refl => exact ⟨id,start,fun _ _ h => h,fun _ h => h,forest,fun _ => rfl,fun e _ => ⟨e,rfl⟩,by simp⟩
  | @step G H k s _ _ ih =>
    obtain ⟨embed,D,inj,ev,forD,owned,onto,size⟩ := ih _ (s.extend_forest _ forest)
    let e := fun i : G.Edge => embed i.castSucc
    have old (i : G.Edge) : D (e i)=start i := by simpa [e,splitLabels] using owned i.castSucc
    have last : D (embed (Fin.last G.m))=true := by simpa [splitLabels] using owned (Fin.last G.m)
    have one : s.graph.size (splitLabels s start true)=G.size start+1 := by
      unfold Graph.size; simp only [← nsum_bool]
      change nsum (List.finRange (G.m+1)) _=_
      rw [nsum_last]; simp [splitLabels]
    refine ⟨e,D,fun i j eq => Fin.ext (congrArg (fun z : Fin (G.m+1) => z.val) (inj _ _ eq)),
      fun f h => s.project_even _ (ev _ h),forD,old,?_,by omega⟩
    intro b hb
    obtain ⟨j,rfl⟩ := onto b hb
    refine Fin.lastCases ?_ (fun i => ?_) j hb
    · intro h; simp_all
    · intro _; exact ⟨i,rfl⟩

noncomputable def realIndex (H : Graph) (D : H.Mask) (e : H.Edge) (off : D e=false) : (H.core D).Edge :=
  ⟨(H.realEdges D).idxOf e,List.idxOf_lt_length_of_mem (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [off]⟩)⟩

theorem real_get (H : Graph) (D : H.Mask) (e : H.Edge) (off : D e=false) :
    (H.realEdges D).get (H.realIndex D e off)=e := List.getElem_idxOf _

theorem real_off (H : Graph) (D : H.Mask) (i : (H.core D).Edge) : D ((H.realEdges D).get i)=false := by
  have v := List.getElem_mem (l:=H.realEdges D) (n:=i.val) i.isLt
  simpa using (List.mem_filter.mp v).2

theorem real_index_get (H : Graph) (D : H.Mask) (i : (H.core D).Edge) :
    H.realIndex D ((H.realEdges D).get i) (H.real_off D i)=i := by
  apply Fin.ext
  exact (List.filter_sublist.nodup (List.nodup_finRange _)).idxOf_getElem _ _

noncomputable def extendReal (H : Graph) (D : H.Mask) (a : (H.core D).Mask) : H.Mask :=
  fun e => if h : D e=false then a (H.realIndex D e h) else false

theorem extend_real_even (H : Graph) (D : H.Mask) (a : (H.core D).Mask) (even : (H.core D).Even a) :
    (H.collapse D).Even (H.extendReal D a) := by
  apply (H.collapse D).balanced_even; intro S
  have h := (H.core D).even_balanced a even S
  have eq : (H.collapse D).crossing (H.extendReal D a) S=(H.core D).crossing a S := by
    unfold crossing size; simp only [← nsum_bool]
    let w := fun e => (H.extendReal D a e && (H.collapse D).cut S e).toNat
    have real (i : (H.core D).Edge) : H.extendReal D a ((H.realEdges D).get i)=a i := by
      unfold extendReal; rw [dite_eq_left (H.real_off D i),H.real_index_get]
    have budget : nsum H.edges w=nsum (H.realEdges D) w := by
      rw [sum_filter]; apply nsum_congr; intro e _
      cases b : D e <;> simp [b,w,extendReal]
    change nsum H.edges w=nsum (List.finRange (H.realEdges D).length) _
    rw [budget,← nsum_indices (H.realEdges D) w]
    apply nsum_congr; intro i _; change (H.extendReal D a ((H.realEdges D).get i) && _).toNat=_
    rw [real]; rfl
  rw [eq]; exact h

theorem lift_core_bits (H : Graph) (D : H.Mask) (a : (H.core D).Mask) (even : (H.core D).Even a) :
    ∃ g : H.Mask, H.Even g ∧ ∀ e (off : D e=false), g e=a (H.realIndex D e off) := by
  obtain ⟨g,eg,agree⟩ := H.lift_even D _ (H.extend_real_even D a even)
  exact ⟨g,eg,fun e h => (agree e h).trans (dite_eq_left h)⟩

theorem core_cover_on_original {G H : Graph} (embed : G.Edge → H.Edge) (inj : ∀ i j, embed i=embed j → i=j)
    (ev : ∀ f, H.Even f → G.Even (fun i => f (embed i))) (D : H.Mask)
    (off : ∀ i, D (embed i)=false) (onto : ∀ e, D e=false → ∃ i, embed i=e) (A : (H.core D).Cover) :
    ∃ C : G.Cover, C.length=A.length ∧ ∀ i, C.multiplicity i=A.multiplicity (H.realIndex D (embed i) (off i)) := by
  let ix := fun i => H.realIndex D (embed i) (off i)
  have project (a : (H.core D).Mask) (even : (H.core D).Even a) : G.Even (fun i => a (ix i)) := by
    obtain ⟨g,eg,eq⟩ := H.lift_core_bits D a even
    have m : (fun i => g (embed i))=(fun i => a (ix i)) := funext (fun i => eq _ (off i))
    exact m ▸ ev g eg
  let C : G.Cover := ⟨fun i => A.red (ix i),fun i => A.green (ix i),fun i => A.blue (ix i),
    project _ A.red_even,project _ A.green_even,project _ A.blue_even,fun i => A.covers _⟩
  have perm : (G.edges.map ix).Perm (H.core D).edges := by
    have unique (i j : G.Edge) (eq : ix i=ix j) : i=j := by
      have g := congrArg (H.realEdges D).get eq
      exact inj i j ((H.real_get D _ (off i)).symm.trans (g.trans (H.real_get D _ (off j))))
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map ix (fun _ _ ne eq => ne (unique _ _ eq))) (List.nodup_finRange _)).mpr
    intro i; simp only [List.mem_map,List.mem_finRange,true_and,iff_true]
    obtain ⟨j,hj⟩ := onto _ (H.real_off D i)
    refine ⟨j,Fin.ext ?_⟩; change (H.realEdges D).idxOf (embed j)=i.val
    rw [hj]; exact (List.filter_sublist.nodup (List.nodup_finRange _)).idxOf_getElem _ _
  refine ⟨C,?_,fun _ => rfl⟩
  change nsum G.edges (fun i => A.multiplicity (ix i))=nsum (H.core D).edges A.multiplicity
  simpa only [nsum,List.map_map,Function.comp_def] using nsum_perm perm A.multiplicity

end ShortestCycleCover.Graph
