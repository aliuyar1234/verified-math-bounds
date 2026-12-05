import ShortestCycleCover.ThreadClasses

namespace ShortestCycleCover.Graph

/-- Raw alternative in the proof of Song–Zhu Lemma 2.1: on the circuit the
    switch strictly shrinks the zero set. The support off the circuit stays
    fixed. No thread length, gain or numerical lower bound is supplied here. -/
structure SongZhuSwitch extends SongZhuUnit where
  switch : ∀ (G : Graph) (C : G.Mask) (q : G.Flow), G.Circuit C →
    (∃ t : G.Flow, sameOutside C q t ∧ zeros C t=0) ∨
    (∃ a b : G.Flow, sameOutside C q a ∧ sameOutside C q b ∧
      (∀ i, C i=true → b.support i=false → a.support i=false) ∧
      ∃ e, C e=true ∧ a.support e=false ∧ b.support e=true)

noncomputable def threadPrefix (G : Graph) (C : G.Mask) (remaining : List G.Edge) : G.Mask :=
  fun i => C i && decide (G.threadRoot i ∉ remaining)

theorem threadPrefix_left {G : Graph} (C : G.Mask) (ls : List G.Edge) (e : G.Edge) :
    surviving C (G.threadPrefix C ls) e=(C e && decide (G.threadRoot e ∈ ls)) := by
  by_cases mem : G.threadRoot e ∈ ls <;> cases h : C e <;> simp [surviving,threadPrefix,h,mem]

theorem surviving_class_value {G : Graph} (C : G.Mask) (ls : List G.Edge)
    {a b : G.Edge} (link : G.ThreadLink a b) (present : G.threadRoot a ∈ ls)
    (q : (G.collapse (G.threadPrefix C ls)).Flow) : label q a=label q b := by
  let R := G.threadPrefix C ls
  let Q := G.collapse R
  induction link with
  | refl => rfl
  | @symm x y h ih => exact (ih (threadRoot_eq h ▸ present)).symm
  | @trans x y z xy yz ix iy => exact (ix present).trans (iy (threadRoot_eq xy ▸ present))
  | @step x y v two hx hy =>
    have zero : G.degree R v=0 := by
      apply nsum_zero; intro i _
      cases hi : G.incident v i with
      | false => simp [incident] at hi; simp [hi]
      | true =>
        have same := threadRoot_eq (ThreadLink.step v two hi hx)
        simp [R,threadPrefix,same,present]
    have unchanged := (untouched_rep R v zero v).mpr rfl
    have low : Q.wholeDegree v=2 := (untouched_degree R v zero).trans two
    have incidentQ (i : G.Edge) (h : G.incident v i=true) : Q.incident v i=true := by
      rcases (show G.tail i=v ∨ G.head i=v by simpa [incident] using h) with e|e <;> simp [Q,incident,collapse,e,unchanged]
    have bit (f : Q.Mask) (ef : Q.Even f) : f x=f y := by
      have l := degree_two_omission f ef v low x (incidentQ x hx)
      have r := degree_two_omission f ef v low y (incidentQ y hy)
      cases ex : f x <;> cases ey : f y <;> simp_all
    exact Prod.ext (bit q.fst q.fst_even) (bit q.snd q.snd_even)

theorem erase_prefix_size {G : Graph} (C : G.Mask) (ls : List G.Edge) (nd : ls.Nodup) {a : G.Edge} (mem : a ∈ ls) :
    G.size (G.threadPrefix C (ls.erase a))=G.size (G.threadPrefix C ls)+G.size (G.threadCell C a) := by
  unfold size; simp only [← nsum_bool,← nsum_add]
  apply nsum_congr; intro e _
  by_cases eq : a=G.threadRoot e
  · subst a
    have off : G.threadRoot e ∉ ls.erase (G.threadRoot e) := nd.not_mem_erase
    simp [threadPrefix,threadCell,mem,off]
  · have same : G.threadRoot e ∈ ls.erase a ↔ G.threadRoot e ∈ ls := List.mem_erase_of_ne (Ne.symm eq)
    cases C e <;> by_cases present : G.threadRoot e ∈ ls <;> simp [threadPrefix,threadCell,eq,present,same]

theorem least_class {G : Graph} (C : G.Mask) {ls : List G.Edge} (nonempty : ∃ a, a ∈ ls) :
    ∃ a ∈ ls, ∀ b ∈ ls, G.size (G.threadCell C a) ≤ G.size (G.threadCell C b) := by
  obtain ⟨i,hi⟩ := nonempty
  obtain ⟨_,⟨a,ma,rfl⟩,minimal⟩ := min_exists (fun k => ∃ a ∈ ls, G.size (G.threadCell C a)=k) ⟨i,hi,rfl⟩
  exact ⟨a,ma,fun b hb => minimal _ ⟨_,hb,rfl⟩⟩

theorem switch_gap (sz : SongZhuSwitch) {G : Graph} (C : G.Mask) (circ : G.Circuit C) (ls : List G.Edge)
    (sub : ∀ a ∈ ls, a ∈ G.threadRoots C) {a : G.Edge} (ma : a ∈ ls)
    (smallest : ∀ b ∈ ls, G.size (G.threadCell C a) ≤ G.size (G.threadCell C b))
    (q t : G.Flow) (optimal : MinimizesZeros C q t) :
    let R := G.threadPrefix C ls
    let Δ := G.size C-4*zeros C t
    G.size C ≤ 4*G.size R+Δ ∨ G.size (G.threadCell C a) ≤ G.size R+Δ := by
  let R := G.threadPrefix C ls
  let Q := G.collapse R
  let left := surviving C R
  obtain ⟨fix,on⟩ := root_properties (sub a ma)
  have alive : 0<G.size left := (G.size_positive_iff _).mpr ⟨a,by simp [left,R,threadPrefix_left,fix,on,ma]⟩
  have inside : Submask R C := fun _ h => ((Bool.and_eq_true _ _).mp h).1
  have sc := circuit_after_contraction G C R circ inside alive
  have base := (admissible_range (circuit_even circ) optimal optimal.1).2
  rcases sz.switch Q left (projectFlow R q) sc with ⟨s,se,zero⟩ | ⟨f,g,fe,ge,mon,edge,hit,fzero,gnz⟩
  · obtain ⟨x,xe,_,bound⟩ := restore C R inside q s se
    have low := optimal.2 x xe
    change zeros (G:=Q) (surviving C R) s=0 at zero
    rw [zero,Nat.zero_add] at bound
    left; change G.size C ≤ 4*G.size R+(G.size C-4*zeros C t); omega
  · have info : C edge=true ∧ G.threadRoot edge ∈ ls := by
      change surviving C (G.threadPrefix C ls) edge=true at hit
      simpa [threadPrefix_left] using hit
    let b := G.threadRoot edge
    have cost := smallest b info.2
    have sharpen : zeros (G:=Q) left g+G.size (G.threadCell C b) ≤ zeros (G:=Q) left f := by
      unfold zeros size; simp only [← nsum_bool]
      change nsum G.edges _ + nsum G.edges _ ≤ nsum G.edges _
      rw [← nsum_add]; apply nsum_mono; intro i _
      by_cases marked : G.threadCell C b i=true
      · have hb := (Bool.and_eq_true _ _).mp marked
        have same : b=G.threadRoot i := of_decide_eq_true hb.2
        have l : G.ThreadLink i edge := .trans (.symm (G.threadRoot_link i)) (same ▸ G.threadRoot_link edge)
        have inlist : G.threadRoot i ∈ ls := same ▸ info.2
        have eqf := surviving_class_value C ls l inlist f
        have eqg := surviving_class_value C ls l inlist g
        have sf : f.support i=false := (congrArg (fun c : Color => c.1 || c.2) eqf).trans fzero
        have sg : g.support i=true := (congrArg (fun c : Color => c.1 || c.2) eqg).trans gnz
        have yes : left i=true := by simp [left,R,threadPrefix_left,hb.1,inlist]
        simp [marked,yes,sf,sg]
      · cases h : left i <;> cases hx : f.support i <;> cases hy : g.support i <;> have := mon i <;> simp_all
    right
    have tighter (big small : Q.Flow) (be : sameOutside (G:=Q) left (projectFlow R q) big)
        (sm : sameOutside (G:=Q) left (projectFlow R q) small) (gap : zeros (G:=Q) left small+G.size (G.threadCell C a) ≤ zeros (G:=Q) left big) :
        G.size (G.threadCell C a) ≤ G.size R+(G.size C-4*zeros C t) := by
      obtain ⟨x,xe,lx,_⟩ := restore C R inside q big be
      obtain ⟨y,ye,_,uy⟩ := restore C R inside q small sm
      have low := optimal.2 y ye
      have high := (admissible_range (circuit_even circ) optimal xe).2
      change zeros (G:=Q) left big ≤ zeros C x at lx
      change zeros C y ≤ zeros (G:=Q) left small+G.size R at uy
      omega
    exact tighter f g fe ge (by omega)

end ShortestCycleCover.Graph
