import Domination.PartialCover

namespace Domination

theorem mem_positive_degree (G : SimpleGraph n) (L : List (Fin n)) (x y : Fin n) (hy : y ∈ L)
    (hxy : G.adj x y = true) : 0 < whiteDegree G L x :=
  List.length_pos_iff.mpr (fun he => by
    have hm := List.mem_filter.mpr ⟨hy,hxy⟩
    rw [he] at hm
    contradiction)

theorem disjoint_degrees (G : SimpleGraph n) (S : List (Fin n)) (x y : Fin n)
    (disj : ∀ z ∈ S, G.adj x z = true → G.adj y z = false) :
    whiteDegree G S x + whiteDegree G S y ≤ S.length := by
  have he := indicator_union S (G.adj x) (G.adj y)
  have hh : S.filter (fun z => G.adj x z && G.adj y z) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    cases ha : G.adj x z
    · simp
    · simp [disj z hz ha]
  rw [hh] at he
  have hl := (List.filter_sublist (p := fun z => G.adj x z || G.adj y z) (l := S)).length_le
  unfold whiteDegree
  simp at he
  omega

theorem reverse_subset_of_length [DecidableEq α] (l s : List α) (hl : l.Nodup) (hs : l ⊆ s)
    (hlen : s.length ≤ l.length) : s ⊆ l := by
  intro x hx
  by_cases hh : x ∈ l
  · exact hh
  · have hn := List.nodup_cons.mpr ⟨hh,hl⟩
    have sub : x::l ⊆ s := by intro y hy; obtain rfl | hy := List.mem_cons.mp hy; exact hx; exact hs hy
    have bad := hn.length_le_of_subset sub
    simp at bad
    omega

namespace RegularBlock
variable {G : SimpleGraph n} {D H : List (Fin n)}

theorem no_four_nine (h : RegularBlock G D H 4) (m : H.length=9) : False := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil H h.nonempty
  let N := firstLayer G H v
  let X := secondLayer G H v
  let a := whiteDegree G N
  let b := whiteDegree G X
  have nN : N.length=4 := h.internal_degree hv
  have nX : X.length=4 := by simpa [X,m] using h.second_length hv
  have XH : X ⊆ H := List.filter_sublist.subset
  have NH : N ⊆ H := List.filter_sublist.subset
  have nd : X.Nodup := List.filter_sublist.nodup h.nodup
  have deg (x) (hx : x ∈ X) : a x + b x = 4 := by
    have he := h.layer_degrees hv (XH hx)
    have hh := (G.symm x v).trans (second_nonadj hx).2.2
    simpa only [hh,Bool.false_eq_true,↓reduceIte,Nat.zero_add] using he
  have total : sumOver X b = 4 := by
    have ht := sumOver_congr X deg
    rw [sumOver_add,sumOver_const,nX] at ht
    have ha : sumOver X a = 12 := h.common_total hv
    omega
  obtain ⟨x,hx,hb⟩ : ∃ x ∈ X, 0 < b x := by
    apply Classical.byContradiction
    intro neg
    have hz := sumOver_congr (f := b) (g := fun _ => 0) X (by
      intro x hx
      by_cases hh : 0 < b x
      · exact False.elim (neg ⟨x,hx,hh⟩)
      · omega)
    rw [sumOver_const,Nat.zero_mul] at hz
    omega
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hb)
  obtain ⟨hy,hxy⟩ := List.mem_filter.mp hy
  have ne : x ≠ y := by intro he; subst y; simp [G.loopless] at hxy
  have da := disjoint_degrees G N x y (fun z hz hxz =>
    h.triangleFree x (XH hx) y (XH hy) z (NH hz) hxy hxz)
  change a x+a y ≤ N.length at da
  have dx := deg x hx
  have dy := deg y hy
  have full : 4 ≤ b x+b y := by omega
  have other (z) (hz : z ∈ X) (hzx : z ≠ x) (hzy : z ≠ y) : b z=0 := by
    have hh := sumOver_subset [x,y,z] X (by simp [ne,Ne.symm hzx,Ne.symm hzy]) nd
      (by simpa using And.intro hx (And.intro hy hz)) b
    simp only [sumOver_cons,sumOver_nil,Nat.add_zero,total] at hh
    omega
  have limit (i j : Fin n) (hi : i ∈ X)
      (hh : ∀ z ∈ X, z ≠ i → z ≠ j → b z=0) : b i ≤ 1 := by
    apply (List.filter_sublist.nodup nd).length_le_of_subset (l₂ := [j])
    intro z hz
    obtain ⟨hz,hiz⟩ := List.mem_filter.mp hz
    have hzi : z ≠ i := by intro he; subst z; simp [G.loopless] at hiz
    by_cases hzj : z=j
    · simp [hzj]
    · have hp : 0 < b z := mem_positive_degree G X z i hi ((G.symm z i).trans hiz)
      have := hh z hz hzi hzj
      omega
  have ha := limit x y hx other
  have hb' := limit y x hy (fun z hz hzy hzx => other z hz hzx hzy)
  omega

theorem four_eleven_pair (h : RegularBlock G D H 4) (m : H.length=11) :
    ∃ v ∈ H, ∃ x ∈ secondLayer G H v, whiteDegree G (firstLayer G H v) x = 1 := by
  apply Classical.byContradiction
  intro none
  have common (v) (hv : v ∈ H) (x) (hx : x ∈ secondLayer G H v) :
      whiteDegree G (firstLayer G H v) x = 2 := by
    let N := firstLayer G H v
    let X := secondLayer G H v
    let f := whiteDegree G N
    have nX : X.length=6 := by simpa [X,m] using h.second_length hv
    have ht : sumOver X f = 12 := h.common_total hv
    have low (z) (hz : z ∈ X) : 2 ≤ f z := by
      have hh : 0 < f z := h.common_positive hv hz
      by_cases he : f z=1
      · exact False.elim (none ⟨v,hv,z,hz,he⟩)
      · omega
    have he := low x hx
    by_cases high : 3 ≤ f x
    · have hs := sumOver_le X (f := fun z => 2+(if z=x then 1 else 0)) (g := f) (by
        intro z hz
        by_cases eq : z=x
        · subst z; simpa using high
        · simpa only [eq,↓reduceIte,Nat.add_zero] using low z hz)
      rw [sumOver_add,sumOver_const,nX,single_sum X (List.filter_sublist.nodup h.nodup) x hx,ht] at hs
      omega
    · change f x=2
      omega
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil H h.nonempty
  let N := firstLayer G H v
  let X := secondLayer G H v
  have nN : N.length=4 := h.internal_degree hv
  have nX : X.length=6 := by simpa [X,m] using h.second_length hv
  have NH : N ⊆ H := List.filter_sublist.subset
  have XH : X ⊆ H := List.filter_sublist.subset
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil X (List.length_pos_iff.mp (by omega))
  have nx := common v hv x hx
  have xx : (X.filter (G.adj x)).length=2 := by
    have hh := h.layer_degrees hv (XH hx)
    have ne := (G.symm x v).trans (second_nonadj hx).2.2
    simp only [ne,Bool.false_eq_true,↓reduceIte,Nat.zero_add,nx] at hh
    change 2+(X.filter (G.adj x)).length=4 at hh
    omega
  obtain ⟨y,z,eq⟩ : ∃ y z, X.filter (G.adj x) = [y,z] := by
    generalize X.filter (G.adj x) = l at xx ⊢
    cases l with
    | nil => simp at xx
    | cons y l => cases l with
      | nil => simp at xx
      | cons z zs =>
        have hz : zs=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at xx; omega)
        exact ⟨y,z,by simp [hz]⟩
  have hy' : y ∈ X.filter (G.adj x) := by simp [eq]
  have hz' : z ∈ X.filter (G.adj x) := by simp [eq]
  obtain ⟨hy,hxy⟩ := List.mem_filter.mp hy'
  obtain ⟨hz,hxz⟩ := List.mem_filter.mp hz'
  have nd : (X.filter (G.adj x)).Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup h.nodup)
  rw [eq] at nd
  have nyz : y ≠ z := by simpa using nd
  have hyz := h.triangleFree x (XH hx) y (XH hy) z (XH hz) hxy hxz
  have hzY : z ∈ secondLayer G H y := List.mem_filter.mpr ⟨XH hz,by simp [covers,nyz,hyz]⟩
  let B := N.filter (fun c => !G.adj x c)
  have nB : B.length=2 := by
    have hh := complementary_length N (G.adj x)
    change (N.filter (G.adj x)).length = 2 at nx
    change _+B.length = _ at hh
    omega
  have exactB (u) (hu : u ∈ X) (hxu : G.adj x u = true) :
      B ⊆ N.filter (G.adj u) := by
    apply reverse_subset_of_length
    · exact List.filter_sublist.nodup (List.filter_sublist.nodup h.nodup)
    · intro c hc
      obtain ⟨hc,huc⟩ := List.mem_filter.mp hc
      have hh := h.triangleFree u (XH hu) x (XH hx) c (NH hc) ((G.symm u x).trans hxu) huc
      exact List.mem_filter.mpr ⟨hc,by simp [hh]⟩
    · rw [nB,show (N.filter (G.adj u)).length=2 from common v hv u hu]
      exact Nat.le_refl _
  have Bnd : B.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup h.nodup)
  have xB : x ∉ B := by
    intro hmem
    have hh : x ∈ N := (List.mem_filter.mp hmem).1
    have ha := (List.mem_filter.mp hh).2
    have := (second_nonadj hx).2.2
    simp_all
  have sub : x::B ⊆ (firstLayer G H y).filter (G.adj z) := by
    intro c hc
    obtain eq | hc := List.mem_cons.mp hc
    · subst c
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨XH hx,(G.symm y x).trans hxy⟩,(G.symm z x).trans hxz⟩
    · have hcY := List.mem_filter.mp (exactB y hy hxy hc)
      have hcZ := List.mem_filter.mp (exactB z hz hxz hc)
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨NH hcY.1,hcY.2⟩,hcZ.2⟩
  have bad := (List.nodup_cons.mpr ⟨xB,Bnd⟩).length_le_of_subset sub
  have cnt := common y (XH hy) z hzY
  unfold whiteDegree at cnt
  simp [nB,cnt] at bad

end RegularBlock
end Domination
