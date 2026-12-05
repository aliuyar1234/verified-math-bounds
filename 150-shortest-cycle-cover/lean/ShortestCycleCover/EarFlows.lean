import ShortestCycleCover.ThreadFlows
import ShortestCycleCover.EarCover

namespace ShortestCycleCover.Graph

def unionMask {G : Graph} (a b : G.Mask) : G.Mask := fun e => a e || b e

def earUnion {G : Graph} : List G.Mask → G.Mask
  | [] => fun _ => false
  | a::xs => unionMask a (earUnion xs)

/-- Reverse order: the head circuit is reopened while the tail is contracted. -/
inductive EarSchedule (G : Graph) : List G.Mask → Prop
  | nil : EarSchedule G []
  | cons {C : G.Mask} {rest : List G.Mask}
      (disjoint : ∀ e, C e=true → earUnion rest e=false)
      (circuit : (G.collapse (earUnion rest)).Circuit C)
      (tail : EarSchedule G rest) : EarSchedule G (C::rest)

theorem sizes_disjoint {G : Graph} (a b : G.Mask) (apart : ∀ e, a e=true → b e=false) :
    G.size (unionMask a b)=G.size a+G.size b := by
  unfold size; simp only [← nsum_bool, ← nsum_add]
  apply nsum_congr; intro e _
  have := apart e; cases ha : a e <;> cases hb : b e <;> simp_all [unionMask]

theorem EarSchedule.total_length {G : Graph} {ears : List G.Mask} (s : EarSchedule G ears) :
    G.size (earUnion ears) = (ears.map G.size).sum := by
  induction s with
  | nil => unfold size earUnion; rw [List.filter_eq_nil_iff.mpr (by simp)]; rfl
  | cons hd _ _ ih => rw [earUnion,sizes_disjoint _ _ hd,ih,List.map_cons,List.sum_cons]

theorem zeros_of_support {G H : Graph} (eqm : H.m=G.m) (C : G.Mask) (D : H.Mask)
    (q : G.Flow) (t : H.Flow) (same : ∀ e, C e=D (e.cast eqm.symm))
    (agree : ∀ e, C e=true → q.support e=t.support (e.cast eqm.symm)) :
    zeros C q=zeros D t := by
  cases G with | mk gn gm gt gh =>
   cases H with | mk hn hm ht hh =>
    dsimp at eqm; subst hm
    apply congrArg List.length
    apply List.filter_congr; intro e _
    have hc := same e; have ha := agree e
    cases hd : D e <;> simp_all

theorem zeros_local {G : Graph} {C : G.Mask} {q t : G.Flow}
    (agree : ∀ e, C e=true → q.support e=t.support e) : zeros C q=zeros C t :=
  zeros_of_support rfl C C q t (fun _ => rfl) agree

theorem ear_zero_split {G : Graph} (C R : G.Mask) (q : G.Flow)
    (apart : ∀ e, C e=true → R e=false) :
    zeros (unionMask C R) q=zeros C q+zeros R q := by
  unfold zeros size; simp only [← nsum_bool, ← nsum_add]
  apply nsum_congr; intro e _
  have := apart e
  cases he : C e <;> cases hr : R e <;> cases hz : q.support e <;> simp_all [unionMask]

theorem EarSchedule.repair (sz : SongZhuUnit) {G : Graph} {ears : List G.Mask}
    (s : EarSchedule G ears) (q : G.Flow) :
    ∃ t : G.Flow, sameOutside (earUnion ears) q t ∧
      zeros (earUnion ears) t ≤ (ears.map (fun C => (G.size C-1)/4)).sum := by
  induction s generalizing q with
  | nil =>
    refine ⟨q,fun _ _ => rfl,?_⟩
    unfold zeros size; simp only [earUnion, Bool.false_and, List.map_nil,List.sum_nil]
    rw [List.filter_eq_nil_iff.mpr (by simp)]; exact Nat.le_refl _
  | @cons C rest apart circuit _ ih =>
    let R := earUnion rest
    obtain ⟨a,ext,hz⟩ := sz.improve _ _ (projectFlow R q) circuit
    obtain ⟨b,be⟩ := G.lift_flow R a
    obtain ⟨t,te,ts⟩ := ih b
    have agreeB (e : G.Edge) (he : R e=false) : b.support e=a.support e := by
      simp [Flow.support,(be e he).1,(be e he).2]
    have agreeT (e : G.Edge) (he : C e=true) : t.support e=a.support e :=
      (te e (apart e he)).symm.trans (agreeB e (apart e he))
    have zsame := zeros_of_support (G:=G) (H:=G.collapse R) rfl C C t a (fun _ => rfl) agreeT
    refine ⟨t,?_,?_⟩
    · intro e he
      have hh : C e=false ∧ R e=false := by simpa [earUnion,unionMask,R] using he
      have hext := ext e hh.1
      change q.support e=a.support e at hext
      exact hext.trans ((agreeB e hh.2).symm.trans (te e hh.2))
    · rw [earUnion,ear_zero_split C _ t apart,zsame,List.map_cons,List.sum_cons]
      change 4*zeros (G:=G.collapse R) C a+1 ≤ G.size C at hz
      omega

def usedOn {G : Graph} (C f : G.Mask) := G.size (fun e => C e && f e)

theorem complementary_usage {G : Graph} (C f : G.Mask) :
    usedOn C f + usedOn C (fun e => f e ^^ C e) = G.size C := by
  unfold usedOn size
  simp only [← nsum_bool,← nsum_add]
  apply nsum_congr; intro e _
  cases C e <;> cases f e <;> rfl

theorem EarSchedule.short_lift {G : Graph} {ears : List G.Mask} (s : EarSchedule G ears)
    (f : G.Mask) (even : G.Even f) :
    ∃ g : G.Mask, G.Even g ∧ (∀ e, earUnion ears e=false → g e=f e) ∧
      usedOn (earUnion ears) g ≤ (ears.map (fun C => G.size C/2)).sum := by
  induction s generalizing f with
  | nil =>
    refine ⟨f,even,fun _ _ => rfl,?_⟩
    unfold usedOn size; simp only [earUnion,Bool.false_and,List.map_nil,List.sum_nil]
    rw [List.filter_eq_nil_iff.mpr (by simp)]; exact Nat.le_refl _
  | @cons C rest apart circuit _ ih =>
    let R := earUnion rest
    have choice : ∃ a : G.Mask, (G.collapse R).Even a ∧
        (∀ e, C e=false → a e=f e) ∧ usedOn C a ≤ G.size C/2 := by
      have ef := G.project_even R f even
      by_cases good : usedOn C f ≤ G.size C/2
      · exact ⟨f,ef,fun _ _ => rfl,good⟩
      · have := complementary_usage C f
        exact ⟨fun e => f e ^^ C e,even_xor ef (circuit_even circuit),fun e he => by simp [he],by omega⟩
    obtain ⟨a,ae,agreeA,cheap⟩ := choice
    obtain ⟨b,evenB,agreeB⟩ := G.lift_even R a ae
    obtain ⟨g,eg,agreeG,hrest⟩ := ih b evenB
    refine ⟨g,eg,?_,?_⟩
    · intro e he
      have hh : C e=false ∧ R e=false := by simpa [earUnion,unionMask,R] using he
      rw [agreeG e hh.2,agreeB e hh.2,agreeA e hh.1]
    · have eq (e : G.Edge) (he : C e=true) : g e=a e := (agreeG e (apart e he)).trans (agreeB e (apart e he))
      have total : usedOn (earUnion (C::rest)) g = usedOn C a + usedOn (earUnion rest) g := by
        unfold usedOn size
        simp only [← nsum_bool,← nsum_add]
        apply nsum_congr; intro e _
        have dis := apart e; have ag := eq e
        cases hc : C e <;> cases hr : earUnion rest e <;> simp_all [earUnion,unionMask]
      rw [total,List.map_cons,List.sum_cons]; omega

theorem coverA_length {G : Graph} (F : G.Mask) (ef : G.Even F) (q : G.Flow)
    (ext : ∀ e, F e=false → q.support e=true) :
    (coverA F ef q ext).length + G.size F = 2*G.m+2*zeros F q := by
  change nsum G.edges _ + _ = _
  have hm : 2*G.m=nsum G.edges (fun _ => 2) := by simp [nsum_const,edges]
  rw [hm]; unfold size zeros size
  simp only [← nsum_bool,← nsum_scale,← nsum_add]
  apply nsum_congr; intro e _
  rw [coverA_multiplicity]
  cases F e <;> cases q.support e <;> rfl

theorem EarSchedule.first_cover (sz : SongZhuUnit) (ja : Jaeger) {G : Graph}
    {ears : List G.Mask} (s : EarSchedule G ears) (ef : G.Even (earUnion ears))
    (odd : G.OddFiveAfter (earUnion ears)) :
    ∃ C : G.Cover, C.length+(ears.map G.size).sum ≤
      2*G.m+2*(ears.map (fun e => (G.size e-1)/4)).sum := by
  obtain ⟨q,ext⟩ := exterior_flow ja G _ odd
  obtain ⟨t,same,h⟩ := s.repair sz q
  have ext' (e : G.Edge) (he : earUnion ears e=false) : t.support e=true := (same e he).symm.trans (ext e he)
  refine ⟨coverA _ ef t ext',?_⟩
  have eq := coverA_length _ ef t ext'
  rw [s.total_length] at eq; omega

end ShortestCycleCover.Graph
