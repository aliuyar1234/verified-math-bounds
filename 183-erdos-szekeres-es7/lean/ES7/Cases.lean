import ES7.Separation

noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {K R W : Finset ℝ} {a b z : ℝ}

/-- The two remaining rejected-point patterns before splitting by the
number of ends of five-cups. All memberships refer to actual real points. -/
def ForbiddenF (F : Frame S) (K W : Finset ℝ) (e : ℝ) : Prop :=
  F.Witnesses K (insert e W) ∧ W.card = 23 ∧ (∀ i ∈ W, i < e) ∧
  ¬ F.Has true W 6 ∧ F.Ends true (insert e W) 6 e

def ForbiddenJ (F : Frame S) (K W : Finset ℝ) (a b z : ℝ) : Prop :=
  F.Witnesses K (insert a (insert b (insert z W))) ∧ W.card = 21 ∧
  (∀ i ∈ W, i < a) ∧ a < b ∧ b < z ∧ ¬ F.Has true W 6 ∧ F.Twin W a b

def high (F : Frame S) (W : Finset ℝ) : Finset ℝ := by
  classical
  exact W.filter (F.Ends true W 5)

theorem high_count (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (sw : W ⊆ R) : W.card ≤ 20 + (F.high W).card := by
  classical
  have hh : F.high W ⊆ W := filter_subset _ _
  have sub : W \ F.high W ⊆ F.Q := Subset.trans sdiff_subset (Subset.trans sw w.sub)
  have no : ¬ F.Has true (W \ F.high W) 5 := by
    intro h
    obtain ⟨x,hx,e⟩ := h.ends (by decide)
    exact (mem_sdiff.mp hx).2 (show x ∈ F.high W from
      mem_filter.mpr ⟨(mem_sdiff.mp hx).1,e.mono sdiff_subset⟩)
  have h : (W \ F.high W).card ≤ 20 :=
    cup_cap gp sub 3 3 no (fun h => w.no_cap gp avoid (h.mono (Subset.trans sdiff_subset sw)))
  rw [card_sdiff_of_subset hh] at h
  omega

private theorem first_two (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (term : F.Terminal) (sz : R.card = 25) :
    ∃ a ∈ F.endpoints R, ∃ b ∈ F.endpoints R, a < b ∧
      (∀ i ∈ F.endpoints R, a ≤ i) ∧ (∀ i ∈ F.endpoints R, i ≠ a → b ≤ i) := by
  have bound := (w.subset (show R \ F.endpoints R ⊆ R from sdiff_subset)).truncation
    gp avoid term (F.remaining R)
  have sub : F.endpoints R ⊆ R := fun _ h => (mem_endpoints.mp h).1
  rw [card_sdiff_of_subset sub] at bound
  have sz' : 2 ≤ (F.endpoints R).card := by omega
  obtain ⟨a,ha,ma⟩ := exists_min_image (F.endpoints R) id (card_pos.mp (by omega))
  obtain ⟨b,hb,ab,mb⟩ := second ha sz' ma
  exact ⟨a,ha,b,hb,ab,ma,mb⟩

theorem suffix_size (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (ea : a ∈ F.endpoints R) (eb : b ∈ F.endpoints R)
    (ab : a < b) : (R.filter (b < ·)).card ≤ 2 := by
  let L := R.filter (b < ·)
  by_contra! h
  obtain ⟨r,hr,mr⟩ := exists_min_image L id (card_pos.mp (by unfold L; omega))
  obtain ⟨s,hs,rs,ms⟩ := second hr (by unfold L; omega) mr
  obtain ⟨t,ht,mt⟩ := exists_max_image L id (card_pos.mp (by unfold L; omega))
  have st : s < t := by
    by_contra! ts
    have le : L ⊆ ({r,s} : Finset ℝ) := by
      intro i hi
      simp only [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr fun ne =>
        le_antisymm ((show i ≤ t from mt _ hi).trans ts) (ms i hi ne)
    have hc := card_le_card le
    rw [card_pair rs.ne] at hc
    exact h.not_ge hc
  exact w.no_three_later gp avoid ea eb (mem_filter.mp hr).1 (mem_filter.mp hs).1
    (mem_filter.mp ht).1 ab (mem_filter.mp hr).2 rs st

theorem prefix_size (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (ea : a ∈ F.endpoints R) (eb : b ∈ F.endpoints R)
    (ab : a < b) (mb : ∀ i ∈ F.endpoints R, i ≠ a → b ≤ i) (hz : z ∈ R) (bz : b < z) :
    R.card ≤ (R.filter (· < a)).card + 4 := by
  let L := R.filter (· < a)
  let U := R.filter (b < ·)
  have cover : R ⊆ L ∪ (insert a (insert b U)) := by
    intro i hi
    rcases lt_trichotomy i a with ia | rfl | ai
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,ia⟩)
    · exact mem_union_right _ (mem_insert_self _ _)
    rcases lt_trichotomy i b with ib | rfl | bi
    · exact (ib.not_ge (mb i (w.no_middle gp avoid ea eb hz ab bz hi ai ib) ai.ne')).elim
    · exact mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _))
    exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hi,bi⟩)))
  have add := (card_le_card cover).trans (card_union_le _ _)
  have h1 := card_insert_le a (insert b U)
  have h2 := card_insert_le b U
  have hu : U.card ≤ 2 := suffix_size w gp avoid ea eb ab
  change R.card ≤ L.card + 4
  omega

private theorem makeF (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (term : F.Terminal) (sz : R.card = 25)
    (ea : a ∈ F.endpoints R) (eb : b ∈ F.endpoints R) (ab : a < b)
    (mb : ∀ i ∈ F.endpoints R, i ≠ a → b ≤ i) (last : ∀ i ∈ R, i ≤ b) :
    ∃ W, F.ForbiddenF K W b := by
  let T := R.erase a
  have sub : T ⊆ R := erase_subset _ _
  have hc : T.card = 24 := by unfold T; rw [card_erase_of_mem (mem_endpoints.mp ea).1,sz]
  have bt : b ∈ T := mem_erase.mpr ⟨ab.ne',(mem_endpoints.mp eb).1⟩
  have endonly : ∀ i ∈ T, F.Ends true T 6 i → b ≤ i :=
    fun i hi e => mb i (mem_endpoints.mpr ⟨sub hi,e.mono sub⟩) (mem_erase.mp hi).1
  have has : F.Has true T 6 := by
    by_contra no
    have bound := (w.subset sub).truncation gp avoid term no
    omega
  obtain ⟨i,hi,e⟩ := has.ends (by decide)
  have eq := (endonly i hi e).antisymm (last i (sub hi))
  subst i
  have lt : ∀ j ∈ T.erase b, j < b := fun j hj =>
    (last j (sub (mem_of_mem_erase hj))).lt_of_ne (mem_erase.mp hj).1
  refine ⟨T.erase b,?_⟩
  unfold ForbiddenF
  rw [insert_erase bt,card_erase_of_mem bt,hc]
  refine ⟨w.subset sub,rfl,lt,?_,e⟩
  intro h
  obtain ⟨j,hj,hje⟩ := h.ends (by decide)
  exact (lt j hj).not_ge (endonly j (mem_of_mem_erase hj) (hje.mono (erase_subset _ _)))

private theorem makeJ (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (sz : R.card = 25)
    (ea : a ∈ F.endpoints R) (eb : b ∈ F.endpoints R) (ab : a < b)
    (ma : ∀ i ∈ F.endpoints R, a ≤ i) (mb : ∀ i ∈ F.endpoints R, i ≠ a → b ≤ i)
    (hz : z ∈ R) (bz : b < z) : ∃ W, F.ForbiddenJ K W a b z := by
  let L := R.filter (· < a)
  have le : 21 ≤ L.card := by
    have h := prefix_size w gp avoid ea eb ab mb hz bz
    unfold L
    omega
  obtain ⟨x,hx,i,hi,j,hj,k,hk,p,hp,ca,cb⟩ := w.transfer gp avoid ea eb hz ab bz
  have path : F.Path5 true x i j k p :=
    ⟨ca.ma,ca.mb,ca.md,ca.me,ca.mf,ca.lab,ca.lbd,ca.lde,ca.lef,ca.tabd,ca.tbde,ca.tdef⟩
  have sr : ({x,i,j,k,p} : Finset ℝ) ⊆ R := insert_subset hx (insert_subset hi
    (insert_subset hj (insert_subset hk (singleton_subset_iff.mpr hp))))
  have sl : ({x,i,j,k,p} : Finset ℝ) ⊆ L := fun u hu =>
    mem_filter.mpr ⟨sr hu,(path.span.2.2 _ hu).2.trans_lt ca.lfg⟩
  obtain ⟨W,hw,sw,ln⟩ := exists_subsuperset_card_eq sl (by rw [path.card]; decide) le
  have wr : W ⊆ R := Subset.trans sw (filter_subset _ _)
  have early : ∀ i ∈ W, i < a := fun _ h => (mem_filter.mp (sw h)).2
  refine ⟨W,w.subset (insert_subset (mem_endpoints.mp ea).1 (insert_subset
    (mem_endpoints.mp eb).1 (insert_subset hz wr))),ln,early,ab,bz,?_,x,hw (by simp),
    i,hw (by simp),j,hw (by simp),k,hw (by simp),p,hw (by simp),ca,cb⟩
  intro h
  obtain ⟨u,hu,eu⟩ := h.ends (by decide)
  exact (early _ hu).not_ge (ma u (mem_endpoints.mpr ⟨wr hu,eu.mono wr⟩))

theorem split_cases (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (term : F.Terminal) (sz : R.card = 25) :
    (∃ W e, F.ForbiddenF K W e) ∨ (∃ W a b z, F.ForbiddenJ K W a b z) := by
  obtain ⟨a,ea,b,eb,ab,ma,mb⟩ := first_two w gp avoid term sz
  by_cases h : ∀ i ∈ R, i ≤ b
  · obtain ⟨W,hw⟩ := makeF w gp avoid term sz ea eb ab mb h
    exact .inl ⟨W,b,hw⟩
  push Not at h
  obtain ⟨z,hz,bz⟩ := h
  obtain ⟨W,hw⟩ := makeJ w gp avoid sz ea eb ab ma mb hz bz
  exact .inr ⟨W,a,b,z,hw⟩

end ES7.Frame
