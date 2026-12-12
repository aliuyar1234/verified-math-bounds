import ES7.Fixed

noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {K R W : Finset ℝ} {a b e v : ℝ} {m : ℕ}

theorem mem_high : a ∈ F.high W ↔ a ∈ W ∧ F.Ends true W 5 a := by
  classical
  exact mem_filter

theorem Path6.high_before (p : F.Path6 true a b d i j e)
    (ha : a ∈ W) (hb : b ∈ W) (hd : d ∈ W) (hi : i ∈ W) (hj : j ∈ W) :
    j ∈ F.high W := by
  have q : F.Path5 true a b d i j :=
    ⟨p.ma,p.mb,p.md,p.me,p.mf,p.lab,p.lbd,p.lde,p.lef,p.tabd,p.tbde,p.tdef⟩
  exact mem_high.mpr ⟨hj,_,insert_subset ha (insert_subset hb
    (insert_subset hd (insert_subset hi (singleton_subset_iff.mpr hj)))),q.card,
    q.chain,q.span.2.1,fun k hk => (q.span.2.2 k hk).2⟩

/-- An ordinary point immediately before the endpoint, or the last high
point, is far enough to the left for its retained cup to fit. -/
theorem fall_of_end (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (sw : W ⊆ R) (no : ¬ F.Has true W 6)
    (early : ∀ i ∈ W, i < a) (ea : F.Ends true (insert a W) 6 a)
    (aa : a ∈ F.Q) (hv : v ∈ W) (mx : ∀ i ∈ F.high W, i ≤ v) : F.Falls v a := by
  obtain ⟨x,hx,i,hi,j,hj,k,hk,p,hp,path⟩ :=
    end_path (insert_subset aa (Subset.trans sw w.sub)) ea
  have ww : ∀ y ∈ insert a W, y < a → y ∈ W :=
    fun _ hy ya => (mem_insert.mp hy).resolve_left ya.ne
  have pa := path.lfg
  have ka := path.lef.trans pa
  have ja := path.lde.trans ka
  have ia := path.lbd.trans ja
  have wp := ww p hp pa
  have wk := ww k hk ka
  have wj := ww j hj ja
  have wi := ww i hi ia
  have wx := ww x hx (path.lab.trans ia)
  have w' := w.subset sw
  have ord : v ∉ F.endpoints W := fun h => no (mem_endpoints.mp h).2.has
  exact w'.falls gp avoid path wx wi wj wk wp hv
    (mx p (path.high_before wx wi wj wk wp)) (early _ hv) ord

theorem high_cap (gp : GeneralPosition S) (sw : W ⊆ F.Q)
    (no : ¬ F.Has true W 6) (ha : a ∈ F.high W) (hb : b ∈ W) (ab : a < b) :
    F.inc W false 1 a b := by
  obtain ⟨U,hu,sz,cu,au,mx⟩ := (mem_high.mp ha).2
  obtain ⟨i,hi,ia,last⟩ := penultimate au (by omega) mx
  rcases turn_cases gp true (sw (hu hi)) (sw (hu au)) (sw hb) ia ab with pos | neg
  · have bn : b ∉ U := fun h => ab.not_ge (mx b h)
    exact (no ⟨insert b U,insert_subset hb hu,by rw [card_insert_of_notMem bn,sz],
      cu.append (Subset.trans hu sw) hi au (sw hb) ia ab last pos⟩).elim
  exact inc.next inc.zero (hu hi) ia neg

/-- Requirements on the 27 selected points, before introducing ranks. -/
structure Selection (F : Frame S) (K R W : Finset ℝ) (m : ℕ) (p : ℕ → ℝ) : Prop where
  size : m = 14 ∨ m = 16
  sub : W ⊆ R
  no : ¬ F.Has true W 6
  mem : ∀ i, i < 27 → p i ∈ F.Q
  ord : ∀ i j, i < j → j < 27 → p i < p j
  core : ∀ i, i < m → p i ∈ W
  high : ∀ i, 4 ≤ i → i < m → p i ∈ F.high W
  rejected : ∀ i, m+5 ≤ i → i ≤ 21 → p i ∈ R
  endp : ∀ i, m+5 ≤ i → i < 21 → F.Ends true R 6 (p i)
  cups : ∀ i j k, i < j → j < k → k < 27 →
    (k ≤ 4 ∨ (m ≤ i+1 ∧ k < m+5) ∨ (21 ≤ i) ∨ (m = 14 ∧ 19 ≤ i ∧ k ≤ 21)) →
    F.turn true (p i) (p j) (p k)

def Selection.model {p : ℕ → ℝ} (D : F.Selection K R W m p) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (w : F.Witnesses K R) : Fixed m := by
  let V := W ∪ F.Q.filter (p (m-1) < ·)
  have wm : W ⊆ F.Q := Subset.trans D.sub w.sub
  have wv : W ⊆ V := subset_union_left
  have vq : V ⊆ F.Q := union_subset wm (filter_subset _ _)
  have size := D.size
  have pv : ∀ i, i < 27 → p i ∈ V := by
    intro i hi
    rcases lt_or_ge i m with h | h
    · exact wv (D.core i h)
    exact mem_union_right _ (mem_filter.mpr ⟨D.mem i hi,D.ord _ _ (by omega) hi⟩)
  have inR : ∀ j, j < m ∨ m+5 ≤ j ∧ j ≤ 21 → p j ∈ R := by
    rintro j (h | ⟨lo,hi⟩)
    · exact D.sub (D.core j h)
    exact D.rejected j lo hi
  refine ⟨S,gp,avoid,F,V,vq,p,pv,D.ord,D.cups,?_,?_,?_,?_,?_⟩
  · intro i j ij jm h
    have last := D.ord i (m-1) (by omega) (by omega)
    have h' : F.inc W true 4 (p i) (p j) := by
      apply h.restrict
      intro x hx xi
      exact (mem_union.mp hx).resolve_right (fun hh =>
        (mem_filter.mp hh).2.not_ge (xi.trans last).le)
    exact D.no (h'.witness wm (D.core i (by omega)) (D.core j jm) (D.ord _ _ ij (by omega))).1.has
  · intro i j ij r h
    have hj : j < 27 := by omega
    exact w.no_cap_end gp avoid _ (inR _ r)
      ((h.widen vq).witness Subset.rfl (D.mem i (by omega)) (D.mem j hj) (D.ord _ _ ij hj)).1
  · intro i j ij r
    have hj : j < 27 := by omega
    obtain ⟨q,hq,jq,neg⟩ := w.no_prepend gp avoid (inR j r) (D.mem i (by omega)) (D.ord _ _ ij hj)
    exact out.next out.zero (w.bal.1 hq) jq neg
  · intro i j lo ij jm
    exact (high_cap gp wm D.no (D.high i lo (ij.trans jm)) (D.core j jm)
      (D.ord i j ij (by omega))).widen wv
  intro i j lo hi ij hj h
  exact w.no_start_four gp avoid (D.endp i lo hi)
    (h.witness Subset.rfl (D.mem i (by omega)) (D.mem j hj) (D.ord _ _ ij hj)).1

end ES7.Frame
