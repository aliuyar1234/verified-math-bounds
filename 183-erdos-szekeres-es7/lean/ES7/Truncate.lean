import ES7.Greedy

noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {K R T V W : Finset ℝ} {a b d x y z : ℝ}

theorem nonextension (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (sub : T ⊆ F.Q) (size : T.card = 6) (ch : F.chain true T)
    (ha : a ∈ T) (hb : b ∈ T) (hd : d ∈ F.Q) (ab : a < b) (bd : b < d)
    (last : ∀ i ∈ T, i ≠ b → i ≤ a) : F.turn false a b d := by
  rcases turn_cases gp true (sub ha) (sub hb) hd ab bd with pos | neg
  · have dn : d ∉ T := fun ht => (ab.trans bd).not_ge (last _ ht bd.ne')
    have h := single_bound avoid (insert_subset hd sub) (ch.append sub ha hb hd ab bd last pos)
    rw [card_insert_of_notMem dn,size] at h
    omega
  exact neg

/-- Replace a cup's last vertex by an intervening point above the last edge. -/
theorem replace_last (gp : GeneralPosition S)
    (sub : T ⊆ F.Q) (size : T.card = 6) (ch : F.chain true T)
    (ha : a ∈ T) (hb : b ∈ T) (hx : x ∈ F.Q) (ax : a < x) (xb : x < b)
    (last : ∀ i ∈ T, i ≠ b → i ≤ a) (neg : F.turn false a x b) :
    F.chain true (insert x (T.erase b)) ∧ (insert x (T.erase b)).card = 6 := by
  have ae : a ∈ T.erase b := mem_erase.mpr ⟨(ax.trans xb).ne,ha⟩
  have es : T.erase b ⊆ F.Q := Subset.trans (erase_subset _ _) sub
  have mx : ∀ i ∈ T.erase b, i ≤ a :=
    fun i hi => last i (mem_erase.mp hi).2 (mem_erase.mp hi).1
  have card : (T.erase b).card = 5 := by rw [card_erase_of_mem hb,size]
  obtain ⟨u,hu,ua,pen⟩ := penultimate ae (by omega) mx
  have pos : F.turn true u a x := by
    rcases turn_cases gp true (es hu) (sub ha) hx ua ax with h | h
    · exact h
    exact ((ch u (mem_of_mem_erase hu) a ha b hb ua (ax.trans xb)).flip
      (join (es hu) (sub ha) hx (sub hb) ua ax xb h neg).1).elim
  exact ⟨(ch.subset (erase_subset _ _)).append es hu ae hx ua ax pen pos,by
    rw [card_insert_of_notMem (fun h => ax.not_ge (mx _ h)),card]⟩

private theorem truncate_balanced (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (sub : W ⊆ F.Q) (vs : V ⊆ F.Q) (cup : F.chain true V)
    (no : ¬ F.Has true W 6) (xw : x ∈ W) (xv : x ∈ V)
    (mx : ∀ i ∈ W, i ≤ x) (mn : ∀ i ∈ V, x ≤ i)
    (zv : z ∈ V) (last : ∀ i ∈ V, i ≤ z) (xz : x < z) :
    F.Balanced (W ∪ V.erase z) := by
  let B := W ∪ V.erase z
  have bs : B ⊆ F.Q := union_subset sub (Subset.trans (erase_subset _ _) vs)
  have late : ∀ i ∈ B, x ≤ i → i ∈ V := by
    intro i hi xi
    rcases mem_union.mp hi with hw | hv
    · exact (xi.antisymm (mx _ hw)) ▸ xv
    exact mem_of_mem_erase hv
  have early : ∀ i ∈ B, i ≤ x → i ∈ W := by
    intro i hi ix
    rcases mem_union.mp hi with hw | hv
    · exact hw
    exact (ix.antisymm (mn _ (mem_of_mem_erase hv))).symm ▸ xw
  refine ⟨bs,?_⟩
  rintro (_|_)
  · exact no_six_cap avoid bs
  rintro ⟨T,ts,sz,ch⟩
  have tq := Subset.trans ts bs
  obtain ⟨b,hb,mb⟩ := exists_max_image T id (card_pos.mp (by omega))
  change ∀ i ∈ T, i ≤ b at mb
  have xb : x < b := by
    by_contra! h
    exact no ⟨T,fun i hi => early i (ts hi) ((mb _ hi).trans h),sz,ch⟩
  have bv := late b (ts hb) xb.le
  have bz : b < z := by
    refine (last _ bv).lt_of_ne ?_
    intro e
    rcases mem_union.mp (ts hb) with hw | hv
    · exact xz.not_ge (e ▸ mx _ hw)
    exact (mem_erase.mp hv).1 e
  obtain ⟨a,ha,ab,pen⟩ := penultimate hb (by omega) mb
  have neg := nonextension gp avoid tq sz ch ha hb (vs zv) ab bz pen
  have ax : a < x := by
    by_contra! h
    exact (cup a (late a (ts ha) h) b bv z zv ab bz).flip neg
  have neg' : F.turn false a x b := by
    rcases turn_cases gp true (tq ha) (vs xv) (vs bv) ax xb with pos | neg'
    · exact ((join (tq ha) (vs xv) (vs bv) (vs zv) ax xb bz pos
        (cup x xv b bv z zv xb bz)).2.flip neg).elim
    exact neg'
  obtain ⟨cc,cs⟩ := replace_last gp tq sz ch ha hb (sub xw) ax xb pen neg'
  refine no ⟨_,insert_subset xw ?_,cs,cc⟩
  intro i hi
  obtain ⟨ne,it⟩ := mem_erase.mp hi
  exact early i (ts it) ((pen i it ne).trans ax.le)

theorem Witnesses.truncation (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (term : F.Terminal) (no : ¬ F.Has true R 6) :
    R.card ≤ 23 := by
  rcases R.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨x,hx,mx⟩ := exists_max_image R id h
  obtain ⟨V,hv,sz,cup,xv,mn⟩ := w.full x hx
  obtain ⟨z,hz,mz⟩ := exists_max_image V id (card_pos.mp (by omega))
  obtain ⟨y,hy,xy,_⟩ := second xv (by omega) mn
  have xz := xy.trans_le (show y ≤ z from mz _ hy)
  have bal := truncate_balanced gp avoid w.sub hv cup no hx xv mx mn hz mz xz
  apply term _ bal R subset_union_left true (w.no_cap gp avoid) x hx
  refine .inl ⟨mx,V.erase z,subset_union_right,?_,cup.subset (erase_subset _ _),
    mem_erase.mpr ⟨xz.ne,xv⟩,fun i hi => mn i (mem_of_mem_erase hi)⟩
  rw [card_erase_of_mem hz,sz]

end ES7.Frame
