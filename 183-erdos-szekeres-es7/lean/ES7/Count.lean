import ES7.Polygon

/-! Cup-cap recursion and the two-sided count for a balanced set. -/
noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {c : Bool} {T U : Finset ℝ} {a b : ℝ} {m n : ℕ}

theorem Ends.has (h : F.Ends c T n a) : F.Has c T n := by
  obtain ⟨W,hw,hn,hc,_⟩ := h
  exact ⟨W,hw,hn,hc⟩

theorem Starts.has (h : F.Starts c T n a) : F.Has c T n := by
  obtain ⟨W,hw,hn,hc,_⟩ := h
  exact ⟨W,hw,hn,hc⟩

theorem Has.ends (h : F.Has c T n) (hn : 0 < n) :
    ∃ a ∈ T, F.Ends c T n a := by
  obtain ⟨W,hw,he,hc⟩ := h
  obtain ⟨a,ha,hm⟩ := exists_max_image W id (card_pos.mp (he.symm ▸ hn))
  exact ⟨a,hw ha,W,hw,he,hc,ha,hm⟩

theorem Has.starts (h : F.Has c T n) (hn : 0 < n) :
    ∃ a ∈ T, F.Starts c T n a := by
  obtain ⟨W,hw,he,hc⟩ := h
  obtain ⟨a,ha,hm⟩ := exists_min_image W id (card_pos.mp (he.symm ▸ hn))
  exact ⟨a,hw ha,W,hw,he,hc,ha,hm⟩

theorem Ends.mono (h : F.Ends c T n a) (sub : T ⊆ U) : F.Ends c U n a := by
  obtain ⟨W,hw,hh⟩ := h
  exact ⟨W,Subset.trans hw sub,hh⟩

theorem Starts.mono (h : F.Starts c T n a) (sub : T ⊆ U) : F.Starts c U n a := by
  obtain ⟨W,hw,hh⟩ := h
  exact ⟨W,Subset.trans hw sub,hh⟩

theorem penultimate (ha : a ∈ T) (sz : 2 ≤ T.card) (mx : ∀ i ∈ T, i ≤ a) :
    ∃ i ∈ T, i < a ∧ ∀ j ∈ T, j ≠ a → j ≤ i := by
  obtain ⟨i,hi,hm⟩ := exists_max_image (T.erase a) id
    (card_pos.mp (by rw [card_erase_of_mem ha]; omega))
  obtain ⟨ia,it⟩ := mem_erase.mp hi
  exact ⟨i,it,(mx i it).lt_of_ne ia,fun j hj h => hm j (mem_erase.mpr ⟨h,hj⟩)⟩

theorem second (ha : a ∈ T) (sz : 2 ≤ T.card) (mn : ∀ i ∈ T, a ≤ i) :
    ∃ i ∈ T, a < i ∧ ∀ j ∈ T, j ≠ a → i ≤ j := by
  obtain ⟨i,hi,hm⟩ := exists_min_image (T.erase a) id
    (card_pos.mp (by rw [card_erase_of_mem ha]; omega))
  obtain ⟨ia,it⟩ := mem_erase.mp hi
  exact ⟨i,it,(mn i it).lt_of_ne ia.symm,fun j hj h => hm j (mem_erase.mpr ⟨h,hj⟩)⟩

theorem junction (gp : GeneralPosition S) (sub : T ⊆ F.Q)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (left : F.Ends c T m a) (right : F.Starts (!c) T n a) :
    F.Has c T (m+1) ∨ F.Has (!c) T (n+1) := by
  obtain ⟨V,hv,hvm,cv,av,mx⟩ := left
  obtain ⟨W,hw,hwn,cw,aw,mn⟩ := right
  obtain ⟨i,hi,ia,last⟩ := penultimate av (hm.trans_eq hvm.symm) mx
  obtain ⟨j,hj,aj,first⟩ := second aw (hn.trans_eq hwn.symm) mn
  rcases turn_cases gp c (sub (hv hi)) (sub (hv av)) (sub (hw hj)) ia aj with yes | no
  · exact .inl ⟨insert j V,insert_subset (hw hj) hv, by
      rw [card_insert_of_notMem (fun hj' => aj.not_ge (mx j hj')),hvm],
      cv.append (Subset.trans hv sub) hi av (sub (hw hj)) ia aj last yes⟩
  exact .inr ⟨insert i W,insert_subset (hv hi) hw, by
    rw [card_insert_of_notMem (fun hi' => ia.not_ge (mn i hi')),hwn],
    cw.prepend (Subset.trans hw sub) (sub (hv hi)) aw hj ia aj first no⟩

private theorem two_bound (no : ¬ F.Has c T 2) : T.card ≤ 1 := by
  by_contra! h
  obtain ⟨W,hw,he⟩ := exists_subset_card_eq (show 2 ≤ T.card from h)
  refine no ⟨W,hw,he,?_⟩
  intro i hi j hj k hk ij jk
  have hc : ({i,j,k} : Finset ℝ) ⊆ W := insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
  have lt := card_le_card hc
  rw [card_insert_of_notMem (by simp [ij.ne, (ij.trans jk).ne]), card_pair jk.ne, he] at lt
  omega

theorem cup_cap (gp : GeneralPosition S) (sub : T ⊆ F.Q)
    (p q : ℕ) (no : ¬ F.Has c T (p+2)) (no' : ¬ F.Has (!c) T (q+2)) :
    T.card ≤ Nat.choose (p+q) p := by
  classical
  induction p generalizing q T with
  | zero => simpa using two_bound no
  | succ p ih =>
    induction q generalizing T with
    | zero => simpa using two_bound no'
    | succ q ih' =>
      let A := T.filter (F.Ends c T (p+2))
      let B := T.filter (fun x => ¬ F.Ends c T (p+2) x)
      have sa : A ⊆ T := filter_subset _ _
      have sb : B ⊆ T := filter_subset _ _
      have ca : ¬ F.Has (!c) A (q+2) := by
        intro h
        obtain ⟨x,hx,hs⟩ := h.starts (by omega)
        exact (junction gp sub (by omega : 2 ≤ p+2) (by omega : 2 ≤ q+2)
          (mem_filter.mp hx).2 (hs.mono sa)).elim no no'
      have cb : ¬ F.Has c B (p+2) := by
        intro h
        obtain ⟨x,hx,hs⟩ := h.ends (by omega)
        exact (mem_filter.mp hx).2 (hs.mono sb)
      have ha := ih' (Subset.trans sa sub) (fun h => no (h.mono sa)) ca
      have hb := ih (Subset.trans sb sub) (q+1) cb (fun h => no' (h.mono sb))
      have total : A.card + B.card = T.card := card_filter_add_card_filter_not _
      rw [show p.succ + q.succ = (p+q+1)+1 by omega, Nat.choose_succ_succ']
      rw [show p.succ + q = p+q+1 by omega] at ha
      rw [show p+ (q+1) = p+q+1 by omega] at hb
      omega

theorem no_seven (avoid : ¬ HasHeptagon S) (sub : T ⊆ F.Q) : ¬ F.Has c T 7 := by
  rintro ⟨W,hw,he,hc⟩
  have h := single_bound avoid (Subset.trans hw sub) hc
  omega

theorem no_six_cap (avoid : ¬ HasHeptagon S) (sub : T ⊆ F.Q) : ¬ F.Has false T 6 := by
  rintro ⟨W,hw,he,hc⟩
  have h := cap_bound avoid (Subset.trans hw sub) hc
  omega

def Balanced (F : Frame S) (K : Finset ℝ) : Prop :=
  K ⊆ F.Q ∧ ∀ c, ¬ F.Has c K 6

/-- Two orientations of the terminal exclusion. The ambient set can include
points after or before the core. -/
def Terminal (F : Frame S) : Prop :=
  ∀ K, F.Balanced K → ∀ T ⊆ K, ∀ c : Bool, (¬ F.Has (!c) T 5) →
    ∀ x ∈ T, ((∀ y ∈ T, y ≤ x) ∧ F.Starts c K 5 x) ∨
      ((∀ y ∈ T, x ≤ y) ∧ F.Ends c K 5 x) → T.card ≤ 23

variable {K : Finset ℝ}
theorem Balanced.disjoint (bal : F.Balanced K) (gp : GeneralPosition S)
    (endp : F.Ends (!c) K 5 a) (start : F.Starts c K 5 a) : False := by
  have h := junction gp bal.1 (by decide : 2 ≤ 5) (by decide : 2 ≤ 5) endp
    (by simpa using start)
  exact h.elim (bal.2 _) (bal.2 _)

theorem crossing_count (gp : GeneralPosition S) (term : F.Terminal) (bal : F.Balanced K)
    (ha : a ∈ K) (hb : b ∈ K) (early : F.Ends (!c) K 5 b) (late : F.Starts c K 5 a)
    (ba : b < a) (minB : ∀ x ∈ K, F.Ends (!c) K 5 x → b ≤ x)
    (maxA : ∀ x ∈ K, F.Starts c K 5 x → x ≤ a) : K.card ≤ 46 := by
  classical
  let L := K.filter fun x => x ≤ a ∧ ¬ F.Ends (!c) K 5 x
  let R := K.filter fun x => b ≤ x ∧ ¬ F.Starts c K 5 x
  have sl : L ⊆ K := filter_subset _ _
  have sr : R ⊆ K := filter_subset _ _
  have left : ¬ F.Has (!c) L 5 := by
    intro h
    obtain ⟨x,hx,e⟩ := h.ends (by decide)
    exact (mem_filter.mp hx).2.2 (e.mono sl)
  have right : ¬ F.Has c R 5 := by
    intro h
    obtain ⟨x,hx,e⟩ := h.starts (by decide)
    exact (mem_filter.mp hx).2.2 (e.mono sr)
  have hl := term K bal L sl c left a
    (mem_filter.mpr ⟨ha,le_rfl,fun e => bal.disjoint gp e late⟩)
    (.inl ⟨fun _ h => (mem_filter.mp h).2.1,late⟩)
  have hr := term K bal R sr (!c) (by simpa using right) b
    (mem_filter.mpr ⟨hb,le_rfl,fun e => bal.disjoint gp early e⟩)
    (.inr ⟨fun _ h => (mem_filter.mp h).2.1,early⟩)
  by_cases cover : K ⊆ L ∪ R
  · have h := (card_le_card cover).trans (card_union_le L R)
    omega
  obtain ⟨x,hx,hx'⟩ := not_subset.mp cover
  simp only [L,R,mem_union,mem_filter,hx,true_and,not_or,not_and,not_not] at hx'
  rcases lt_or_ge x b with lt | ge
  · have e := hx'.1 (lt.trans ba).le
    exact (lt.not_ge (minB x hx e)).elim
  rcases le_or_gt x a with le | lt
  · exact (bal.disjoint gp (hx'.1 le) (hx'.2 ge)).elim
  exact (lt.not_ge (maxA x hx (hx'.2 ge))).elim

theorem balanced_bound (gp : GeneralPosition S) (term : F.Terminal) (bal : F.Balanced K) :
    K.card ≤ 46 := by
  classical
  by_contra! large
  have before : ∀ (d : Bool), ∀ i ∈ K, ∀ j ∈ K, F.Starts d K 5 i →
      F.Ends (!d) K 5 j → i < j := by
    intro d i hi j hj hstart hend
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact lt
    · exact (bal.disjoint gp hend hstart).elim
    let A := K.filter (F.Starts d K 5)
    let B := K.filter (F.Ends (!d) K 5)
    obtain ⟨a,ha,ma⟩ := exists_max_image A id ⟨i,mem_filter.mpr ⟨hi,hstart⟩⟩
    obtain ⟨b,hb,mb⟩ := exists_min_image B id ⟨j,mem_filter.mpr ⟨hj,hend⟩⟩
    have ba : b < a := lt_of_le_of_lt (mb j (mem_filter.mpr ⟨hj,hend⟩))
      (gt.trans_le (ma i (mem_filter.mpr ⟨hi,hstart⟩)))
    exact (large.not_ge (crossing_count gp term bal (mem_filter.mp ha).1
      (mem_filter.mp hb).1 (mem_filter.mp hb).2 (mem_filter.mp ha).2 ba
      (fun x hx he => mb x (mem_filter.mpr ⟨hx,he⟩))
      (fun x hx he => ma x (mem_filter.mpr ⟨hx,he⟩)))).elim
  let E := K.filter fun x => ∃ c, F.Ends c K 5 x
  have small : ∀ T ⊆ K, (∀ x ∈ T, x ∉ E) → T.card ≤ 20 := by
    intro W sw h
    have no : ∀ c, ¬ F.Has c W 5 := by
      intro c' hh
      obtain ⟨x,hx,he⟩ := hh.ends (by decide)
      exact h x hx (mem_filter.mpr ⟨sw hx,c',he.mono sw⟩)
    exact cup_cap gp (Subset.trans sw bal.1) 3 3 (no true) (no false)
  have hen : E.Nonempty := by
    by_contra he
    have h := small K Subset.rfl (fun x _ hx => he ⟨x,hx⟩)
    omega
  obtain ⟨x,hx,mx⟩ := exists_min_image E id hen
  obtain ⟨xk,c',hc⟩ := mem_filter.mp hx
  let L := K.filter (· < x)
  let R := K.filter (fun y => ¬ y < x)
  have hl := small L (filter_subset _ _) (fun y hy hy' => (mem_filter.mp hy).2.not_ge (mx y hy'))
  have sr : R ⊆ K := filter_subset _ _
  have no : ¬ F.Has (!c') R 5 := by
    intro h
    obtain ⟨i,hi,hs⟩ := h.starts (by decide)
    exact (mem_filter.mp hi).2 (before (!c') i (sr hi) x xk (hs.mono sr) (by simpa using hc))
  have hr := term K bal R sr c' no x (mem_filter.mpr ⟨xk,lt_irrefl x⟩)
    (.inr ⟨fun _ h => le_of_not_gt (mem_filter.mp h).2,hc⟩)
  have total : L.card + R.card = K.card := card_filter_add_card_filter_not _
  omega

end ES7.Frame
