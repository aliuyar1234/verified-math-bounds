import ES7.Chains

/-! Convex polygons from a single chain, the removed vertex, and opposite chains. -/
noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {c : Bool} {T U : Finset ℝ} {a b : ℝ}

private theorem neighbor (ht : 2 ≤ T.card) {x : ℝ} (hx : x ∈ T) :
    ∃ i ∈ T, ∃ j ∈ T, i < j ∧ (x = i ∨ x = j) ∧ ∀ k ∈ T, k ≠ i → k ≠ j → k < i ∨ j < k := by
  by_cases h : (T.filter (x < ·)).Nonempty
  · obtain ⟨j,hj,hmin⟩ := exists_min_image _ id h
    obtain ⟨jt,xj⟩ := mem_filter.mp hj
    refine ⟨x,hx,j,jt,xj,.inl rfl,?_⟩
    intro k hk ki kj
    rcases ki.lt_or_gt with kx | kx
    · exact .inl kx
    exact .inr ((show j ≤ k from hmin k (mem_filter.mpr ⟨hk,kx⟩)).lt_of_ne kj.symm)
  obtain ⟨i,hi,hmax⟩ := exists_max_image (T.erase x) id
    (card_pos.mp (by rw [card_erase_of_mem hx]; omega))
  obtain ⟨ix,it⟩ := mem_erase.mp hi
  have mx : ∀ k ∈ T, k ≤ x :=
    fun k hk => le_of_not_gt (fun h' => h ⟨k,mem_filter.mpr ⟨hk,h'⟩⟩)
  refine ⟨i,it,x,hx,(mx _ it).lt_of_ne ix,.inr rfl,?_⟩
  intro k hk ki kx
  exact .inl ((show k ≤ i from hmax k (mem_erase.mpr ⟨kx,hk⟩)).lt_of_ne ki)

private theorem edge {i j : ℝ} (hc : F.chain c T) (hi : i ∈ T) (hj : j ∈ T)
    (ij : i < j) (gap : ∀ k ∈ T, k ≠ i → k ≠ j → k < i ∨ j < k) :
    ∀ k ∈ T, k ≠ i → k ≠ j → F.turn c i j k := by
  intro k hk ki kj
  rcases gap k hk ki kj with h | h
  · have h' := hc _ hk _ hi _ hj h ij
    unfold turn at *
    rwa [cyclic (F.pt k)] at h'
  exact hc _ hi _ hj _ hk ij h

private theorem flip_support {A : Finset Point} {x i j : Point}
    (ij : i ≠ j) (hi : x = i ∨ x = j)
    (hs : ∀ k ∈ A, k ≠ i → k ≠ j → 0 < side c * det i j k) :
    ∃ y : Point, ∃ d : Bool, x ≠ y ∧ ∀ z ∈ A, z ≠ x → z ≠ y → 0 < side d * det x y z := by
  rcases hi with rfl | rfl
  · exact ⟨j,c,ij,hs⟩
  refine ⟨i,!c,ij.symm,?_⟩
  intro z hz zj zi
  rw [side_flip, cyclic, swap, neg_mul_neg]
  exact hs z hz zi zj

theorem single_bound (avoid : ¬ HasHeptagon S) (sub : T ⊆ F.Q)
    (hc : F.chain c T) : T.card ≤ 6 := by
  by_contra! h
  have hi := F.inj.mono (show (↑T : Set ℝ) ⊆ ↑F.Q from sub)
  have sup : Supported (T.image F.pt) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hit,j,hjt,ij,he,hgap⟩ := neighbor (by omega : 2 ≤ T.card) hk
    refine flip_support (c := c) (fun e => ij.ne (hi hit hjt e))
      (he.imp (congrArg F.pt) (congrArg F.pt)) ?_
    intro z hz zi zj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    exact edge hc hit hjt ij hgap l hl (fun e => zi (congrArg F.pt e)) (fun e => zj (congrArg F.pt e))
  have card := avoiding avoid (image_subset_iff.mpr fun k hk => F.mem k (sub hk)) sup
  rw [card_image_of_injOn hi] at card
  omega

theorem cap_bound (avoid : ¬ HasHeptagon S) (sub : T ⊆ F.Q)
    (hc : F.chain false T) : T.card ≤ 5 := by
  by_contra! h
  have hi := F.inj.mono (show (↑T : Set ℝ) ⊆ ↑F.Q from sub)
  have sup : Supported (insert F.o (T.image F.pt)) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · obtain ⟨i,hit,hmin⟩ := exists_min_image T id (card_pos.mp (by omega))
      refine ⟨F.pt i,false,(F.different i (sub hit)).symm,?_⟩
      intro z hz zo zi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ((mem_insert.mp hz).resolve_left zo)
      have ik : i < k := (show i ≤ k from hmin _ hk).lt_of_ne
        (fun e => zi (congrArg F.pt e.symm))
      simpa [side] using F.left _ (sub hit) _ (sub hk) ik
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hit,j,hjt,ij,he,hgap⟩ := neighbor (by omega : 2 ≤ T.card) hk
    refine flip_support (c := false) (fun e => ij.ne (hi hit hjt e))
      (he.imp (congrArg F.pt) (congrArg F.pt)) ?_
    intro z hz zi zj
    rcases mem_insert.mp hz with rfl | hz
    · rw [← cyclic F.o]
      simpa [side] using F.left _ (sub hit) _ (sub hjt) ij
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    exact edge hc hit hjt ij hgap l hl (fun e => zi (congrArg F.pt e)) (fun e => zj (congrArg F.pt e))
  have card := avoiding avoid (insert_subset F.root
    (image_subset_iff.mpr fun k hk => F.mem k (sub hk))) sup
  have ho : F.o ∉ T.image F.pt := by
    intro hm
    obtain ⟨i,hii,he⟩ := mem_image.mp hm
    exact F.different i (sub hii) he
  rw [card_insert_of_notMem ho, card_image_of_injOn hi] at card
  omega

/-- Barycentric expansion about the two endpoints and the removed point.
This handles all possible interleavings of the two chains at once. -/
private theorem crossing {i j k : ℝ} (ha : a ∈ F.Q) (hb : b ∈ F.Q)
    (hi : i ∈ F.Q) (hj : j ∈ F.Q) (hk : k ∈ F.Q)
    (ak : a < k) (kb : k < b) (ij : i < j)
    (A : 0 ≤ side c * det (F.pt i) (F.pt j) (F.pt a))
    (B : 0 ≤ side c * det (F.pt i) (F.pt j) (F.pt b))
    (K : F.turn (!c) a k b) : F.turn c i j k := by
  have R := F.left _ ha _ hb (ak.trans kb)
  have R₁ := F.left _ hk _ hb kb
  have R₂ := F.left _ ha _ hk ak
  have R₃ := F.left _ hi _ hj ij
  unfold turn at *
  rw [side_flip, neg_mul, ← mul_neg] at K
  apply pos_of_mul_neg_left _ R.le
  have h := add_neg_of_nonpos_of_neg (add_nonpos (mul_nonpos_of_nonneg_of_nonpos A R₁.le)
    (mul_nonpos_of_nonneg_of_nonpos B R₂.le)) (mul_neg_of_pos_of_neg K R₃)
  convert h using 1
  unfold det
  ring

private theorem together (sub : T ⊆ F.Q) (sub' : U ⊆ F.Q)
    (tt : Between T a b) (uu : Between U a b) (hc : F.chain c T) (hd : F.chain (!c) U)
    (ab : a < b) {x : ℝ} (hx : x ∈ T) :
    ∃ y : Point, ∃ d : Bool, F.pt x ≠ y ∧
       ∀ z ∈ (T ∪ U).image F.pt, z ≠ F.pt x → z ≠ y → 0 < side d * det (F.pt x) y z := by
  have ht := one_lt_card.mpr ⟨a,tt.1,b,tt.2.1,ab.ne⟩
  obtain ⟨i,hit,j,hjt,ij,he,hgap⟩ := neighbor ht hx
  have ed := edge hc hit hjt ij hgap
  have weak : ∀ k ∈ T, 0 ≤ side c * det (F.pt i) (F.pt j) (F.pt k) := by
    intro k hk
    by_cases ki : k = i
    · simp [ki]
    by_cases kj : k = j
    · simp [kj]
    exact (ed k hk ki kj).le
  refine flip_support (c := c) (fun e => ij.ne (F.inj (sub hit) (sub hjt) e))
    (he.imp (congrArg F.pt) (congrArg F.pt)) ?_
  intro z hz zi zj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  by_cases kt : k ∈ T
  · exact ed k kt (fun e => zi (congrArg F.pt e)) (fun e => zj (congrArg F.pt e))
  have ku := (mem_union.mp hk).resolve_left kt
  have ak := (uu.2.2 k ku).1.lt_of_ne (fun e => kt (e ▸ tt.1))
  have kb := (uu.2.2 k ku).2.lt_of_ne (fun e => kt (e.symm ▸ tt.2.1))
  exact crossing (sub tt.1) (sub tt.2.1) (sub hit) (sub hjt) (sub' ku) ak kb ij
    (weak a tt.1) (weak b tt.2.1) (hd a uu.1 k ku b uu.2.1 ak kb)

theorem polygon_bound (avoid : ¬ HasHeptagon S) (sub : T ⊆ F.Q) (sub' : U ⊆ F.Q)
    (tt : Between T a b) (uu : Between U a b) (hc : F.chain c T) (hd : F.chain (!c) U)
    (ab : a < b) : T.card + U.card ≤ 8 := by
  have sup : Supported ((T ∪ U).image F.pt) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hx with ht | hu
    · exact together sub sub' tt uu hc hd ab ht
    rw [union_comm]
    exact together sub' sub uu tt hd (by simpa using hc) ab hu
  have subu := union_subset sub sub'
  have card := avoiding avoid (image_subset_iff.mpr fun k hk => F.mem k (subu hk)) sup
  rw [card_image_of_injOn (F.inj.mono (show (↑(T ∪ U) : Set ℝ) ⊆ ↑F.Q from subu))] at card
  have overlap : T ∩ U ⊆ ({a,b} : Finset ℝ) := by
    intro x hx
    obtain ⟨xt,xu⟩ := mem_inter.mp hx
    simp only [mem_insert, mem_singleton]
    by_contra! hn
    have ax := (tt.2.2 x xt).1.lt_of_ne hn.1.symm
    have xb := (tt.2.2 x xt).2.lt_of_ne hn.2
    exact (hc a tt.1 x xt b tt.2.1 ax xb).flip (hd a uu.1 x xu b uu.2.1 ax xb)
  have h := card_le_card overlap
  rw [card_pair ab.ne] at h
  have he := card_union_add_card_inter T U
  omega

end ES7.Frame
