import Rota.Ends.Twelve

namespace Rota.Ends
open Set Matroid Function Fifteen

abbrev Indexing := Row → Equiv.Perm Col
def move (p : Indexing) (x : Grid) := (x.1,p x.1 x.2)
theorem move_inj (p : Indexing) : Injective (move p) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have e : i = j := congrArg Prod.fst eq
  subst j
  exact Prod.ext rfl ((p i).injective (congrArg Prod.snd eq))

theorem move_band (p : Indexing) (i : Row) : move p '' band i = band i := by
  rw [band,← range_comp]
  exact (p i).surjective.range_comp (Prod.mk i)

variable {M : Matroid Grid}
theorem moved_rows (hi : ∀ i, M.Indep (band i)) (p : Indexing) :
    ∀ i, (M.comap (move p)).Indep (band i) :=
  fun i => comap_indep_iff.mpr ⟨by rw [move_band]; exact hi i,(move_inj p).injOn⟩

theorem moved_apart (h : Apart M) (p : Indexing) : Apart (M.comap (move p)) := by
  intro X k hk size
  rw [eRk_comap]
  apply h _ k hk
  intro i
  rw [← move_band p i,← image_inter (move_inj p),(move_inj p).encard_image]
  exact size i

/-- Label a second row so that each matched single exchange works.
The two rows are disjoint as sets of positions. -/
theorem match_band {i j : Row}
    (hi : M.IsBase (band i)) (hj : M.Indep (band j)) (ne : j ≠ i) :
    ∃ p : Equiv.Perm (Fin 4), ∀ k,
      M.Indep (insert (j,p k) (band i) \ {(i,k)}) := by
  classical
  have he (a : Fin 4) : (j,a) ∈ M.E := hj.subset_ground ⟨a,rfl⟩
  have hn (a : Fin 4) : (j,a) ∉ band i := fun h => ne (mem_band.mp h)
  let rel (a b : Fin 4) := (i,b) ∈ M.fundCircuit (j,a) (band i)
  have hall : ∀ s : Finset (Fin 4), s.card ≤
      (Finset.univ.filter fun b => ∃ a ∈ s, rel a b).card := by
    intro s
    let t := Finset.univ.filter fun b => ∃ a ∈ s, rel a b
    have sub : Prod.mk j '' (s : Set (Fin 4)) ⊆ M.closure (Prod.mk i '' (t : Set (Fin 4))) := by
      rintro _ ⟨a,ha,rfl⟩
      have hc := hi.fundCircuit_isCircuit (he a) (hn a)
      refine M.closure_subset_closure ?_ (hc.mem_closure_sdiff_singleton_of_mem
        (M.mem_fundCircuit (j,a) (band i)))
      rintro y ⟨hy,hne⟩
      have hrow := (mem_insert_iff.mp (M.fundCircuit_subset_insert _ _ hy)).resolve_left hne
      obtain ⟨k,rfl⟩ := hrow
      exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,hy⟩,rfl⟩
    have inj (q : Row) : Function.Injective (Prod.mk q : Fin 4 → Grid) :=
      fun _ _ e => congrArg Prod.snd e
    have hind := hj.subset (image_subset_range (Prod.mk j) (s : Set (Fin 4)))
    have hh := hind.encard_le_eRk_of_subset sub
    rw [M.eRk_closure_eq,(inj j).encard_image, encard_coe_eq_coe_finsetCard] at hh
    have hh' := hh.trans (M.eRk_le_encard _)
    rw [(inj i).encard_image, encard_coe_eq_coe_finsetCard, Nat.cast_le] at hh'
    exact hh'
  obtain ⟨f,hfi,hf⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp (by convert hall using 1; congr!)
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  refine ⟨e.symm, fun k => ?_⟩
  apply (hi.indep.mem_fundCircuit_iff (by rw [hi.closure_eq]; exact he _) (hn _)).mp
  have h : rel (e.symm k) (e (e.symm k)) := hf _
  rwa [e.apply_symm_apply] at h

theorem matched (base : ∀ i, M.IsBase (band i)) :
    ∃ p : Indexing, Matched (rank (M.comap (move p))) := by
  obtain ⟨p,hp⟩ := match_band (base 0) (base 1).indep (by decide)
  obtain ⟨q,hq⟩ := match_band (base 0) (base 2).indep (by decide)
  let a : Indexing := fun i => if i = 0 then Equiv.refl _ else if i = 1 then p else q
  have ind (i : Row) (ne : i ≠ 0) (k) :
      M.Indep (insert (i,a i k) (band 0) \ {(0,k)}) := by
    fin_cases i
    · exact (ne rfl).elim
    · exact hp k
    exact hq k
  have mask (k : Col) (i : Row) (ne : i ≠ 0) :
      cells ((15 ^^^ bit k.val) ||| bit (4*i.val+k.val)) = insert (i,k) (band 0) \ {(0,k)} := by
    have test : ∀ k : Col, ∀ i : Row, i ≠ 0 → ∀ x : Grid,
        ((15 ^^^ bit k.val) ||| bit (4*i.val+k.val)).testBit (idx x) = true ↔
        (x = (i,k) ∨ x.1 = 0) ∧ x ≠ (0,k) := by decide
    ext x; simp only [cells,mem_ofPred_eq,mem_sdiff,mem_insert_iff,mem_band,mem_singleton_iff]
    exact test k i ne x
  have ge (i : Row) (ne : i ≠ 0) (k : Col) :
      4 ≤ rank (M.comap (move a)) ((15 ^^^ bit k.val) ||| bit (4*i.val+k.val)) := by
    rw [← Nat.cast_le (α := ℕ∞),rank_cast,eRk_comap,mask k i ne,
      image_sdiff (move_inj a),image_insert_eq,image_singleton,move_band]
    change (↑(4:Nat) : ℕ∞) ≤ M.eRk (insert (i,a i k) (band 0) \ {(0,k)})
    rw [(ind i ne k).eRk_eq_encard,← (Set.toFinite _).cast_ncard_eq,Nat.cast_le,
      ncard_sdiff_singleton_of_mem (mem_insert_of_mem _ (show (0,k) ∈ band 0 from ⟨k,rfl⟩)),
      ncard_insert_of_notMem (show (i,a i k) ∉ band 0 from fun m => ne (mem_band.mp m))]
    have card : (band 0).ncard = 4 := by
      rw [band,ncard_range_of_injective (show Injective (Prod.mk (0:Row) : Col → Grid)
        from fun _ _ e => congrArg Prod.snd e),Nat.card_eq_fintype_card,Fintype.card_fin]
    rw [card]
  refine ⟨a,fun k lt j hj => ?_⟩
  rcases hj with rfl|rfl
  · exact ge 1 (by decide) ⟨k,lt⟩
  exact ge 2 (by decide) ⟨k,lt⟩

def reorder (o : Order) (i : Row) (j : Col) :=
  if j = 0 then (0 : Col) else if j = 1 then 1 else if j = 2 then outCol o i else inCol o i

theorem valid_inj {u : Nat} (h : valid u) (i : Row) : Injective (atCol u i) := by
  intro j k e
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h i
    (List.mem_finRange _)) j (List.mem_finRange _)) k (List.mem_finRange _)
  simpa [e] using t

noncomputable def indexOf {u : Nat} (h : valid u) (o : Order) : Indexing := fun i =>
  Equiv.ofBijective (fun j => atCol u i (reorder o i j)) (Finite.injective_iff_bijective.mp
    ((valid_inj h i).comp (show Injective (reorder o i) from
      (show ∀ z r x y, reorder z r x = reorder z r y → x = y by decide) o i)))

theorem cell_mask (u : Nat) (i : Row) (j : Col) :
    cells (cell u i j) = {(i,atCol u i j)} := by
  change cells (bit (idx (i,atCol u i j))) = _
  ext x
  simp [cells,bit,Nat.one_shiftLeft,Nat.testBit_two_pow,idx_injective.eq_iff,eq_comm]

theorem normalized {u : Nat} (h : valid u) {o : Order} (ok : good (rank M) u o) :
    good (rank (M.comap (move (indexOf h o)))) standard 0 := by
  let f := move (indexOf h o)
  have st : ∀ i j, atCol standard i j = j := by decide
  have cm (i j) : f '' cells (cell standard i j) = cells (cell u i (reorder o i j)) := by
    rw [cell_mask,st,image_singleton,cell_mask]; rfl
  have a (i) : f '' cells (edge standard 0 i) = cells (edge u o i) := by
    have left : ∀ i, outCol 0 i = 2 := by decide
    have right : ∀ i, inCol 0 i = 3 := by decide
    rw [edge,left,right,cell_union,image_union,cm,cm,edge,cell_union]; rfl
  have low : f '' cells (triple standard 0) = cells (triple u 0) := by
    simp only [triple,cell_union,image_union,cm]; rfl
  have high : f '' cells (triple standard 1) = cells (triple u 1) := by
    simp only [triple,cell_union,image_union,cm]; rfl
  have eq : rank (M.comap f) = fun s => (M.eRk (f '' cells s)).toNat := by funext s; rw [rank,eRk_comap]
  rw [eq]
  unfold good proper spans
  simp only [cell_union,image_union,low,high,a]
  simpa only [good,proper,spans,rank,cell_union] using ok

end Rota.Ends
