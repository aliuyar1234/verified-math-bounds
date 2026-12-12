import Rota.Transversals

/-! Counting rows and columns in low-rank sets, and choosing a donor. -/
namespace Rota.Reduction
open Set Matroid Initial Function

variable {M : Board} {p : Layout 5} {Y Z B H : Set Point}

theorem count_by (f : Point → Color) (S : Set Point) :
    S.ncard = ∑ i, (S ∩ {x | f x = i}).ncard := by
  classical
  let t := (Set.toFinite S).toFinset
  have h : MapsTo f (↑t : Set Point) (↑(Finset.univ : Finset Color)) := fun _ _ => Finset.mem_univ _
  have eq : S.ncard = t.card := ncard_eq_toFinset_card _
  rw [eq,Finset.card_eq_sum_card_fiberwise h]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ncard_coe_finset]
  congr 1
  ext x
  simp [t]

theorem Sparse.bound (hs : Sparse M) (h : Input M) {r : ℕ} (hr : rk M H = r)
    (lo : 1 ≤ r) (hi : r ≤ 4) : H.ncard ≤ 5 * (r-1) + 2 := by
  classical
  let s := Finset.univ.filter fun i => r ≤ (H ∩ row i).ncard
  have few : s.card ≤ 2 := by
    by_contra! big
    obtain ⟨i,hi',j,hj',k,hk',ij,ik,jk⟩ := Finset.two_lt_card.mp big
    have le (i) (e : i ∈ s) : rk M H ≤ (row i ∩ H).ncard := by
      rw [hr,inter_comm]; exact (Finset.mem_filter.mp e).2
    exact hs.not_three h ij ik jk (hr.symm ▸ lo) (hr.symm ▸ hi) (le i hi') (le j hj') (le k hk')
  have m (i : Color) : {x : Point | x.1 = i} = row i := by ext; simp [mem_row_iff]
  rw [count_by Prod.fst]
  simp_rw [m]
  calc
    _ ≤ ∑ i : Color, ((r-1) + if r ≤ (H ∩ row i).ncard then 1 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      have b := ind_le ((h.2 i).subset (inter_subset_right (s := H))) inter_subset_left
      split <;> omega
    _ = 5 * (r-1) + s.card := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        smul_eq_mul,← Finset.card_filter]
    _ ≤ _ := Nat.add_le_add_left few _

theorem col_card (p : Layout 5) (j : Color) : (column p j).ncard = 5 := by
  rw [← Nat.cast_inj (R := ℕ∞),(Set.toFinite _).cast_ncard_eq,column_size]

theorem col_disjoint {i j : Color} (ne : i ≠ j) : Disjoint (column p i) (column p j) := by
  refine disjoint_left.mpr fun x hx hy => ne ?_
  exact (column_partition p x).unique hx hy

theorem count_col (p : Layout 5) (S : Set Point) :
    S.ncard = ∑ j, (column p j ∩ S).ncard := by
  let f : Point → Color := fun x => (p x.1).symm x.2
  rw [count_by f]
  apply Finset.sum_congr rfl
  intro j _
  have eq : {x | f x = j} = column p j := by
    ext ⟨i,t⟩
    simp [f,column,Equiv.symm_apply_eq]; exact eq_comm
  rw [eq,inter_comm]

def good (M : Board) (p : Layout 5) := {i | M.Indep (column p i)}

theorem stage_count {k : ℕ} (s : Stage M p k) : k ≤ (good M p).ncard := by
  obtain ⟨f,hf⟩ := s.2
  have le := ncard_le_ncard (show range f ⊆ good M p from range_subset_iff.mpr hf)
  rw [ncard_range_of_injective f.injective,Nat.card_eq_fintype_card,Fintype.card_fin] at le
  exact le

theorem stage_of_count {k : ℕ} (s : ∀ i, 4 ≤ rk M (column p i)) (n : k ≤ (good M p).ncard) :
    Stage M p k := by
  obtain ⟨f,hf⟩ := enum (S := good M p) rfl
  let e := Fin.castLEEmb n
  exact ⟨fun i => by rw [← cast_rk]; exact_mod_cast s i,
    e.trans ⟨f,injOn_univ.mp hf.injOn⟩,fun _ => hf.mapsTo (mem_univ _)⟩

theorem ind_of_rk (h : Y.ncard ≤ rk M Y) : M.Indep Y := by
  rw [← Nat.cast_le (α := ℕ∞),cast_rk,(Set.toFinite _).cast_ncard_eq] at h
  exact (M.isRkFinite_of_finite (Set.toFinite _)).indep_of_encard_le_eRk h

theorem rank_bad {k : ℕ} (s : Stage M p k) {j : Color} (hj : j ∉ good M p) :
    rk M (column p j) = 4 := by
  have r := s.1 j
  rw [← cast_rk] at r
  have lo : 4 ≤ rk M (column p j) := by exact_mod_cast r
  have hi : rk M (column p j) < 5 :=
    lt_of_not_ge fun ge => hj (ind_of_rk (by rw [col_card]; exact ge))
  omega

theorem cut_count (Y H : Set Point) : (Y \ H).ncard + (Y ∩ H).ncard = Y.ncard := by
  have eq : Y \ H = Y \ (Y ∩ H) := by grind
  rw [eq,ncard_sdiff_add_ncard_of_subset inter_subset_left]

theorem twin_donor (hs : Sparse M) (h : Input M) (le : (good M p).ncard ≤ 3)
    (r : rk M H = 4) (all : ∀ i, i ∉ good M p → column p i ⊆ H) :
    ∃ b ∈ good M p, 3 ≤ (column p b \ H).ncard := by
  classical
  by_contra! small
  have outside : Hᶜ.ncard ≤ (good M p).ncard * 2 := by
    rw [count_col p]
    let t := (Set.toFinite (good M p)).toFinset
    have tt : t.card = (good M p).ncard := (ncard_eq_toFinset_card _).symm
    calc
      _ = ∑ i ∈ t, (column p i ∩ Hᶜ).ncard := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hn : i ∉ good M p := by simpa [t] using hi
        rw [← sdiff_eq,sdiff_eq_empty.mpr (all i hn),ncard_empty]
      _ ≤ t.card • 2 := by
        apply Finset.sum_le_card_nsmul
        intro i hi
        rw [← sdiff_eq]
        exact Nat.le_of_lt_succ (small i (by simpa [t] using hi))
      _ = _ := by rw [tt,smul_eq_mul]
  have upper := hs.bound h r (by decide) (by decide)
  have size := ncard_add_ncard_compl H
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin] at size
  omega

theorem inside_of_four (r : rk M Y = 4) (sz : Y.ncard = 5) (hit : 4 ≤ (Y ∩ H).ncard) :
    3 ≤ rk M (Y ∩ H) := by
  have eq : (Y ∩ H) ∪ (Y \ H) = Y := by grind
  have le := M.eRk_union_le_eRk_add_encard (Y ∩ H) (Y \ H)
  rw [eq,← cast_rk,← cast_rk,← (Set.toFinite _).cast_ncard_eq,← Nat.cast_add,Nat.cast_le] at le
  have := cut_count Y H
  omega

def Choice (M : Board) (Y B Z : Set Point) : Prop :=
  (M.closure Y = M.closure Z → 3 ≤ (B \ M.closure Y).ncard) ∧
  ∀ H, rk M H ≤ 3 → 4 ≤ (Y ∩ H).ncard → 4 ≤ (Z ∩ H).ncard → 3 ≤ (B \ H).ncard

theorem Choice.symm (c : Choice M Y B Z) : Choice M Z B Y :=
  ⟨fun e => e.symm ▸ c.1 e.symm,fun H r a b => c.2 H r b a⟩

theorem choose_donor {k : ℕ} (s : Stage M p k) (hs : Sparse M) (h : Input M)
    (lo : 2 ≤ (good M p).ncard) (le : (good M p).ncard ≤ 3) :
    ∃ y z b, y ∉ good M p ∧ z ∉ good M p ∧ y ≠ z ∧ b ∈ good M p ∧
      Choice M (column p y) (column p b) (column p z) := by
  classical
  by_cases diff : ∃ y z, y ∉ good M p ∧ z ∉ good M p ∧
      M.closure (column p y) ≠ M.closure (column p z)
  · obtain ⟨y,z,hy,hz,ne⟩ := diff
    have yz : y ≠ z := fun e => ne (by rw [e])
    let F := M.closure (column p y) ∩ M.closure (column p z)
    have r : rk M F < 4 := low_inter (rank_bad s hy) (rank_bad s hz) ne
    obtain ⟨i,hi,j,hj,ij⟩ := (one_lt_ncard (Set.toFinite _)).mp lo
    have pick : ∃ b ∈ good M p, (column p y ∩ F).ncard + (column p z ∩ F).ncard +
        (column p b ∩ F).ncard ≤ 10 ∨ 3 ≤ (column p b \ F).ncard := by
      by_cases small : 3 ≤ (column p i \ F).ncard
      · exact ⟨i,hi,.inr small⟩
      by_cases small' : 3 ≤ (column p j \ F).ncard
      · exact ⟨j,hj,.inr small'⟩
      have hi' := cut_count (column p i) F
      have hj' := cut_count (column p j) F
      rw [col_card] at hi' hj'
      have s1 : Disjoint (column p y ∩ F) (column p z ∩ F) :=
        (col_disjoint yz).mono inter_subset_left inter_subset_left
      have s2 : Disjoint (column p i ∩ F) (column p j ∩ F) :=
        (col_disjoint ij).mono inter_subset_left inter_subset_left
      have s3 : Disjoint (column p y ∩ F ∪ column p z ∩ F) (column p i ∩ F ∪ column p j ∩ F) := by
        simp only [disjoint_union_left,disjoint_union_right]
        exact ⟨⟨(col_disjoint (by grind : y ≠ i)).mono inter_subset_left inter_subset_left,
          (col_disjoint (by grind : z ≠ i)).mono inter_subset_left inter_subset_left⟩,
          ⟨(col_disjoint (by grind : y ≠ j)).mono inter_subset_left inter_subset_left,
          (col_disjoint (by grind : z ≠ j)).mono inter_subset_left inter_subset_left⟩⟩
      have sub : (column p y ∩ F ∪ column p z ∩ F) ∪ (column p i ∩ F ∪ column p j ∩ F) ⊆ F := by grind
      have cnt := ncard_le_ncard sub
      rw [ncard_union_eq s3,ncard_union_eq s1,ncard_union_eq s2] at cnt
      have bd : F.ncard ≤ 12 := by
        by_cases rl : 1 ≤ rk M F
        · have := hs.bound h (H := F) rfl rl (by omega); omega
        have ub := ind_le ((show M.Indep (column p i) from hi).subset (inter_subset_left (t := F)))
          inter_subset_right
        omega
      exact ⟨i,hi,.inl (by omega)⟩
    obtain ⟨b,hb,ok⟩ := pick
    refine ⟨y,z,b,hy,hz,yz,hb,fun e => (ne e).elim,?_⟩
    intro H rh cy cz
    have sub (j) (rj : rk M (column p j) = 4) (hit : 4 ≤ (column p j ∩ H).ncard) :
        H ⊆ M.closure (column p j) := by
      have l := inside_of_four rj (col_card p j) hit
      apply (h.inside H).trans
      rw [← same_span (S := column p j ∩ H) inter_subset_right (rh.trans l)]
      exact M.closure_subset_closure inter_subset_left
    have inc : H ⊆ F := subset_inter (sub y (rank_bad s hy) cy) (sub z (rank_bad s hz) cz)
    apply le_trans _ (ncard_le_ncard (sdiff_subset_sdiff_right inc))
    rcases ok with ok|ok
    · have a := cy.trans (ncard_le_ncard (inter_subset_inter_right _ inc))
      have c := cz.trans (ncard_le_ncard (inter_subset_inter_right _ inc))
      have d := cut_count (column p b) F
      rw [col_card] at d; omega
    exact ok
  have sz := ncard_add_ncard_compl (good M p)
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at sz
  obtain ⟨y,hy,z,hz,yz⟩ := (one_lt_ncard (Set.toFinite _)).mp (show 1 < (good M p)ᶜ.ncard by omega)
  have sub (i) (hi : i ∉ good M p) : column p i ⊆ M.closure (column p y) := by
    have eq : M.closure (column p i) = M.closure (column p y) :=
      Classical.byContradiction fun ne => diff ⟨i,y,hi,hy,ne⟩
    exact (h.inside _).trans eq.subset
  obtain ⟨b,hb,many⟩ := twin_donor hs h le (by rw [rk_cl,rank_bad s hy]) sub
  refine ⟨y,z,b,hy,hz,yz,hb,fun _ => many,fun H rh cy _ => ?_⟩
  have l := inside_of_four (rank_bad s hy) (col_card p y) cy
  have inc : H ⊆ M.closure (column p y) := by
    apply (h.inside H).trans
    rw [← same_span (S := column p y ∩ H) inter_subset_right (rh.trans l)]
    exact M.closure_subset_closure inter_subset_left
  exact many.trans (ncard_le_ncard (sdiff_subset_sdiff_right inc))

end Rota.Reduction
