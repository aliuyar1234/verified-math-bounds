module

public import Rota.Pivot

/-! Initial rainbow bases in the branch without a commonly saturated
hyperplane. The second choice is made after an arbitrary first transversal. -/

@[expose] public section
open Set Matroid
namespace Rota.Initial

abbrev Color := Fin 5
abbrev Point := Cell 5
variable {M : Matroid Point}

def Rainbow (S : Set Point) := ∀ i, ∃ x ∈ S, x ∈ row i

def Unsaturated (M : Matroid Point) : Prop :=
  ∀ H, M.eRk H = 4 → ¬ ∀ i, (row i ∩ H).encard = 4

private theorem grow (A : Color → Set Point) (hA : ∀ i, M.Indep (A i))
    (I : Set Point) (hi : M.Indep I) (s : ℕ) (hs : I.encard = s)
    (J : Finset Color) (bound : ∀ i ∈ J, ((s + J.card : ℕ) : ℕ∞) ≤ (A i).encard) :
    ∃ T, I ⊆ T ∧ M.Indep T ∧ T.encard = ((s + J.card : ℕ) : ℕ∞) ∧
      ∀ i ∈ J, ∃ x ∈ T, x ∈ A i := by
  induction J using Finset.induction_on with
  | empty => exact ⟨I,Subset.rfl,hi,by simpa using hs,by simp⟩
  | @insert j J hj ih =>
    rw [Finset.card_insert_of_notMem hj] at bound ⊢
    obtain ⟨T,ht,hit,hc,hmem⟩ := ih (fun i h =>
      le_trans (Nat.cast_le.mpr (by omega)) (bound i (Finset.mem_insert_of_mem h)))
    have lt : T.encard < (A j).encard := by
      rw [hc]
      exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) (bound j (Finset.mem_insert_self _ _))
    obtain ⟨x,⟨hx,hnot⟩,hix⟩ := hit.exists_insert_of_encard_lt (hA j) lt
    refine ⟨insert x T,ht.trans (subset_insert _ _),hix,?_,?_⟩
    · rw [encard_insert_of_notMem hnot,hc,← Nat.add_assoc,Nat.cast_succ]
    · intro i h
      rcases Finset.mem_insert.mp h with rfl|h'
      · exact ⟨x,mem_insert _ _,hx⟩
      obtain ⟨y,hy,hyi⟩ := hmem i h'
      exact ⟨y,mem_insert_of_mem _ hy,hyi⟩

theorem first (hr : M.eRank = 5) (rows : ∀ i, M.Indep (row i)) :
    ∃ T, M.IsBase T ∧ Rainbow T := by
  obtain ⟨T,_,ht,hc,h⟩ := grow row rows ∅ M.empty_indep 0 (by simp) Finset.univ
    (by intro i _; simp [Color,row_size])
  refine ⟨T,ht.isBase_of_eRk_ge (Set.toFinite _) ?_,fun i => h i (Finset.mem_univ _)⟩
  rw [hr,ht.eRk_eq_encard,hc]; simp [Color]

theorem second (hr : M.eRank = 5) (rows : ∀ i, M.Indep (row i)) (sparse : Unsaturated M)
    {T : Set Point} (ht : M.IsBase T) (rain : Rainbow T) :
    ∃ U, M.IsBase U ∧ Rainbow U ∧ Disjoint T U := by
  choose t hmem hrow using rain
  have t0 (i) : (t i).1 = i := mem_row_iff.mp (hrow i)
  have tinj : Function.Injective t := fun i j h => by rw [← t0 i,← t0 j,h]
  have teq : range t = T := by
    refine (finite_range t).eq_of_subset_of_encard_le (range_subset_iff.mpr hmem) ?_
    rw [tinj.encard_range,ENat.card_eq_coe_fintype_card, Fintype.card_fin,ht.encard_eq_eRank,hr]
    exact le_rfl
  let A (i : Color) := row i \ {t i}
  have dis (i) : Disjoint T (A i) := by
    rw [← teq]
    apply disjoint_left.mpr
    rintro x ⟨j,rfl⟩ ⟨h,h'⟩
    have e := (t0 j).symm.trans (mem_row_iff.mp h)
    exact h' (congrArg t e)
  have ai (i) : M.Indep (A i) := (rows i).sdiff _
  have ac (i) : (A i).encard = 4 := by
    unfold A
    rw [encard_sdiff_singleton_of_mem (hrow i),row_size]
    rfl
  let z : Color := 4
  let H := M.closure (A z)
  have hH : M.eRk H = 4 := by rw [M.eRk_closure_eq,(ai z).eRk_eq_encard,ac]
  obtain ⟨i,x,hx,hout⟩ : ∃ i, ∃ x ∈ A i, x ∉ H := by
    by_contra! h
    apply sparse H hH
    intro i
    have sub : A i ⊆ row i ∩ H := subset_inter sdiff_subset (fun e he => h i e he)
    exact le_antisymm (((rows i).subset inter_subset_left).encard_le_eRk_of_subset
      inter_subset_right |>.trans hH.le) ((ac i).ge.trans (encard_le_encard sub))
  have iz : i ≠ z := by
    intro e
    subst i
    exact hout (M.subset_closure _ (ai z).subset_ground hx)
  let J := (Finset.univ.erase z).erase i
  have sz : J.card = 3 := by
    have h : i ∈ Finset.univ.erase z := Finset.mem_erase.mpr ⟨iz,Finset.mem_univ _⟩
    unfold J
    rw [Finset.card_erase_of_mem h,Finset.card_erase_of_mem (Finset.mem_univ _)]
    rfl
  obtain ⟨S,hs,hsi,hsc,hrep⟩ := grow A ai {x} ((ai i).subset (singleton_subset_iff.mpr hx))
    1 (by simp) J (by intro j _; rw [ac,sz]; exact le_rfl)
  rw [sz] at hsc
  have four : S.encard = 4 := hsc
  have escape : ¬ A z ⊆ M.closure S := by
    intro h
    have he := (M.isRkFinite_of_finite (Set.toFinite _)).closure_eq_closure_of_subset_of_eRk_ge_eRk h
      (by rw [M.eRk_closure_eq,hsi.eRk_eq_encard,four,(ai z).eRk_eq_encard,ac])
    rw [M.closure_closure] at he
    apply hout
    change x ∈ M.closure (A z)
    rw [he]
    exact M.subset_closure S hsi.subset_ground (hs (mem_singleton x))
  obtain ⟨y,hy,hyout⟩ := not_subset.mp escape
  obtain ⟨hyi,hyS⟩ := (hsi.notMem_closure_iff ((ai z).subset_ground hy)).mp hyout
  have hc : (insert y S).encard = 5 := by rw [encard_insert_of_notMem hyS,four]; rfl
  have reps : ∀ j, ∃ w ∈ insert y S, w ∈ A j := by
    intro j
    by_cases h : j = z
    · subst j; exact ⟨y,mem_insert _ _,hy⟩
    by_cases g : j = i
    · subst j; exact ⟨x,mem_insert_of_mem _ (hs (mem_singleton _)),hx⟩
    obtain ⟨w,hw,hj⟩ := hrep j (by simp [J,h,g])
    exact ⟨w,mem_insert_of_mem _ hw,hj⟩
  choose u hu hua using reps
  have ue : range u = insert y S := by
    have e (i) : (u i).1 = i := mem_row_iff.mp (hua i).1
    have inj : Function.Injective u := fun i j h => by rw [← e i,← e j,h]
    refine (finite_range u).eq_of_subset_of_encard_le (range_subset_iff.mpr hu) ?_
    rw [hc,inj.encard_range,ENat.card_eq_coe_fintype_card,Fintype.card_fin]; exact le_rfl
  refine ⟨insert y S,hyi.isBase_of_eRk_ge (Set.toFinite _) ?_,
    fun i => ⟨_,hu i,(hua i).1⟩,?_⟩
  · rw [hr,hyi.eRk_eq_encard,hc]
  rw [← ue]
  exact disjoint_left.mpr (by rintro _ ht' ⟨k,rfl⟩; exact disjoint_left.mp (dis k) ht' (hua k))

end Rota.Initial
