import Rota.Prefix

/-! The precise finite implication still needed for the two-row step.
In particular no assumption about the representability of the ten labels
or of any quotient is made. -/
namespace Rota.Residual
open Set Matroid Prefix Split

abbrev Ten := Fin 5 × Fin 2

def side (t : Fin 2) : Set Ten := range (fun i => (i,t))

def Normal (Q : Fin 5 → Matroid Ten) (t : Fin 2) : Prop :=
  ∃ a p : Equiv.Perm (Fin 5), ∀ j, p j ≠ j ∧ (Q j).Indep {(a j,t),(a (p j),t)}

def Quotients (R : Matroid Ten) (Q : Fin 5 → Matroid Ten) : Prop :=
  ∀ j X Y, X ⊆ Y → (Q j).eRk Y + R.eRk X ≤ (Q j).eRk X + R.eRk Y

/-- This is a proposition, not a proof of the nine residual cases. -/
def FiniteCompletion : Prop :=
  ∀ (R : Matroid Ten) (Q : Fin 5 → Matroid Ten),
    R.eRank = 5 → (∀ t, R.Indep (side t)) → (∀ j, (Q j).eRank ≤ 2) →
    Quotients R Q → Capacity R Q → (∀ t, Normal Q t) →
    ∃ p q : Equiv.Perm (Fin 5), ∀ j, (Q j).eRk {(p j,0),(q j,1)} = 2

theorem normalize (R : Matroid Ten) (Q : Fin 5 → Matroid Ten)
    (h : ∀ t, R.Indep (side t)) (bd : ∀ j, (Q j).eRank ≤ 2)
    (cap : Capacity R Q) (t : Fin 2) : Normal Q t :=
  normalize_row cap bd (fun i => (i,t)) (fun _ _ e => congrArg Prod.fst e) (h t)

variable {α : Type*} {M : Matroid α}

theorem contraction {I : Set α} (hi : M.Indep I) (X : Set α) :
    (M ／ I).eRk X + I.encard = M.eRk (X ∪ I) := by
  apply le_antisymm
  · obtain ⟨B,hB⟩ := (M ／ I).exists_isBasis' X
    obtain ⟨hd,hbi⟩ := hi.contract_indep_iff.mp hB.indep
    rw [hB.eRk_eq_encard,← encard_union_eq hd]
    exact hbi.encard_le_eRk_of_subset (union_subset (hB.subset.trans subset_union_left) subset_union_right)
  · obtain ⟨J,hJ,hIJ⟩ := hi.subset_isBasis'_of_subset (show I ⊆ X ∪ I from subset_union_right)
    have hsub : J \ I ⊆ X := by have := hJ.subset; grind
    have hind : (M ／ I).Indep (J \ I) := hi.contract_indep_iff.mpr
      ⟨disjoint_sdiff_left,by rw [sdiff_union_of_subset hIJ]; exact hJ.indep⟩
    rw [hJ.eRk_eq_encard,← encard_sdiff_add_encard_of_subset hIJ]
    exact add_le_add_left (hind.encard_le_eRk_of_subset hsub) _

theorem marginal {I X Y : Set α} (hi : M.Indep I) (hc : I.encard = 3) (h : X ⊆ Y) :
    (M ／ I).eRk Y + M.eRk X ≤ (M ／ I).eRk X + M.eRk Y := by
  have hfin : I.encard < ⊤ := by rw [hc]; decide
  apply ENat.addLECancellable_of_lt_top hfin
  rw [← add_assoc,← add_assoc,add_comm I.encard,contraction hi,
    add_comm I.encard,contraction hi]
  have hs := M.eRk_inter_add_eRk_union_le (X ∪ I) Y
  rw [show (X ∪ I) ∪ Y = Y ∪ I by grind, add_comm] at hs
  exact (add_le_add_right (M.eRk_mono (show X ⊆ (X ∪ I) ∩ Y by grind)) _).trans hs

/-- Transfer to the ten labels. Parallel images in opposite rows are allowed. -/
theorem finish_pair (step : FiniteCompletion) (hr : M.eRank = 5)
    (F : Fin 5 → Set α) (hi : ∀ j, M.Indep (F j)) (hc : ∀ j, (F j).encard = 3)
    (cap : Capacity M (fun j => M ／ F j)) (b : Ten → α)
    (hb : ∀ t, M.IsBase (b '' side t)) :
    ∃ p q : Equiv.Perm (Fin 5), ∀ j,
      M.IsBase ({b (p j,0),b (q j,1)} ∪ F j) := by
  let R := M.comap b
  let Q := fun j => (M ／ F j).comap b
  have rkR : R.eRank = 5 := by
    rw [← R.eRk_univ_eq,eRk_comap]
    apply le_antisymm ((M.eRk_le_eRank _).trans hr.le)
    exact ((hb 0).eRk_eq_eRank.trans hr).ge.trans
      (M.eRk_mono (image_mono (subset_univ _)))
  have rows : ∀ t, R.Indep (side t) := by
    intro t
    apply (R.isRkFinite_of_finite (Set.toFinite _)).indep_of_encard_le_eRk
    have hinj : Function.Injective (fun i : Fin 5 => (i,t)) := fun _ _ e => congrArg Prod.fst e
    rw [eRk_comap,(hb t).eRk_eq_eRank,hr,side,hinj.encard_range,ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]; exact le_rfl
  have bd : ∀ j, (Q j).eRank ≤ 2 := by
    intro j
    rw [← Matroid.eRk_univ_eq,eRk_comap]
    exact ((M ／ F j).eRk_le_eRank _).trans (rank_two hr (hi j) (hc j)).le
  have quotient : Quotients R Q := by
    intro j X Y h
    simp only [Q,R,eRk_comap]
    exact marginal (hi j) (hc j) (image_mono h)
  have c : Capacity R Q := by
    intro X hx
    simp only [Q,R,eRk_comap]
    exact cap _ (hx.image b)
  obtain ⟨p,q,hpq⟩ := step R Q rkR rows bd quotient c (normalize R Q rows bd c)
  refine ⟨p,q,fun j => ?_⟩
  let S := ({b (p j,0),b (q j,1)} : Set α)
  have eq : (M ／ F j).eRk S = 2 := by
    simpa only [Q,eRk_comap,image_insert_eq,image_singleton] using hpq j
  have full : M.eRk (S ∪ F j) = 5 := by rw [← contraction (hi j),eq,hc]; rfl
  have card : (S ∪ F j).encard ≤ 5 := by
    have le : S.encard ≤ 2 := (encard_insert_le _ _).trans (by rw [encard_singleton]; exact le_rfl)
    apply (encard_union_le _ _).trans
    rw [hc]
    exact add_le_add_left le 3
  have hf := finite_of_encard_le_coe (k := 5) card
  have ind := (M.isRkFinite_of_finite hf).indep_of_encard_le_eRk (card.trans full.ge)
  exact ind.isBase_of_eRk_ge hf (hr.trans full.symm).le

theorem extend_ready (step : FiniteCompletion) (hr : M.eRank = 5)
    {A : Fin 3 → Set α} {D : Fin 3 → Fin 5 → α} (h : Ready M A D)
    {B C : Set α} (hB : M.IsBase B) (hC : M.IsBase C) :
    ∃ d e : Fin 5 → α, BijOn d univ B ∧ BijOn e univ C ∧
      ∀ j, M.IsBase ({d j,e j} ∪ range (fun i => D i j)) := by
  obtain ⟨b,hb,rfl⟩ := enumerate_base (n := 5) hr hB
  obtain ⟨c,hc,rfl⟩ := enumerate_base (n := 5) hr hC
  let f : Ten → α := fun it => if it.2 = 0 then b it.1 else c it.1
  have hf : ∀ t, M.IsBase (f '' side t) := by
    intro t
    rw [side,← range_comp]
    fin_cases t
    · exact hB
    · exact hC
  obtain ⟨p,q,hpq⟩ := finish_pair step hr (fun j => range (fun i => D i j))
    (fun j => (h.2.1 j).1) (fun j => (h.2.1 j).2) h.2.2.2 f hf
  refine ⟨b ∘ p,c ∘ q,?_,?_,hpq⟩
  · rw [← p.surjective.range_comp b,← image_univ]
    exact (hb.comp p.injective).injOn.bijOn_image
  · rw [← q.surjective.range_comp c,← image_univ]
    exact (hc.comp q.injective).injOn.bijOn_image

end Rota.Residual

open Set Matroid
namespace Rota

/-- The three-row shared-set branch reduced to the two-row implication on
ten positions. The step argument remains an explicit hypothesis. -/
theorem common_three_of_completion (step : Residual.FiniteCompletion)
    {α : Type*} {M : Matroid α} {H : Set α} (hr : M.eRank = 5)
    (A : Fin 5 → Set α) (ha : ∀ i, M.IsBase (A i))
    (hH : M.eRk H = 2 ∨ M.eRk H = 3)
    (sat : ∀ i, i < 3 → M.IsBasis (A i ∩ H) H) :
    ∃ b : Fin 5 → Fin 5 → α, (∀ i, BijOn (b i) univ (A i)) ∧
      ∀ j, M.IsBase (range fun i => b i j) := by
  let T := Split.three (A 0) (A 1) (A 2)
  have ht (i) : M.IsBase (T i) := by
    fin_cases i
    · exact ha 0
    · exact ha 1
    · exact ha 2
  have hs (i) : M.IsBasis (T i ∩ H) H := by
    fin_cases i
    · exact sat 0 (by decide)
    · exact sat 1 (by decide)
    · exact sat 2 (by decide)
  obtain ⟨D,hD⟩ := Prefix.common_prefix hr T ht hH hs
  obtain ⟨d,e,hd,he,h⟩ := Residual.extend_ready step hr hD (ha 3) (ha 4)
  refine ⟨Split.five (D 0) (D 1) (D 2) d e, fun i => ?_, fun j => ?_⟩
  · fin_cases i
    · exact hD.1 0
    · exact hD.1 1
    · exact hD.1 2
    · exact hd
    · exact he
  · have h' := h j
    rw [Split.range3] at h'
    rw [Split.range5]
    convert h' using 1
    ext x; norm_num [Split.five]

end Rota
