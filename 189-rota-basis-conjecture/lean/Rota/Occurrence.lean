module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Fintype.EquivFin

/-!
The position (i,j) is distinct from every position in other rows, even when
their images are equal. A legal answer consists of independent permutations
of the rows. No ordering is imposed on the given bases.
-/

@[expose] public section

open Set Matroid
namespace Rota

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Layout (n : ℕ) := Fin n → Equiv.Perm (Fin n)

variable {n : ℕ} {α : Type*}

def row (i : Fin n) : Set (Cell n) := range (Prod.mk i)

def column (p : Layout n) (j : Fin n) : Set (Cell n) := range (fun i => (i,p i j))

def Solves (M : Matroid (Cell n)) (p : Layout n) : Prop :=
  ∀ j, M.Indep (column p j)

def OccurrenceProblem (n : ℕ) : Prop :=
  ∀ M : Matroid (Cell n), M.eRank = n → (∀ i, M.Indep (row i)) → ∃ p, Solves M p

/-- Rota's square statement in a specified ground type. -/
def Square (n : ℕ) (α : Type*) : Prop :=
  ∀ (M : Matroid α), M.eRank = n → ∀ A : Fin n → Set α, (∀ i, M.IsBase (A i)) →
    ∃ b : Fin n → Fin n → α, (∀ i, BijOn (b i) univ (A i)) ∧
      ∀ j, M.IsBase (range fun i => b i j)

theorem row_size (i : Fin n) : (row i).encard = n := by
  have hi : Function.Injective (Prod.mk i : Fin n → Cell n) := fun _ _ h => congrArg Prod.snd h
  rw [row, hi.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

theorem column_size (p : Layout n) (j : Fin n) : (column p j).encard = n := by
  have hi : Function.Injective (fun i => (i,p i j)) := fun _ _ h => congrArg Prod.fst h
  rw [column, hi.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

theorem column_partition (p : Layout n) (x : Cell n) : ∃! j, x ∈ column p j := by
  obtain ⟨i,k⟩ := x
  refine ⟨(p i).symm k, ⟨i, by simp⟩, ?_⟩
  rintro j ⟨t, ht⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
  simp

theorem enumerate_base {M : Matroid α} (hr : M.eRank = n) {S : Set α} (hs : M.IsBase S) :
    ∃ f : Fin n → α, Function.Injective f ∧ range f = S := by
  have hc := hs.encard_eq_eRank.trans hr
  let := (finite_of_encard_eq_coe hc).fintype
  let e := (Fintype.equivFinOfCardEq (ENat.natCast_inj.mp ((coe_fintypeCard S).trans hc))).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, ?_⟩
  exact Set.ext fun x => ⟨by rintro ⟨i,rfl⟩; exact (e i).property,
    fun h => ⟨e.symm ⟨x,h⟩, by simp⟩⟩

theorem pullback {M : Matroid α} (hr : M.eRank = n) (f : Cell n → α)
    (hi : ∀ i, InjOn f (row i)) (hb : ∀ i, M.IsBase (f '' row i)) (hn : 0 < n) :
    (M.comap f).eRank = n ∧ ∀ i, (M.comap f).Indep (row i) := by
  have rows : ∀ i, (M.comap f).Indep (row i) := fun i =>
    comap_indep_iff.mpr ⟨(hb i).indep, hi i⟩
  refine ⟨le_antisymm ?_ ?_, rows⟩
  · rw [← Matroid.eRk_univ_eq, eRk_comap, ← hr]
    exact M.eRk_le_eRank _
  · rw [← row_size (⟨0,hn⟩ : Fin n)]
    exact (rows _).encard_le_eRank

theorem image_column_base {M : Matroid α} (hr : M.eRank = n) (f : Cell n → α)
    {p : Layout n} (hp : Solves (M.comap f) p) (j : Fin n) :
    M.IsBase (f '' column p j) := by
  have h := comap_indep_iff.mp (hp j)
  apply h.1.isBase_of_eRk_ge ((finite_range _).image f)
  rw [h.1.eRk_eq_encard, h.2.encard_image, column_size, hr]

/-- Every solution of the fixed finite occurrence problem works on arbitrary
ground sets, with loops outside the input and repeated images allowed. -/
theorem lift_square (hn : 0 < n) (h : OccurrenceProblem n) : Square n α := by
  intro M hr A hA
  choose b hi hb using fun i => enumerate_base hr (hA i)
  let f : Cell n → α := fun x => b x.1 x.2
  have hf : ∀ i, InjOn f (row i) := by
    rintro i _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ e
    exact congrArg (Prod.mk i) (hi i e)
  have he : ∀ i, f '' row i = A i := by
    intro i
    rw [row, ← range_comp]
    exact hb i
  obtain ⟨hm,hw⟩ := pullback hr f hf (fun i => (he i).symm ▸ hA i) hn
  obtain ⟨p,hp⟩ := h _ hm hw
  refine ⟨fun i j => b i (p i j), fun i => ?_, fun j => ?_⟩
  · change BijOn (b i ∘ p i) univ (A i)
    rw [← hb, ← (p i).surjective.range_comp (b i)]
    simpa only [image_univ] using ((hi i).comp (p i).injective).injOn (s := univ) |>.bijOn_image
  · have H := image_column_base hr f hp j
    rw [column, ← range_comp] at H
    exact H

theorem specialize_square (h : Square n (Cell n)) : OccurrenceProblem n := by
  intro M hr rows
  have hb : ∀ i, M.IsBase (row i) := by
    intro i
    apply (rows i).isBase_of_eRk_ge (finite_range _)
    rw [(rows i).eRk_eq_encard, row_size, hr]
  obtain ⟨b,hb',hc⟩ := h M hr row hb
  have eq : ∀ i j, b i j = (i,(b i j).2) := by
    intro i j
    obtain ⟨k,hk⟩ := (hb' i).mapsTo (mem_univ j)
    rw [← hk]
  have bij : ∀ i, Function.Bijective (fun j => (b i j).2) := by
    intro i
    constructor
    · intro j k hij
      exact (hb' i).injOn (mem_univ _) (mem_univ _)
        ((eq i j).trans ((congrArg (Prod.mk i) hij).trans (eq i k).symm))
    · intro k
      obtain ⟨j,_,hj⟩ := (hb' i).surjOn (show (i,k) ∈ row i from ⟨k,rfl⟩)
      exact ⟨j, congrArg Prod.snd hj⟩
  refine ⟨fun i => Equiv.ofBijective _ (bij i), fun j => ?_⟩
  change M.Indep (range fun i => (i,(b i j).2))
  rw [← show (fun i => b i j) = (fun i => (i,(b i j).2)) from funext (fun i => eq i j)]
  exact (hc j).indep

theorem rank_five_reduction : (∀ α : Type, Square 5 α) ↔ OccurrenceProblem 5 :=
  ⟨fun h => specialize_square (h _), fun h _ => lift_square (by decide) h⟩

end Rota
