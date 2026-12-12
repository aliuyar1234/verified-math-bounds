module

public import Rota.Occurrence
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Combinatorics.Matroid.Minor.Contract

@[expose] public section
open Set Matroid
namespace Rota

variable {n : ℕ}

theorem mem_row_iff {i : Fin n} {x : Cell n} : x ∈ row i ↔ x.1 = i := by
  constructor
  · rintro ⟨k,rfl⟩; rfl
  · rintro e
    exact ⟨x.2, by rw [← e]⟩

/-- Label a second row so that each matched single exchange works.
The two rows are disjoint as sets of positions. -/
theorem match_rows {M : Matroid (Cell n)} {i j : Fin n}
    (hi : M.IsBase (row i)) (hj : M.Indep (row j)) (ne : j ≠ i) :
    ∃ p : Equiv.Perm (Fin n), ∀ k,
      M.Indep (insert (j,p k) (row i) \ {(i,k)}) := by
  classical
  have he (a : Fin n) : (j,a) ∈ M.E := hj.subset_ground ⟨a,rfl⟩
  have hn (a : Fin n) : (j,a) ∉ row i := fun h => ne (mem_row_iff.mp h)
  let rel (a b : Fin n) := (i,b) ∈ M.fundCircuit (j,a) (row i)
  have hall : ∀ s : Finset (Fin n), s.card ≤
      (Finset.univ.filter fun b => ∃ a ∈ s, rel a b).card := by
    intro s
    let t := Finset.univ.filter fun b => ∃ a ∈ s, rel a b
    have sub : Prod.mk j '' (s : Set (Fin n)) ⊆ M.closure (Prod.mk i '' (t : Set (Fin n))) := by
      rintro _ ⟨a,ha,rfl⟩
      have hc := hi.fundCircuit_isCircuit (he a) (hn a)
      refine M.closure_subset_closure ?_ (hc.mem_closure_sdiff_singleton_of_mem
        (M.mem_fundCircuit (j,a) (row i)))
      rintro y ⟨hy,hne⟩
      have hrow := (mem_insert_iff.mp (M.fundCircuit_subset_insert _ _ hy)).resolve_left hne
      obtain ⟨k,rfl⟩ := hrow
      exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,hy⟩,rfl⟩
    have inj (q : Fin n) : Function.Injective (Prod.mk q : Fin n → Cell n) :=
      fun _ _ e => congrArg Prod.snd e
    have hind := hj.subset (image_subset_range (Prod.mk j) (s : Set (Fin n)))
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

end Rota
