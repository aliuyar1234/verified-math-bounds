import Rota.Pivot
import Rota.Nine

open Matroid Set

namespace Rota.Nine

abbrev Grid := Cell 3
def idx (x : Grid) := 3 * x.1.val + x.2.val
def cells (s : ℕ) : Set Grid := {x | s.testBit (idx x)}

theorem idx_lt (x : Grid) : idx x < 9 := by unfold idx; omega

theorem idx_injective : Function.Injective idx := by
  intro x y e
  unfold idx at e
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem cell_inter (s t : ℕ) : cells (s &&& t) = cells s ∩ cells t := by
  ext; simp [cells,Nat.testBit_and]

theorem cell_union (s t : ℕ) : cells (s ||| t) = cells s ∪ cells t := by
  ext; simp [cells,Nat.testBit_or]

theorem cell_all : cells 511 = univ := by
  ext x
  have h : ∀ i : Fin 9, (511:ℕ).testBit i = true := by decide
  exact iff_of_true (h ⟨idx x,idx_lt x⟩) (mem_univ _)

theorem cells_injective : Function.Injective (fun i : Fin 512 => cells i.val) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 9
  · let x : Grid := (⟨k/3, by omega⟩,⟨k%3,by omega⟩)
    have hx : idx x = k := by dsimp [idx,x]; omega
    have e : x ∈ cells i.val ↔ x ∈ cells j.val := Set.ext_iff.mp h x
    simpa [cells,hx] using e
  · have he (m : Fin 512) : m.val % 2^9 = m.val := Nat.mod_eq_of_lt m.isLt
    rw [← he i, ← he j, Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    simp [hk]

theorem encode (X : Set Grid) : ∃ t, t < 512 ∧ cells t = X := by
  classical
  have hb : Function.Bijective (fun i : Fin 512 => cells i.val) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨cells_injective, ?_⟩
    rw [Fintype.card_set,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin]
    rfl
  obtain ⟨i,hi⟩ := hb.surjective X
  exact ⟨i,i.isLt,hi⟩

def hits (s : ℕ) : Finset (Fin 3) := Finset.univ.filter (fun j => s.testBit j.val)

theorem hits_count (s : ℕ) : (hits s).card = pop s := by
  have h : ∀ t : Fin 8, (hits t.val).card = pop t.val := by decide
  have hs : hits (s % 2^3) = hits s := by
    ext j; simp only [hits, Finset.mem_filter, Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]
  rw [← hs,h ⟨s % 2^3, Nat.mod_lt _ (by decide)⟩]
  change pop (s % 8) = pop s
  unfold pop; omega

theorem row_cells (s : ℕ) (i : Fin 3) :
    cells s ∩ row i = Prod.mk i '' (hits (s >>> (3*i.val)) : Set (Fin 3)) := by
  ext ⟨a,b⟩
  simp [cells,idx,mem_row_iff,hits,Nat.testBit_shiftRight]
  grind

theorem enc_row_cells (s : ℕ) (i : Fin 3) : (cells s ∩ row i).encard = ct s i.val := by
  have hf : Function.Injective (Prod.mk i : Fin 3 → Grid) := fun _ _ h => congrArg Prod.snd h
  rw [row_cells,hf.encard_image,encard_coe_eq_coe_finsetCard,hits_count,ct]

theorem enc_cells (s : ℕ) : (cells s).encard = size s := by
  let A (i : Fin 3) := cells s ∩ row i
  have h : cells s = A 0 ∪ A 1 ∪ A 2 := by
    ext ⟨i,j⟩
    fin_cases i <;> simp [A,mem_row_iff]
  have h1 : Disjoint (A 0) (A 1) := by
    simp [disjoint_left,A,mem_row_iff]; grind
  have h2 : Disjoint (A 0 ∪ A 1) (A 2) := by
    simp [disjoint_left,A,mem_row_iff]; grind
  rw [h, encard_union_eq h2, encard_union_eq h1]
  simp [A, enc_row_cells, size]

noncomputable def rank (M : Matroid Grid) (s : ℕ) : ℕ := (M.eRk (cells s)).toNat

theorem rank_cast (M : Matroid Grid) (s : ℕ) : (rank M s : ℕ∞) = M.eRk (cells s) :=
  ENat.natCast_toNat (eRk_ne_top_iff.mpr (M.isRkFinite_of_finite (Set.toFinite _)))

theorem laws {M : Matroid Grid} (rows : ∀ i, M.Indep (row i)) : Laws (rank M) where
  lower := by
    intro s
    have h (i : Fin 3) : ct s i.val ≤ rank M s := by
      rw [← Nat.cast_le (α := ℕ∞), rank_cast, ← enc_row_cells]
      exact ((rows i).subset inter_subset_right).encard_le_eRk_of_subset inter_subset_left
    exact max_le (h 0) (max_le (h 1) (h 2))
  mono := by
    intro s t e
    rw [← Nat.cast_le (α := ℕ∞),rank_cast,rank_cast]
    have h : cells s ∩ cells t = cells s := (cell_inter s t).symm.trans (congrArg cells e)
    exact M.eRk_mono (h ▸ (inter_subset_right (s := cells s) (t := cells t)))
  step := by
    intro s i
    rw [← Nat.cast_le (α := ℕ∞),Nat.cast_add,Nat.cast_one,rank_cast,rank_cast,cell_union]
    apply (M.eRk_union_le_eRk_add_encard _ _).trans
    apply add_le_add_right
    apply encard_le_one_iff_subsingleton.mpr
    intro x hx y hy
    simp [cells,Nat.one_shiftLeft,Nat.testBit_two_pow] at hx hy
    exact idx_injective (hx.symm.trans hy)
  submod := by
    intro s t
    rw [← Nat.cast_le (α := ℕ∞),Nat.cast_add,Nat.cast_add,rank_cast,rank_cast,rank_cast,
      rank_cast,cell_inter,cell_union,add_comm]
    exact M.eRk_inter_add_eRk_union_le _ _

theorem deletions (M : Matroid Grid) : Deletions (rank M) := by
  intro s hs _ hr
  have ha : 4 ≤ M.eRk (cells s) := by
    rw [← rank_cast]; exact_mod_cast hr
  obtain ⟨I,hI,hi,hc⟩ := Matroid.le_eRk_iff.mp ha
  obtain ⟨t,ht,rfl⟩ := encode I
  have he : t &&& s = t := by
    have hts : t &&& s < 512 := lt_of_le_of_lt Nat.and_le_left ht
    exact congrArg Fin.val (cells_injective (a₁ := ⟨t &&& s, hts⟩) (a₂ := ⟨t,ht⟩)
      ((cell_inter t s).trans (inter_eq_self_of_subset_left hI)))
  rw [enc_cells] at hc
  refine ⟨t,ht,he,by exact_mod_cast hc,?_⟩
  rw [rank,hi.eRk_eq_encard,enc_cells,hc]
  exact le_rfl

end Rota.Nine
