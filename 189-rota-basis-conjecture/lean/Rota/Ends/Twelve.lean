import Rota.Ends.Schedule
import Rota.Pivot

/-! Interpretation of the twelve labels in a rank-four matroid. -/
namespace Rota.Ends
open Matroid Set

abbrev Grid := Row × Col
def band (i : Row) : Set Grid := range (Prod.mk i)

theorem mem_band {x : Grid} {i : Row} : x ∈ band i ↔ x.1 = i := by
  obtain ⟨a,b⟩ := x
  simp [band,eq_comm]

def Apart (N : Matroid Grid) : Prop :=
  ∀ (X : Set Grid) (k : ℕ), k = 1 ∨ k = 2 →
    (∀ i, (X ∩ band i).encard = k) → (k:ℕ∞) + 1 ≤ N.eRk X

def idx (x : Grid) := 4 * x.1.val + x.2.val
def cells (s : ℕ) : Set Grid := {x | s.testBit (idx x)}

theorem idx_lt (x : Grid) : idx x < 12 := by unfold idx; omega

theorem idx_injective : Function.Injective idx := by
  intro x y e
  unfold idx at e
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem cell_inter (s t : ℕ) : cells (s &&& t) = cells s ∩ cells t := by
  ext; simp [cells,Nat.testBit_and]

theorem cell_union (s t : ℕ) : cells (s ||| t) = cells s ∪ cells t := by
  ext; simp [cells,Nat.testBit_or]

def hits (s : ℕ) : Finset (Fin 4) := Finset.univ.filter (fun j => s.testBit j.val)

theorem hits_count (s : ℕ) : (hits s).card = pop s := by
  have h : ∀ t : Fin 16, (hits t.val).card = pop t.val := by decide
  have hs : hits (s % 2^4) = hits s := by
    ext j; simp only [hits, Finset.mem_filter, Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]
  rw [← hs,h ⟨s % 2^4, Nat.mod_lt _ (by decide)⟩]
  change pop (s % 16) = pop s
  unfold pop Nine.pop; omega

theorem row_cells (s : ℕ) (i : Fin 3) :
    cells s ∩ band i = Prod.mk i '' (hits (s >>> (4*i.val)) : Set (Fin 4)) := by
  ext ⟨a,b⟩
  simp [cells,idx,mem_band,hits,Nat.testBit_shiftRight]
  grind

theorem enc_row_cells (s : ℕ) (i : Fin 3) : (cells s ∩ band i).encard = ct s i.val := by
  have hf : Function.Injective (Prod.mk i : Fin 4 → Grid) := fun _ _ h => congrArg Prod.snd h
  rw [row_cells,hf.encard_image,encard_coe_eq_coe_finsetCard,hits_count,ct]

theorem enc_cells (s : ℕ) : (cells s).encard = size s := by
  let A (i : Fin 3) := cells s ∩ band i
  have h : cells s = A 0 ∪ A 1 ∪ A 2 := by
    ext ⟨i,j⟩
    fin_cases i <;> simp [A,mem_band]
  have h1 : Disjoint (A 0) (A 1) := by
    simp [disjoint_left,A,mem_band]; grind
  have h2 : Disjoint (A 0 ∪ A 1) (A 2) := by
    simp [disjoint_left,A,mem_band]; grind
  rw [h, encard_union_eq h2, encard_union_eq h1]
  simp [A, enc_row_cells, size]

noncomputable def rank (M : Matroid Grid) (s : ℕ) : ℕ := (M.eRk (cells s)).toNat

theorem rank_cast (M : Matroid Grid) (s : ℕ) : (rank M s : ℕ∞) = M.eRk (cells s) :=
  ENat.natCast_toNat (eRk_ne_top_iff.mpr (M.isRkFinite_of_finite (Set.toFinite _)))

theorem laws {M : Matroid Grid} (diff : Apart M) (rows : ∀ i, M.Indep (band i)) : Laws (rank M) where
  lower := by
    intro s
    have h (i : Fin 3) : ct s i.val ≤ rank M s := by
      rw [← Nat.cast_le (α := ℕ∞), rank_cast, ← enc_row_cells]
      exact ((rows i).subset inter_subset_right).encard_le_eRk_of_subset inter_subset_left
    exact max_le (h 0) (max_le (h 1) (h 2))
  mono := by
    intro s t e
    rw [← Nat.cast_le (α := ℕ∞),rank_cast,rank_cast]
    have eq := beq_iff_eq.mp e
    have h : cells s ∩ cells t = cells s := (cell_inter s t).symm.trans (congrArg cells eq)
    exact M.eRk_mono (h ▸ (inter_subset_right (s := cells s) (t := cells t)))
  step := by
    intro s i
    rw [← Nat.cast_le (α := ℕ∞),Nat.cast_add,Nat.cast_one,rank_cast,rank_cast,cell_union]
    apply (M.eRk_union_le_eRk_add_encard _ _).trans
    apply add_le_add_right
    apply encard_le_one_iff_subsingleton.mpr
    intro x hx y hy
    simp [cells,Fifteen.bit,Nat.one_shiftLeft,Nat.testBit_two_pow] at hx hy
    exact idx_injective (hx.symm.trans hy)
  square := by
    intro s t
    rw [← Nat.cast_le (α := ℕ∞),Nat.cast_add,Nat.cast_add,rank_cast,rank_cast,rank_cast,
      rank_cast,cell_inter,cell_union,add_comm]
    exact M.eRk_inter_add_eRk_union_le _ _


  erase := by
    intro s sz hr
    have ha : 4 ≤ M.eRk (cells s) := by
      rw [← rank_cast]; exact_mod_cast hr
    obtain ⟨I,hI,hi,hc⟩ := Matroid.le_eRk_iff.mp ha
    have ne : ¬ cells s ⊆ I := by
      intro sub
      have le := encard_le_encard sub
      rw [enc_cells,sz,hc] at le
      exact (by decide : ¬ (5:ℕ∞) ≤ 4) le
    obtain ⟨x,hx,out⟩ := not_subset.mp ne
    refine ⟨⟨idx x,idx_lt x⟩,hx,?_⟩
    rw [← Nat.cast_le (α := ℕ∞),rank_cast]
    have sub : I ⊆ cells (s ^^^ Fifteen.bit (idx x)) := by
      intro y hy
      have nf : idx x ≠ idx y := fun e => out ((idx_injective e).symm ▸ hy)
      simp [cells,Nat.testBit_xor,Fifteen.bit,Nat.one_shiftLeft,Nat.testBit_two_pow,nf,
        show s.testBit (idx y) = true from hI hy]
    exact hc.ge.trans (hi.encard_le_eRk_of_subset sub)
  apart := by
    intro s test
    simp only [balanced,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at test
    rw [← Nat.cast_le (α := ℕ∞),rank_cast,Nat.cast_add,Nat.cast_one]
    apply diff _ _ test.2
    intro i
    rw [enc_row_cells]
    fin_cases i
    · rfl
    · exact congrArg Nat.cast test.1.1.symm
    exact congrArg Nat.cast (test.1.1.trans test.1.2).symm

end Rota.Ends
