import Rota.Masks
import Rota.RankThreeRules
import Rota.ThreePlanesRules

open Set Matroid
namespace Rota.Nine

theorem placements {x y z : ℕ} (h : pack x y z) :
    ∃ p : Layout 3, column p 0 = cells x ∧ column p 1 = cells y ∧ column p 2 = cells z := by
  simp only [pack, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hx,hy⟩,hz⟩,hu⟩ := h
  let f (i : Fin 3) := if i=0 then x else if i=1 then y else z
  have hc : ∀ i j : Fin 3, (cells (f j) ∩ row i).encard = 1 := by
    intro i j
    rw [enc_row_cells]
    have hr : rainbow (f j) := by
      fin_cases j
      · exact hx
      · exact hy
      · exact hz
    simp only [rainbow,Bool.and_eq_true, beq_iff_eq] at hr
    fin_cases i
    · exact_mod_cast hr.1.1.2
    · exact_mod_cast hr.1.2
    · exact_mod_cast hr.2
  have hsingle : ∀ i j : Fin 3, ∃ k : Fin 3, cells (f j) ∩ row i = {(i,k)} := by
    intro i j
    obtain ⟨a,ha⟩ := encard_eq_one.mp (hc i j)
    have hmem : a ∈ cells (f j) ∩ row i := ha.symm ▸ mem_singleton _
    obtain ⟨k,rfl⟩ := hmem.2
    exact ⟨k,ha⟩
  choose b hb using hsingle
  have cover : cells x ∪ cells y ∪ cells z = univ := by
    rw [← cell_union, ← cell_union, hu, cell_all]
  have sur : ∀ i, Function.Surjective (b i) := by
    intro i k
    have mem : (i,k) ∈ cells x ∪ cells y ∪ cells z := cover.symm ▸ mem_univ _
    have c : ∃ j, (i,k) ∈ cells (f j) := by
      rcases mem with (h|h)|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    obtain ⟨j,hj⟩ := c
    have H : (i,k) ∈ cells (f j) ∩ row i := ⟨hj,⟨k,rfl⟩⟩
    rw [hb] at H
    exact ⟨j, (congrArg Prod.snd (mem_singleton_iff.mp H)).symm⟩
  let p : Layout 3 := fun i => Equiv.ofBijective (b i)
    ⟨Finite.injective_iff_surjective.mpr (sur i),sur i⟩
  have eq (j : Fin 3) : column p j = cells (f j) := by
    ext ⟨i,k⟩
    have q : (i,k) ∈ cells (f j) ↔ (i,k) ∈ cells (f j) ∩ row i :=
      ⟨fun h => ⟨h,⟨k,rfl⟩⟩,And.left⟩
    rw [q,hb]
    simp [column,p,eq_comm]
    rfl
  exact ⟨p,eq 0,eq 1,eq 2⟩

theorem independent {M : Matroid Grid} {x : ℕ} (hx : rainbow x)
    (h : 3 ≤ rank M x) : M.Indep (cells x) := by
  simp only [rainbow, Bool.and_eq_true, beq_iff_eq] at hx
  have hs : size x = 3 := by rw [size,hx.1.1.2,hx.1.2,hx.2]
  apply (M.isRkFinite_of_finite (Set.toFinite _)).indep_of_encard_le_eRk
  rw [enc_cells,hs,← rank_cast,Nat.cast_le]
  exact h

theorem solve_pack {M : Matroid Grid} {x y z : ℕ} (hp : pack x y z)
    (hg : Good (rank M) x y z) :
    ∃ p, Solves M p ∧ column p 0 = cells x ∧ column p 1 = cells y ∧ column p 2 = cells z := by
  obtain ⟨p,h0,h1,h2⟩ := placements hp
  refine ⟨p,?_,h0,h1,h2⟩
  simp only [pack, Bool.and_eq_true] at hp
  intro j
  fin_cases j
  · rw [show (⟨0,by decide⟩ : Fin 3) = 0 from rfl, h0]
    exact independent hp.1.1.1 hg.1
  · change M.Indep (column p 1)
    rw [h1]; exact independent hp.1.1.2 hg.2.1
  · change M.Indep (column p 2)
    rw [h2]; exact independent hp.1.2 hg.2.2

theorem three_planes {M : Matroid Grid} (rows : ∀ i, M.Indep (row i))
    (distinct : Distinct (rank M)) :
    ∃ p, Solves M p ∧ ∀ i j, i ≠ j → 4 ≤ M.eRk (column p i ∪ column p j) := by
  have ex : ∃ x y z, pack x y z ∧ Good (rank M) x y z ∧ Separate (rank M) x y z := by
    by_contra hn
    exact ThreePlanes.impossible _ (laws rows) (deletions M) distinct
      (fun x y z hp hg hs => hn ⟨x,y,z,hp,hg,hs⟩)
  obtain ⟨x,y,z,hp,hg,xy,xz,yz⟩ := ex
  obtain ⟨p,sp,h0,h1,h2⟩ := solve_pack hp hg
  have four (s t : ℕ) (h : 4 ≤ rank M (s ||| t)) : 4 ≤ M.eRk (cells s ∪ cells t) := by
    rw [← cell_union, ← rank_cast]; exact_mod_cast h
  refine ⟨p,sp,?_⟩
  intro i j hij
  have cases : ∀ a b : Fin 3, a ≠ b →
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨
      (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by decide
  rcases cases i j hij with h|h|h|h|h|h <;> rw [h.1,h.2]
  · rw [h0,h1]; exact four _ _ xy
  · rw [h0,h2]; exact four _ _ xz
  · rw [h1,h2]; exact four _ _ yz
  · rw [h1,h0,union_comm]; exact four _ _ xy
  · rw [h2,h0,union_comm]; exact four _ _ xz
  · rw [h2,h1,union_comm]; exact four _ _ yz

theorem pivot_cells (i t : Fin 3) (ht : t ≠ 0) :
    cells ((7 ^^^ (1 <<< i.val)) ||| (1 <<< (3*t.val+i.val))) =
      insert (t,i) (row 0) \ {(0,i)} := by
  have test : ∀ a b : Fin 3, b ≠ 0 → ∀ x : Grid,
      ((7 ^^^ (1 <<< a.val)) ||| (1 <<< (3*b.val+a.val)) : Nat).testBit (idx x) = true ↔
      (x = (b,a) ∨ x.1 = 0) ∧ x ≠ (0,a) := by decide
  ext x
  simp only [cells,mem_ofPred_eq,mem_sdiff,mem_insert_iff,mem_row_iff,mem_singleton_iff]
  exact test i t ht x

theorem rank_three_occurrences : OccurrenceProblem 3 := by
  intro M hr rows
  have hb : M.IsBase (row 0) := by
    apply (rows 0).isBase_of_eRk_ge (Set.toFinite _)
    rw [(rows 0).eRk_eq_encard, row_size,hr]
  have ex (i : Fin 3) : ∃ p : Equiv.Perm (Fin 3), (i = 0 → p = Equiv.refl _) ∧
      (i ≠ 0 → ∀ k, M.Indep (insert (i,p k) (row 0) \ {(0,k)})) := by
    by_cases h : i = 0
    · exact ⟨Equiv.refl _,fun _ => rfl, fun hn => (hn h).elim⟩
    obtain ⟨p,hp⟩ := match_rows hb (rows i) h
    exact ⟨p,fun he => (h he).elim,fun _ => hp⟩
  choose b he hw using ex
  let F : Grid → Grid := fun x => (x.1,b x.1 x.2)
  have inj : Function.Injective F := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    exact congrArg (Prod.mk i) ((b i).injective e)
  have rf (i : Fin 3) : F '' row i = row i := by
    rw [row, ← range_comp]
    exact (b i).surjective.range_comp (Prod.mk i)
  let N := M.comap F
  have rs : ∀ i, N.Indep (row i) := fun i =>
    comap_indep_iff.mpr ⟨(rf i).symm ▸ rows i, inj.injOn⟩
  have piv : Pivots (rank N) := by
    intro k hk j hj
    obtain ⟨t,ht,rfl⟩ : ∃ t : Fin 3, t ≠ 0 ∧ j = 3*t.val := by
      rcases hj with rfl|rfl
      · exact ⟨1,by decide,rfl⟩
      · exact ⟨2,by decide,rfl⟩
    let i : Fin 3 := ⟨k,hk⟩
    let s := (7 ^^^ (1 <<< k)) ||| (1 <<< (3*t.val+k))
    have hc : cells s = insert (t,i) (row 0) \ {(0,i)} := pivot_cells i t ht
    have hi : N.Indep (cells s) := by
      apply comap_indep_iff.mpr
      refine ⟨?_, inj.injOn⟩
      rw [hc,image_sdiff inj,image_insert_eq,rf,image_singleton]
      have h0 : F (0,i) = (0,i) := by simp [F, he 0 rfl]
      rw [h0]
      exact hw t ht i
    have sz : ∀ a b : Fin 3, b ≠ 0 →
        size ((7 ^^^ (1 <<< a.val)) ||| (1 <<< (3*b.val+a.val))) = 3 := by decide
    change 3 ≤ rank N s
    rw [rank,hi.eRk_eq_encard,enc_cells,show size s = 3 from sz i t ht]
    exact le_rfl
  have good : ∃ x y z, pack x y z ∧ Good (rank N) x y z := by
    by_contra hn
    exact RankThree.impossible _ (laws rs) piv (fun x y z hp hg => hn ⟨x,y,z,hp,hg⟩)
  obtain ⟨x,y,z,hp,hg⟩ := good
  obtain ⟨p,sp,_⟩ := solve_pack hp hg
  refine ⟨fun i => (p i).trans (b i), fun j => ?_⟩
  have h := (comap_indep_iff.mp (sp j)).1
  rw [column, ← range_comp] at h
  exact h

end Rota.Nine

theorem Rota.rank_three (α : Type*) : Rota.Square 3 α :=
  Rota.lift_square (by decide) Rota.Nine.rank_three_occurrences
