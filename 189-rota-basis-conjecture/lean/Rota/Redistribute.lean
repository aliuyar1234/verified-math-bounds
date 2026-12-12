import Rota.FifteenMatroid
import Rota.DefectChoice

/-! A local packing permutes precisely three of the entries in each row. -/
namespace Rota.Fifteen
open Set Initial Reduction Function

theorem col_unique {s : ℕ} (h : col s) (i : Color) : ∃! k : Fin 3, (i,k) ∈ pts s := by
  simp only [col,Bool.and_eq_true,beq_iff_eq] at h
  have one := congrArg (fun t : Nat => t.testBit i.val) h.1
  have two := congrArg (fun t : Nat => t.testBit i.val) h.2
  have m : (31:Nat).testBit i.val = true := (by decide : ∀ i : Fin 5, (31:Nat).testBit i.val = true) i
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,m,Bool.and_true,
    Nat.zero_testBit,Bool.or_eq_true,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at one two
  have eq (k : Fin 3) : (i,k) ∈ pts s ↔ s.testBit (5*k.val + i.val) = true := by
    simp [pts,addr,Nat.add_comm]
  have u : (i,0) ∈ pts s ∨ (i,1) ∈ pts s ∨ (i,2) ∈ pts s := by
    rw [eq,eq,eq]
    rw [show 5*(0:Fin 3).val = (0:Nat) by decide,Nat.zero_add]
    change s.testBit i.val = true ∨ s.testBit (5+i.val) = true ∨ s.testBit (10+i.val) = true
    grind
  have v : ¬ ((i,0) ∈ pts s ∧ (i,1) ∈ pts s) ∧ ¬ ((i,0) ∈ pts s ∧ (i,2) ∈ pts s) ∧
      ¬ ((i,1) ∈ pts s ∧ (i,2) ∈ pts s) := by
    simp only [eq,Fin.val_zero,Nat.mul_zero,Nat.zero_add,Fin.val_one,Nat.mul_one,
      show (2:Fin 3).val = 2 from rfl,show (5:Nat)*2 = 10 from rfl]
    grind
  rcases u with h|h|h
  · exact ⟨0,h,by intro j e; fin_cases j <;> grind⟩
  · exact ⟨1,h,by intro j e; fin_cases j <;> grind⟩
  exact ⟨2,h,by intro j e; fin_cases j <;> grind⟩

theorem unpack {s t u : ℕ} (h : pack3 s t u) :
    ∃ q : Color → Equiv.Perm (Fin 3), ∀ j,
      pts (Split.three s t u j) = range fun i => (i,q i j) := by
  simp only [pack3,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hs,ht⟩,hu⟩,all⟩ := h
  let G := Split.three s t u
  have hc (j) : col (G j) := by
    fin_cases j
    · exact hs
    · exact ht
    · exact hu
  have ex (i j) := (col_unique (hc j) i).exists
  choose v hv using ex
  have eq (i j k) (hm : (i,k) ∈ pts (G j)) : v i j = k :=
    (col_unique (hc j) i).unique (hv i j) hm
  have cover : pts s ∪ pts t ∪ pts u = univ := by
    rw [← union_pts,← union_pts,all]
    have test : ∀ x : Pos, (32767:Nat).testBit (addr x) = true := by decide
    exact eq_univ_of_forall test
  have sur (i) : Surjective (v i) := by
    intro k
    have e : (i,k) ∈ pts s ∪ pts t ∪ pts u := cover.symm ▸ mem_univ _
    rcases e with (e|e)|e
    · exact ⟨0,eq i 0 k e⟩
    · exact ⟨1,eq i 1 k e⟩
    exact ⟨2,eq i 2 k e⟩
  refine ⟨fun i => Equiv.ofBijective (v i) ⟨Finite.injective_iff_surjective.mpr (sur i),sur i⟩,?_⟩
  intro j
  apply Set.Subset.antisymm
  · rintro ⟨i,k⟩ e
    exact ⟨i,congrArg (Prod.mk i) (eq i j k e)⟩
  rintro _ ⟨i,rfl⟩
  exact hv i j

def window (p : Layout 5) (g : Fin 3 → Color) (e : Equiv.Perm Color) (x : Pos) : Point :=
  (e x.1,p (e x.1) (g x.2))

theorem window_inj (p : Layout 5) {g : Fin 3 → Color} (gi : Injective g) (e : Equiv.Perm Color) :
    Injective (window p g e) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  obtain ⟨a,b⟩ := Prod.mk.inj he
  obtain rfl := e.injective a
  exact congrArg (Prod.mk i) (gi ((p _).injective b))

theorem redistribute (p : Layout 5) {g : Fin 3 → Color} (gi : Injective g) (e : Equiv.Perm Color)
    {s t u : ℕ} (h : pack3 s t u) :
    ∃ p' : Layout 5, (∀ j, column p' (g j) = window p g e '' pts (Split.three s t u j)) ∧
      ∀ j, j ∉ range g → column p' j = column p j := by
  classical
  obtain ⟨q,hq⟩ := unpack h
  let E := Equiv.ofInjective g gi
  let r (i) := (q (e.symm i)).extendDomain E
  let p' : Layout 5 := fun i => (r i).trans (p i)
  refine ⟨p',fun j => ?_,fun j hj => ?_⟩
  · rw [hq,← range_comp,column,← e.surjective.range_comp]
    congr 1
    funext i
    have eq : r (e i) (g j) = g (q i j) := by
      unfold r
      rw [e.symm_apply_apply]
      exact (q i).extendDomain_apply_image E j
    change (e i,p (e i) (r (e i) (g j))) = (e i,p (e i) (g (q i j)))
    rw [eq]
  unfold column
  congr 1
  funext i
  have he : r i j = j := (q (e.symm i)).extendDomain_apply_not_subtype E hj
  change (i,p i (r i j)) = _
  rw [he]

theorem improve_window {M : Board} {p : Layout 5} {k : ℕ} (st : Stage M p k)
    {g : Fin 3 → Color} (gi : Injective g) (e : Equiv.Perm Color)
    (hy : g 0 ∉ good M p) (hz : g 2 ∉ good M p)
    (nb : ¬ Blocked (interpretation M (window p g e))) : ∃ p', Stage M p' (k+1) := by
  unfold Blocked at nb
  push Not at nb
  obtain ⟨s,t,u,x,pack,hx,a,b,c⟩ := nb
  obtain ⟨p',cols,unchanged⟩ := redistribute p gi e pack
  have i0 : M.Indep (column p' (g 0)) := by rw [cols]; exact a
  have i1 : M.Indep (column p' (g 1)) := by rw [cols]; exact b
  have bound : 4 ≤ rk M (column p' (g 2)) := by
    let f := window p g e
    have sub : column p' (g 2) ⊆ f '' pts (u ^^^ bit x) ∪ f '' pts (bit x) := by
      rw [cols,← image_union]
      apply image_mono
      change pts u ⊆ _
      intro z hz'
      simp only [pts,mem_ofPred_eq,mem_union,Nat.testBit_xor] at hz' ⊢
      cases (bit x).testBit (addr z) <;> simp [hz']
    have small : (f '' pts (bit x)).ncard ≤ 1 := by
      apply (ncard_image_le (f := f) (s := pts (bit x)) (Set.toFinite _)).trans
      refine ncard_le_one_iff_subsingleton.mpr ?_
      intro i hi j hj
      simp [pts,bit,Nat.one_shiftLeft,Nat.testBit_two_pow] at hi hj
      exact addr_inj (hi.symm.trans hj)
    have sub' : f '' pts (u ^^^ bit x) ⊆ column p' (g 2) := by
      rw [cols]
      apply image_mono
      change pts (u ^^^ bit x) ⊆ pts u
      intro z hz'
      have bitset : u.testBit x = true := by assumption
      simp only [pts,mem_ofPred_eq,Nat.testBit_xor,bit,Nat.one_shiftLeft,Nat.testBit_two_pow] at hz' ⊢
      by_cases he : x = addr z
      · rwa [← he]
      simpa [he] using hz'
    have low := (ncard_le_ncard sub).trans (ncard_union_le _ _)
    rw [col_card] at low
    exact le_trans (show 4 ≤ (f '' pts (u ^^^ bit x)).ncard by omega) (ind_le c sub')
  refine ⟨p',stage_of_count ?_ ?_⟩
  · intro j
    by_cases hj : j ∈ range g
    · obtain ⟨i,rfl⟩ := hj
      fin_cases i
      · exact le_trans (by decide : 4 ≤ 5) ((col_card _ _).ge.trans (ind_le i0 Subset.rfl))
      · exact le_trans (by decide : 4 ≤ 5) ((col_card _ _).ge.trans (ind_le i1 Subset.rfl))
      exact bound
    rw [unchanged j hj,← Nat.cast_le (α := ℕ∞),cast_rk]; exact st.1 j
  have inc : insert (g 0) (good M p) ⊆ good M p' := by
    refine insert_subset_iff.mpr ⟨i0,?_⟩
    intro j hj
    by_cases inside : j ∈ range g
    · obtain ⟨i,rfl⟩ := inside
      fin_cases i
      · exact (hy hj).elim
      · exact i1
      exact (hz hj).elim
    change M.Indep (column p' j)
    rw [unchanged j inside]; exact hj
  have le := ncard_le_ncard inc
  rw [ncard_insert_of_notMem hy] at le
  exact (Nat.succ_le_succ (stage_count st)).trans le

end Rota.Fifteen
