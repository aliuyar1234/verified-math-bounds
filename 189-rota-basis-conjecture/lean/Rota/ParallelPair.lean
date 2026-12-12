import Rota.DefectChoice

/-! The first step in the last-column repair. When the deficient column
has a parallel pair, one swap ensures all pairs are independent. -/
namespace Rota.Reduction
open Set Matroid Initial Function

variable {M : Board} {p : Layout 5} {i j : Color}

theorem four_others (s : Stage M p 4) (hj : j ∉ good M p) (ne : i ≠ j) :
    M.Indep (column p i) := by
  have eq := ncard_add_ncard_compl (good M p)
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at eq
  have bound := stage_count s
  have le : (good M p)ᶜ.ncard ≤ 1 := by omega
  by_contra hn
  exact ne ((ncard_le_one_iff (Set.toFinite _)).mp le hn hj)

theorem sparse_pair (h : Input M) (hs : Sparse M) {x y : Point} (ne : x ≠ y)
    (dep : ¬ M.Indep {x,y}) : M.closure {x} = {x,y} ∧ M.closure {y} = {x,y} := by
  have single (x : Point) : rk M {x} = 1 := by
    rw [rk_ind ((h.2 x.1).subset (singleton_subset_iff.mpr (show x ∈ row x.1 from
      mem_row_iff.mpr rfl))),ncard_singleton]
  have lt : rk M {x,y} < 2 := lt_of_not_ge (fun ge => dep (ind_of_rk (by rw [ncard_pair ne]; exact ge)))
  have ix : ({x} : Set Point) ⊆ {x,y} := by simp
  have iy : ({y} : Set Point) ⊆ {x,y} := by simp
  have r : rk M {x,y} = 1 := by have := rk_mono M ix; rw [single] at this; omega
  have le := hs.bound h (show rk M (M.closure {x,y}) = 1 by rw [rk_cl,r]) (by decide) (by decide)
  have eq := eq_of_subset_of_ncard_le (h.inside {x,y}) (by rw [ncard_pair ne]; exact le)
  exact ⟨(same_span ix (by rw [single,r])).trans eq.symm,
    (same_span iy (by rw [single,r])).trans eq.symm⟩

theorem swap_one (p : Layout 5) (i j k : Color) :
    ∃ p' : Layout 5,
      column p' j = insert (i,p i k) (column p j \ {(i,p i j)}) ∧
      column p' k = insert (i,p i j) (column p k \ {(i,p i k)}) ∧
      ∀ t, t ≠ j → t ≠ k → column p' t = column p t := by
  let e := Equiv.swap j k
  let q : Layout 5 := fun a => if a = i then e.trans (p a) else p a
  have eq (t : Color) : column q t = insert (i,p i (e t)) (column p t \ {(i,p i t)}) := by
    ext ⟨a,b⟩
    by_cases h : a = i
    · subst a; simp [column,q]; grind
    simp [column,q,h]
  refine ⟨q,by simpa [e] using eq j,by simpa [e] using eq k,?_⟩
  intro t tj tk
  rw [eq,show e t = t from Equiv.swap_apply_of_ne_of_ne tj tk]
  have : (i,p i t) ∈ column p t := mem_range_self i; grind

theorem parallel_pair (h : Input M) (hs : Sparse M) (s : Stage M p 4) :
    ∃ p', Stage M p' 4 ∧ Quality M p' 3 := by
  by_cases done : Quality M p 3
  · exact ⟨p,s,done⟩
  unfold Quality at done
  push Not at done
  obtain ⟨j,X,sub,sz,dep⟩ := done
  have lo : ¬ X.encard < (2:Nat) := fun lt => dep (small h p j X sub lt)
  rw [← (Set.toFinite _).cast_ncard_eq,Nat.cast_lt] at lo sz
  obtain ⟨x,y,ne,rfl⟩ := ncard_eq_two.mp (show X.ncard = 2 by omega)
  have bad : j ∉ good M p := fun hj => dep (Matroid.Indep.subset hj sub)
  have r := rank_bad s bad
  have xj := sub (mem_insert x {y})
  have yj := sub (by simp : y ∈ ({x,y} : Set Point))
  obtain ⟨i,rfl⟩ := xj
  let x := (i,p i j)
  have hx : x ∈ column p j := mem_range_self i
  have pair := sparse_pair h hs ne dep
  have exc : ¬ row i ⊆ M.closure (column p j) := by
    intro inc
    have le := (h.2 i).encard_le_eRk_of_subset inc
    rw [row_size,M.eRk_closure_eq,← cast_rk,r] at le
    exact (by decide : ¬ ((5:Nat) : ℕ∞) ≤ (4:Nat)) le
  obtain ⟨z,hz,out⟩ := not_subset.mp exc
  obtain ⟨k,hk,_⟩ := column_partition p z
  have kj : k ≠ j := by rintro rfl; exact out (h.inside _ hk)
  have zk : (i,p i k) = z := by
    obtain ⟨a,rfl⟩ := hk
    have eq : a = i := mem_row_iff.mp hz
    rw [eq]
  have rank : rk M (column p j \ {x}) = 4 := by
    have inc : column p j ⊆ M.closure (column p j \ {x}) := by
      intro a ha
      by_cases e : a = x
      · subst a
        apply M.closure_subset_closure (show {y} ⊆ column p j \ {x} from
          singleton_subset_iff.mpr ⟨yj,Ne.symm ne⟩)
        rw [pair.2]; exact mem_insert _ _
      exact h.inside _ ⟨ha,e⟩
    have e := rk_mono M inc
    rw [rk_cl] at e
    exact le_antisymm ((rk_mono _ sdiff_subset).trans r.le) (r.ge.trans e)
  have ind : M.Indep (column p j \ {x}) := ind_of_rk (by
    rw [rank,ncard_sdiff_singleton_of_mem hx,col_card])
  obtain ⟨p',eqj,eqk,fixed⟩ := swap_one p i j k
  rw [zk] at eqj eqk
  have ij : M.Indep (column p' j) := by
    rw [eqj]
    exact ((ind.notMem_closure_iff (h.ground _ (mem_singleton z))).mp
      (fun he => out (M.closure_subset_closure sdiff_subset he))).1
  have rest (l) (hl : l ≠ k) : M.Indep (column p' l) := by
    by_cases e : l = j
    · rwa [e]
    rw [fixed l e hl]; exact four_others s bad e
  have ik := (four_others s bad kj).sdiff {z}
  have bound : 4 ≤ rk M (column p' k) := by
    rw [eqk]
    apply le_trans _ (ind_le ik (subset_insert _ _))
    rw [ncard_sdiff_singleton_of_mem hk,col_card]
  refine ⟨p',stage_of_count ?_ ?_,?_⟩
  · intro l
    by_cases e : l = k
    · rwa [e]
    rw [rk_ind (rest l e),col_card]; decide
  · have sub' : univ \ {k} ⊆ good M p' := fun l hl => rest l hl.2
    have le := ncard_le_ncard sub'
    rw [ncard_sdiff_singleton_of_mem (mem_univ _),ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at le
    exact le
  intro l W w lt
  by_cases e : l = k
  · subst l
    rw [eqk] at w
    by_cases mem : x ∈ W
    · have low : (W \ {x}).ncard ≤ 1 := by
        rw [ncard_sdiff_singleton_of_mem mem]
        rw [← (Set.toFinite _).cast_ncard_eq,Nat.cast_lt] at lt; omega
      have inside : W \ {x} ⊆ column p k \ {z} := by
        change W ⊆ insert x _ at w
        exact sdiff_singleton_subset_iff.mpr w
      by_cases emp : W \ {x} = ∅
      · have subx : W ⊆ {x} := sdiff_eq_empty.mp emp
        exact (h.2 i).subset (subx.trans (singleton_subset_iff.mpr (mem_row_iff.mpr rfl)))
      have pos : 0 < (W \ {x}).ncard := (ncard_pos (Set.toFinite _)).mpr (nonempty_iff_ne_empty.mpr emp)
      obtain ⟨a,ea⟩ := ncard_eq_one.mp (show (W \ {x}).ncard = 1 by omega)
      have ha : a ∈ W \ {x} := ea.symm ▸ mem_singleton _
      have ak := (inside ha).1
      have aj := disjoint_left.mp (col_disjoint (p := p) kj) ak
      have ax : a ∉ M.closure {x} := by rw [pair.1]; exact fun he => aj (sub he)
      have sing := (h.2 i).subset (singleton_subset_iff.mpr (show x ∈ row i from mem_row_iff.mpr rfl))
      have ixa := ((sing.notMem_closure_iff (h.ground _ (mem_singleton a))).mp ax).1
      exact ixa.subset (by grind)
    exact ik.subset (by change W ⊆ insert x _ at w; grind)
  exact (rest l e).subset w

end Rota.Reduction
