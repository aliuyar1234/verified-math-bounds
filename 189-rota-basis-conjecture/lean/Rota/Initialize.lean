import Rota.Transversals
import Rota.Outside

/-! Arrange the fifteen entries left after two disjoint rainbow bases. -/
namespace Rota.Reduction
open Set Matroid Initial Function

theorem Triples.arrange {M : Board} {A : Color → Set Point}
    (a : Triples A) (h : Input M) (hs : Sparse M) :
    ∃ B : Color → Fin 3 → Point, (∀ i, BijOn (B i) univ (A i)) ∧
      ∀ j, 4 ≤ rk M (range fun i => B i j) := by
  classical
  obtain ⟨d,e,de,diff,lines,rest⟩ := a.select h hs
  obtain ⟨g,hg⟩ := enum (show (univ \ {d,e} : Set Color).ncard = 3 by
    rw [ncard_sdiff (subset_univ _),ncard_univ,Nat.card_eq_fintype_card,
      Fintype.card_fin,ncard_pair de])
  have gi := injOn_univ.mp hg.injOn
  obtain ⟨b,hb,hc,hd⟩ := a.transversals h hs gi (injOn_univ.mp (rest.comp hg.injOn hg.mapsTo))
  let C := fun j => range fun i => b i j
  obtain ⟨f,fi,hf⟩ := a.separate h de diff lines C (fun j => (hc j).2) hd
  have ex (i : Color) : ∃ t : Fin 3 → Point, BijOn t univ (A i) ∧
      (∀ k, g k = i → t = b k) ∧ ∀ j, f j ∈ A i → t j = f j := by
    by_cases w : ∃ k, g k = i
    · obtain ⟨k,rfl⟩ := w
      refine ⟨b k,hb k,fun l hl => congrArg b (gi hl).symm,?_⟩
      intro j hj
      exfalso
      have out := (hg.mapsTo (mem_univ k)).2
      have wj := (mem_row_iff.mp (a.rows _ hj)).symm
      rcases (hf j).1 with x|x
      · exact out (Or.inl (wj.trans (mem_row_iff.mp (a.rows d x))))
      · exact out (Or.inr (wj.trans (mem_row_iff.mp (a.rows e x))))
    obtain ⟨t,ht,he⟩ := extend_bij (A := {j | f j ∈ A i}) (B := A i) (f := f)
      (by rw [a.size,Fintype.card_fin]) (fun _ hx => hx) fi.injOn
    exact ⟨t,ht,fun k hk => (w ⟨k,hk⟩).elim,he⟩
  choose B hB hbb hff using ex
  refine ⟨B,hB,fun j => ?_⟩
  have sub : insert (f j) (C j) ⊆ range fun i => B i j := by
    apply insert_subset_iff.mpr
    constructor
    · rcases (hf j).1 with hd'|he'
      · exact ⟨d,hff d j hd'⟩
      · exact ⟨e,hff e j he'⟩
    rintro _ ⟨k,rfl⟩
    exact ⟨g k,congrFun (hbb _ k rfl) j⟩
  obtain ⟨ind,out⟩ := ((hc j).1.notMem_closure_iff (h.ground _ (mem_singleton (f j)))).mp (hf j).2
  have sz := (hc j).2
  rw [rk_ind (hc j).1] at sz
  apply (ind_le ind sub).trans'
  rw [ncard_insert_of_notMem out,sz]

theorem initialization : Initialize := by
  intro M h hs T U ht rt hu ru dis
  choose t tt tr using rt
  choose u uu ur using ru
  have ne (i) : t i ≠ u i := fun e => disjoint_left.mp dis (tt i) (e.symm ▸ uu i)
  let A (i : Color) := row i \ {t i,u i}
  have a : Triples A := by
    refine ⟨fun _ => sdiff_subset,fun i => ?_⟩
    have sub : {t i,u i} ⊆ row i := insert_subset_iff.mpr ⟨tr i,singleton_subset_iff.mpr (ur i)⟩
    have sz : (row i).ncard = 5 := by
      rw [← Nat.cast_inj (R := ℕ∞),(Set.toFinite _).cast_ncard_eq,row_size]
    rw [show A i = row i \ {t i,u i} from rfl,ncard_sdiff sub,sz,ncard_pair (ne i)]
  obtain ⟨B,hB,hc⟩ := a.arrange h hs
  let F (i : Color) := Split.five (t i) (u i) (B i 0) (B i 1) (B i 2)
  have eq (i) : range (F i) = row i := by
    have ran : range (B i) = A i := image_univ.symm.trans (hB i).image_eq
    rw [Split.range3] at ran
    rw [Split.range5]
    change {t i,u i,B i 0,B i 1,B i 2} = row i
    rw [ran]
    have := tr i
    have := ur i
    unfold A
    grind
  have bij (i) : Bijective (fun j => (F i j).2) := by
    have sur : Surjective (fun j => (F i j).2) := by
      intro k
      obtain ⟨j,e⟩ : (i,k) ∈ range (F i) := (eq i).symm ▸ (show (i,k) ∈ row i from ⟨k,rfl⟩)
      exact ⟨j,congrArg Prod.snd e⟩
    exact ⟨Finite.injective_iff_surjective.mpr sur,sur⟩
  let p : Layout 5 := fun i => Equiv.ofBijective _ (bij i)
  have col (j) : column p j = range (fun i => F i j) := by
    unfold column
    congr 1
    funext i
    have e : (F i j).1 = i := mem_row_iff.mp (show F i j ∈ row i by rw [← eq]; exact mem_range_self _)
    exact Prod.ext e.symm rfl
  have i0 : M.Indep (column p 0) := by
    rw [col]; exact ht.indep.subset (range_subset_iff.mpr tt)
  have i1 : M.Indep (column p 1) := by
    rw [col]; exact hu.indep.subset (range_subset_iff.mpr uu)
  have bound (j) (ind : M.Indep (column p j)) : 4 ≤ M.eRk (column p j) := by
    rw [ind.eRk_eq_encard,column_size]; decide
  have four (j) : 4 ≤ M.eRk (range fun i => B i j) := by
    rw [← cast_rk]; exact_mod_cast hc j
  refine ⟨p,?_,Fin.castLEEmb (by decide),?_⟩
  · intro j
    fin_cases j
    · exact bound 0 i0
    · exact bound 1 i1
    · rw [col]; exact four 0
    · rw [col]; exact four 1
    · rw [col]; exact four 2
  intro i
  fin_cases i
  · exact i0
  · exact i1

end Rota.Reduction
