import Rota.Ends.Parts

namespace Rota.Ends
open Set Initial Reduction Matroid Function

def front (e : Equiv.Perm Color) (i : Row) : Part := row (e ⟨i.val,by omega⟩)

variable {M : Board} {H : Part} {e : Equiv.Perm Color}

theorem separated (e : Equiv.Perm Color) (i j) (ne : i ≠ j) :
    Disjoint (front e i) (front e j) := by
  apply disjoint_left.mpr
  intro x a b
  exact ne (Fin.ext (congrArg (fun x : Color => x.val) (e.injective ((mem_row_iff.mp a).symm.trans (mem_row_iff.mp b)))))

theorem full_row (h : Input M) (i : Color) : M.IsBase (row i) := by
  apply (h.2 _).isBase_of_eRk_ge (Set.toFinite _)
  rw [h.1,(h.2 _).eRk_eq_encard,row_size]; exact le_rfl

theorem front_bases (h : Input M) (e : Equiv.Perm Color) : ∀ i, M.IsBase (front e i) :=
  fun _ => full_row h _

theorem front_size (e : Equiv.Perm Color) (i) : (front e i).ncard = 5 := by
  rw [← Nat.cast_inj (R := ℕ∞),(Set.toFinite _).cast_ncard_eq,front,row_size]

theorem saturated (h : Input M) {S : Part} (sat : ∀ i, rk M S ≤ (front e i ∩ S).ncard) :
    ∀ j, j < 3 → M.IsBasis (row (e j) ∩ S) S := by
  intro j hj
  let i : Row := ⟨j.val,hj⟩
  have ind := (h.2 (e j)).subset (inter_subset_left (t := S))
  apply (isBasis_iff_indep_encard_eq_of_finite (Set.toFinite _) (h.ground _)).mpr
  refine ⟨inter_subset_right,ind,?_⟩
  rw [← (Set.toFinite _).cast_ncard_eq,← cast_rk,Nat.cast_inj]
  exact le_antisymm (ind_le ind inter_subset_right) (sat i)

theorem free_point (h : Input M) (no : ¬ Shares M 2 3) (e : Equiv.Perm Color) :
    Free M (front e) 1 := by
  intro S alt sat
  apply no
  refine ⟨S,e,?_,saturated h sat⟩
  rw [← cast_rk]; rcases alt with a|a <;> rw [a] <;> decide

theorem free_hyper (h : Input M) (no : ¬ Shares M 2 3) (pt : ¬ Shares M 1 1)
    (e : Equiv.Perm Color) : Free M (front e) 0 := by
  intro S alt sat
  rcases alt with a|a
  · exact pt ⟨S,e,.inl (by rw [← cast_rk,a]; rfl),saturated h sat⟩
  exact no ⟨S,e,.inl (by rw [← cast_rk,a]; rfl),saturated h sat⟩

theorem front_sat (sat : ∀ i, i < 3 → M.IsBasis (row (e i) ∩ H) H) (i : Row) :
    M.IsBasis (front e i ∩ H) H := sat ⟨i.val,by omega⟩ i.isLt

theorem finish_ready (step : Residual.FiniteCompletion) (h : Input M)
    {D : Row → Color → Point} (r : Prefix.Ready M (front e) D) : ∃ p, Solves M p := by
  obtain ⟨d,g,hd,hg,ext⟩ := Residual.extend_ready step h.1 r (full_row h (e 3)) (full_row h (e 4))
  let b := Split.five (D 0) (D 1) (D 2) d g
  have hb (i) : BijOn (b i) univ (row (e i)) := by
    fin_cases i
    · exact r.1 0
    · exact r.1 1
    · exact r.1 2
    · exact hd
    exact hg
  have hc (j) : M.IsBase (range fun i => b i j) := by
    have hh := ext j
    rw [Split.range3] at hh
    rw [Split.range5]
    convert hh using 1
    ext x; norm_num [b,Split.five]
  have pos (i j) : b i j = (e i,(b i j).2) := by
    obtain ⟨k,hk⟩ := (hb i).mapsTo (mem_univ j)
    rw [← hk]
  have bij (i) : Function.Bijective (fun j => (b i j).2) := by
    constructor
    · intro j k eq
      exact (hb i).injOn (mem_univ _) (mem_univ _)
        ((pos i j).trans ((congrArg (Prod.mk (e i)) eq).trans (pos i k).symm))
    · intro k
      obtain ⟨j,_,hj⟩ := (hb i).surjOn (show (e i,k) ∈ row (e i) from ⟨k,rfl⟩)
      exact ⟨j,congrArg Prod.snd hj⟩
  let p : Layout 5 := fun i => Equiv.ofBijective _ (bij (e.symm i))
  refine ⟨p,fun j => (hc j).indep.subset ?_⟩
  rintro _ ⟨i,rfl⟩
  refine ⟨e.symm i,?_⟩
  exact (pos _ j).trans (Prod.ext (e.apply_symm_apply i) rfl)

end Rota.Ends
