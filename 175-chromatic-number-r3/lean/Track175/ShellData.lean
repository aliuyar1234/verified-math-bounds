module

public import Track175.ScalarCost

@[expose] public section

/-! Reconstruction of every stored nonscalar term from the certified
upper triangles. The derivative coordinate has index 19. -/
namespace Track175.ScalarBook
open Record Record.Data Words Gram
set_option maxHeartbeats 0
set_option maxRecDepth 8192

deriving instance DecidableEq for Track175.Record.Atom

def factor (l : ℕ) : ℤ := -(2*(l:ℤ)+1)

def pairCoeff (l i j : ℕ) : ℤ :=
  factor l * (rowAt (degreeMatrix l) i j - rowAt (parityMatrix l) i j) *
    (if i = j then 1 else 2)

def signedTerm (a : Atom) (c : ℤ) := if c = 0 then [] else [(a,c)]

def rowAtoms (l i : ℕ) : List Term :=
  ((List.range (i+1)).flatMap fun j =>
    signedTerm (.pair l (radiusAt i) (radiusAt j)) (pairCoeff l i j)) ++
  signedTerm (.mixed l (radiusAt i)) (2*factor l*rowAt (degreeMatrix l) i 19)

def degreeAtoms (l : ℕ) : List Term :=
  (List.range 19).flatMap (rowAtoms l) ++ [(.square l, factor l * rowAt (degreeMatrix l) 19 19)]

def collection := (List.range 135).map degreeAtoms

theorem data_length : shellChunks.flatten.length = 135 := by decide +kernel

theorem degree_link : (List.range 135).all (fun i =>
    decide (shellChunks.flatten[i]? = some (degreeAtoms i))) = true := by decide +kernel

theorem shell_eq : shellChunks.flatten = collection := by
  apply List.ext_getElem
  · rw [data_length, collection, List.length_map, List.length_range]
  intro i hi _
  rw [data_length] at hi
  have he := of_decide_eq_true (List.all_eq_true.mp degree_link i (List.mem_range.mpr hi))
  simp only [collection,List.getElem_map,List.getElem_range]
  exact (List.getElem_eq_iff _).mpr he

theorem radii_agree : entries.all (fun c =>
    decide (c.r = radiusAt c.i ∧ c.s = radiusAt c.j)) = true := by decide +kernel

theorem matrices_agree :
    ((List.range 135).map (fun i => (20, degreeMatrix i))).Perm
      (multipliers.filter (fun v => v.1 == 20)) := by
  have he : (List.range 135).map (fun i => (20, degreeMatrix i)) =
      multipliers.filter (fun v => v.1 == 20) := by decide +kernel
  exact he ▸ List.Perm.refl _

theorem degree_psd {l : ℕ} (h : l < 135) : Elimination.PSD (degreeMatrix l) := by
  have hm : ((20:ℕ),degreeMatrix l) ∈ (List.range 135).map (fun i => (20, degreeMatrix i)) := List.mem_map.mpr
    ⟨l,List.mem_range.mpr h,rfl⟩
  have he := matrices_agree.mem_iff.mp hm
  exact multipliers_psd.2 _ (List.mem_filter.mp he).1

end Track175.ScalarBook
