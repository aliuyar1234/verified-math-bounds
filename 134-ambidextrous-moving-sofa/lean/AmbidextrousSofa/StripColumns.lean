import AmbidextrousSofa.ColumnRows

namespace AmbidextrousSofa
open Set MeasureTheory Slices Radix Schedule

def extraBase (grid : Grid) (m e : Fin 8) := 1+2*grid.cells+2*(meshAngles grid m e).length

theorem column_extra {S s m e z} (b : CaseBody S s m e z) (grid : Grid) (i : Nat) :
    column b grid (extraBase grid m e+i)=(endColumns b).getD i 0 := by
  let k := extraBase grid m e+i
  have h₀ : k≠0 := by dsimp [k,extraBase];omega
  have h₁ : ¬k≤grid.cells := by dsimp [k,extraBase];omega
  have h₂ : ¬k≤2*grid.cells := by dsimp [k,extraBase];omega
  have hj : k-(1+2*grid.cells)=2*(meshAngles grid m e).length+i := by dsimp [k,extraBase];omega
  have h₃ : ¬2*(meshAngles grid m e).length+i<2*(meshAngles grid m e).length := by omega
  change column b grid k=_
  simp only [column,ite_eq_right h₀,ite_eq_right h₁,ite_eq_right h₂,hj,ite_eq_right h₃]
  congr 1
  omega

def stripBase (g : Grid) (m e : Fin 8) (exit : Bool) :=
  extraBase g m e+(if exit && decide (0<m.val) then 2 else 0)

noncomputable def stripThick (m e : Fin 8) (exit : Bool) :=
  if exit then inverseCosAt e else inverseCosAt m
noncomputable def stripLo (m e : Fin 8) (exit : Bool) :=
  if exit then -(slopeAt e) else slopeAt (previous m)
noncomputable def stripHi (m e : Fin 8) (exit : Bool) :=
  if exit then -(slopeAt (previous e)) else slopeAt m

theorem strip_columns {S s m e z} (b : CaseBody S s m e z) (grid : Grid) (exit : Bool)
    (used : 0<(if exit then e.val else m.val)) :
    let j := stripBase grid m e exit
    let B := column b grid j
    let K := column b grid (j+1)
    B ∈ Icc (-2) 2 ∧ K ∈ Icc (stripLo m e exit) (stripHi m e exit) ∧
    ∀ p ∈ s,B+K*p.1 ≤ p.2 ∧ p.2 ≤ B+K*p.1+z*stripThick m e exit := by
  cases exit with
  | false =>
    change 0<m.val at used
    have hh := (b.middle used).chosen
    rw [show stripBase grid m e false=extraBase grid m e+0 by rfl]
    dsimp only
    rw [show extraBase grid m e+0+1=extraBase grid m e+1 by omega,column_extra b grid 0,column_extra b grid 1]
    simpa [endColumns,used,stripLo,stripHi,stripThick] using hh
  | true =>
    change 0<e.val at used
    have hh := (b.exit used).chosen
    by_cases hm : 0<m.val
    · have h₁ : stripBase grid m e true=extraBase grid m e+2 := by simp [stripBase,hm]
      rw [h₁]
      dsimp only
      rw [show extraBase grid m e+2+1=extraBase grid m e+3 by omega,column_extra,column_extra]
      simpa [endColumns,hm,used,stripLo,stripHi,stripThick] using hh
    · have h₁ : stripBase grid m e true=extraBase grid m e+0 := by simp [stripBase,hm]
      rw [h₁]
      dsimp only
      rw [show extraBase grid m e+0+1=extraBase grid m e+1 by omega,column_extra b grid 0,column_extra b grid 1]
      simpa [endColumns,hm,used,stripLo,stripHi,stripThick] using hh

theorem strip_cell_columns {S s m e z} (b : CaseBody S s m e z) (grid : Grid) (exit : Bool)
    (used : 0<(if exit then e.val else m.val)) {i : Nat} (hi : i<grid.cells) :
    let j := stripBase grid m e exit
    let B := column b grid j
    let K := column b grid (j+1)
    let mid := (gridLeft grid.cells i+gridRight grid.cells i)/2
    B+K*mid ≤ column b grid (deficitIndex grid i false) ∧
      -B-K*mid+(1-stripThick m e exit)*z ≤ column b grid (deficitIndex grid i true) := by
  dsimp only
  rw [column_deficit b grid hi,column_deficit b grid hi]
  obtain ⟨hl,hr,hu⟩ := grid_bounds hi
  exact strip_averages (finitePoseBody b.toFinitePoses) hr hl hu (strip_columns b grid exit used).2.2

end AmbidextrousSofa
