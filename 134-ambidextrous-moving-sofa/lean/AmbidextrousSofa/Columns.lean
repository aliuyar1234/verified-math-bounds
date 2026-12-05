import Mathlib.Data.List.GetD
import AmbidextrousSofa.TurnMeasurements
import AmbidextrousSofa.BranchReplay

namespace AmbidextrousSofa
open Set MeasureTheory Slices Schedule

namespace CellStrip
noncomputable def intercept {s z lo hi w} (a : CellStrip s z lo hi w) := a.fits.choose
noncomputable def slope {s z lo hi w} (a : CellStrip s z lo hi w) := a.fits.choose_spec.choose
theorem chosen {s z lo hi w} (a : CellStrip s z lo hi w) :
    a.intercept ∈ Icc (-2) 2 ∧ a.slope ∈ Icc lo hi ∧
    ∀ p ∈ s,a.intercept+a.slope*p.1 ≤ p.2 ∧ p.2 ≤ a.intercept+a.slope*p.1+z*w := a.fits.choose_spec.choose_spec
end CellStrip

def meshAngles (grid : Radix.Grid) (m e : Fin 8) : List Nat :=
  let ids := grid.angleIds
  (ids.filter (fun i => i < 48-(cut m).val))++
    ((ids.filter (fun i => (cut m).val ≤ i && i < 48-(cut e).val)).map (48+·))

def firstAngle (k : Nat) : Fin 48 := ⟨k%48,Nat.mod_lt _ (by decide)⟩
noncomputable def poseColumn (s : Set Plane) (z : ℝ) (angle : Nat) (right : Bool) :=
  let f := framed s z (48≤angle)
  let k := firstAngle angle
  if right then rightWall f (co k) (si k) else leftWall f (co k) (si k)

theorem poseColumn_bounds {s z} (b : Slices.SliceBody s z) (angle : Nat) (right : Bool) :
    poseColumn s z angle right ∈ Icc 0 z := by
  let k := firstAngle angle
  obtain ⟨hco,hco',hsi,hsq,hh⟩ := Schedule.table k
  have hc : 0<(co k:ℝ) := by exact_mod_cast hco
  have hs : 0<(si k:ℝ) := by exact_mod_cast hsi
  have hcle : (co k:ℝ)≤1 := by exact_mod_cast hco'.le
  have hsle : (si k:ℝ)≤1 := by
    have := (Schedule.table k.rev).2.1
    rw [hh] at this
    exact_mod_cast this.le
  have hz : 0≤z := by obtain ⟨p,hp⟩ := b.nonempty; exact (b.box _ hp).1.trans (b.box _ hp).2
  obtain ⟨h₁,h₂⟩ := (framed_body b (48≤angle)).wall_bounds hc hs
  cases right with
  | false => exact ⟨h₁.1,h₁.2.trans ((mul_le_mul_of_nonneg_right hcle hz).trans_eq (one_mul _))⟩
  | true => exact ⟨h₂.1,h₂.2.trans ((mul_le_mul_of_nonneg_right hsle hz).trans_eq (one_mul _))⟩

noncomputable def endColumns {S s m e z} (b : CaseBody S s m e z) : List ℝ :=
  (if h : 0<m.val then [(b.middle h).intercept,(b.middle h).slope] else [])++
    (if h : 0<e.val then [(b.exit h).intercept,(b.exit h).slope] else [])

theorem slopeAt_bounds (k : Fin 8) : slopeAt k ∈ Icc (0:ℝ) 1 := by
  have ht : ∀ i : Fin 8, si (cut i)/co (cut i) ∈ Icc (0:ℚ) 1 := by decide +kernel
  obtain ⟨h₁,h₂⟩ := ht k
  unfold slopeAt
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem endColumns_lower {S s m e z} (b : CaseBody S s m e z) (x : ℝ) (hx : x ∈ endColumns b) :
    -2 ≤ x := by
  unfold endColumns at hx
  rcases List.mem_append.mp hx with h | h
  · split at h
    · rename_i hpos
      obtain rfl | rfl := by simpa using h
      · exact (b.middle hpos).chosen.1.1
      · linarith [(b.middle hpos).chosen.2.1.1,(slopeAt_bounds (previous m)).1]
    · contradiction
  · split at h
    · rename_i hpos
      obtain rfl | rfl := by simpa using h
      · exact (b.exit hpos).chosen.1.1
      · linarith [(b.exit hpos).chosen.2.1.1,(slopeAt_bounds e).2]
    · contradiction

noncomputable def column {S s m e z} (b : CaseBody S s m e z) (g : Radix.Grid) (k : Nat) : ℝ :=
  if k=0 then z
  else if k≤g.cells then cellAverage (bottom s) g.cells (k-1)
  else if k≤2*g.cells then cellAverage (top s z) g.cells (k-1-g.cells)
  else
    let j := k-(1+2*g.cells)
    let angles := meshAngles g m e
    if j<2*angles.length then poseColumn s z (angles.getD (j/2) 0) (j%2=1)
    else (endColumns b).getD (j-2*angles.length) 0

@[simp] theorem column_zero {S s m e z} (b : CaseBody S s m e z) (g : Radix.Grid) : column b g 0=z := by simp [column]
theorem column_low {S s m e z} (b : CaseBody S s m e z) (g : Radix.Grid) (i : Nat) (h : i<g.cells) :
    column b g (1+i)=cellAverage (bottom s) g.cells i := by
  simp [column,show 1+i≤g.cells by omega]
theorem column_high {S s m e z} (b : CaseBody S s m e z) (g : Radix.Grid) (i : Nat) (h : i<g.cells) :
    column b g (1+g.cells+i)=cellAverage (top s z) g.cells i := by
  simp [column,show ¬1+g.cells+i≤g.cells by omega,
    show 1+g.cells+i≤2*g.cells by omega,show 1+g.cells+i-1-g.cells=i by omega]

theorem column_lower {S s m e z} (b : CaseBody S s m e z) (g : Radix.Grid) (k : Nat) : -2 ≤ column b g k := by
  let body := finitePoseBody b.toFinitePoses
  unfold column
  split_ifs with h₀ h₁ h₂
  · linarith [b.scale.1]
  · have hh : k-1<g.cells := by omega
    obtain ⟨hl,hr,hu⟩ := grid_bounds hh
    rw [← mean_eq_cell (Nat.zero_lt_of_lt hh)]
    linarith [(body.mean_bounds hr hl hu).1]
  · have hh : k-1-g.cells<g.cells := by omega
    obtain ⟨hl,hr,hu⟩ := grid_bounds hh
    rw [← mean_eq_cell (Nat.zero_lt_of_lt hh)]
    linarith [(body.mean_bounds hr hl hu).2.1]
  · dsimp only
    split
    · linarith [(poseColumn_bounds body ((meshAngles g m e).getD ((k-(1+2*g.cells))/2) 0) ((k-(1+2*g.cells))%2=1)).1]
    · generalize k-(1+2*g.cells)-2*(meshAngles g m e).length = i
      by_cases h : i<(endColumns b).length
      · rw [List.getD_eq_getElem _ _ h]
        exact endColumns_lower b _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (by omega)]
        norm_num

end AmbidextrousSofa
