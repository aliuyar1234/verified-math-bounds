import AmbidextrousSofa.OtherRows

namespace AmbidextrousSofa.Radix
open Set MeasureTheory Slices Schedule

def extraBounds (m e : Fin 8) : List (ℚ × ℚ) :=
  (if 0<m.val then [(-2,2),(si (cut (previous m))/co (cut (previous m)),si (cut m)/co (cut m))] else [])++
    (if 0<e.val then [(-2,2),(-(si (cut e)/co (cut e)),-(si (cut (previous e))/co (cut (previous e))))] else [])

def realBox (m e : Fin 8) (g : Grid) : List (ℚ × ℚ) :=
  (1/5,61/100)::(List.replicate (2*g.cells+2*(meshAngles g m e).length) (0,61/100)++extraBounds m e)
def fixedBox (m e : Fin 8) (g : Grid) := (realBox m e g).map (fun ab => (⌊ab.1*100000⌋,⌈ab.2*100000⌉))

theorem mild_column {S s m e z} (b : CaseBody S s m e z) (grid : Grid) {k : Nat}
    (hk : k<extraBase grid m e) (hp : 0<k) : column b grid k ∈ Icc 0 z := by
  let body := finitePoseBody b.toFinitePoses
  have limits (i : Nat) (hi : i<grid.cells) :
      cellAverage (bottom s) grid.cells i ∈ Icc 0 z ∧ cellAverage (top s z) grid.cells i ∈ Icc 0 z := by
    obtain ⟨hl,hr,hu⟩ := grid_bounds hi
    obtain ⟨ha,hb,hc⟩ := body.mean_bounds hr hl hu
    rw [←mean_eq_cell (Nat.zero_lt_of_lt hi),←mean_eq_cell (Nat.zero_lt_of_lt hi)]
    exact ⟨⟨ha,by linarith⟩,⟨hb,by linarith⟩⟩
  have h₀ : k≠0 := hp.ne'
  unfold column
  simp only [ite_eq_right h₀]
  split_ifs with h₁ h₂
  · exact (limits (k-1) (by omega)).1
  · exact (limits (k-1-grid.cells) (by omega)).2
  · exact poseColumn_bounds body _ _
  · dsimp [extraBase] at hk
    omega

theorem end_bounds {S s m e z} (b : CaseBody S s m e z) :
    List.Forall₂ (fun x ab => x ∈ Icc (ab.1:ℝ) (ab.2:ℝ)) (endColumns b) (extraBounds m e) := by
  unfold endColumns extraBounds
  apply List.rel_append
  · by_cases hm : 0<m.val
    · simp only [dite_eq_left hm,ite_eq_left hm,List.forall₂_cons,List.forall₂_nil_left_iff,and_true]
      have h := (b.middle hm).chosen
      simpa [slopeAt] using And.intro h.1 h.2.1
    · simp [hm]
  · by_cases he : 0<e.val
    · simp only [dite_eq_left he,ite_eq_left he,List.forall₂_cons,List.forall₂_nil_left_iff,and_true]
      have h := (b.exit he).chosen
      simpa [slopeAt] using And.intro h.1 h.2.1
    · simp [he]

theorem realBox_length (m e : Fin 8) (g : Grid) : (realBox m e g).length=layoutWidth m e g := by
  by_cases hm : 0<m.val <;> by_cases he : 0<e.val <;> simp [realBox,layoutWidth,extraBounds,extraBase,hm,he] <;> omega

theorem column_box {S s m e z} (b : CaseBody S s m e z) (g : Grid) (k : Fin (realBox m e g).length) :
    column b g k.val ∈ Icc (((realBox m e g)[k.val].1:ℚ):ℝ) (((realBox m e g)[k.val].2:ℚ):ℝ) := by
  let j := k.val
  by_cases hz : j=0
  · have h : k.val=0 := hz
    simpa [realBox,h] using b.scale
  · by_cases hc : j<extraBase g m e
    · have hp := mild_column b g hc (Nat.pos_of_ne_zero hz)
      have hlen : j-1<2*g.cells+2*(meshAngles g m e).length := by dsimp [extraBase] at hc;omega
      have hh : (realBox m e g)[k.val]=(0,61/100) := by
        obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hz
        change k.val=i+1 at hi
        simp only [realBox,hi,List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp;omega),List.getElem_replicate]
      rw [hh]
      exact ⟨by simpa using hp.1,by simpa using hp.2.trans b.scale.2⟩
    · let i := k.val-extraBase g m e
      have he : k.val=extraBase g m e+i := by dsimp [i,j] at *;omega
      have eB := end_bounds b
      have hlen : i<(extraBounds m e).length := by
        have h := k.isLt
        simp [realBox] at h
        dsimp [extraBase,i,j] at *
        omega
      have hi : i<(endColumns b).length := eB.length_eq ▸ hlen
      have hh := List.forall₂_iff_get.mp eB
      have hmem := hh.2 i hi hlen
      have hcol : column b g k.val=(endColumns b)[i] := by
        rw [he,column_extra,List.getD_eq_getElem _ _ hi]
      have hix : (realBox m e g)[k.val]=(extraBounds m e)[i] := by
        have hh' : k.val=(2*g.cells+2*(meshAngles g m e).length+i)+1 := by dsimp [extraBase] at he;omega
        simp only [realBox,hh',List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp)]
        simp
      rw [hcol,hix]
      exact hmem

theorem checked_column_box {S s m e z} (b : CaseBody S s m e z) (g : Grid) (k : Fin (fixedBox m e g).length) :
    ((fixedBox m e g).get k).1 ≤ (100000:ℝ)*column b g k.val ∧
      (100000:ℝ)*column b g k.val ≤ ((fixedBox m e g).get k).2 := by
  have hi : k.val<(realBox m e g).length := by simpa [fixedBox] using k.isLt
  have h := column_box b g ⟨k.val,hi⟩
  let ab := (realBox m e g)[k.val]'hi
  have hl := Int.floor_le (ab.1*100000)
  have hr := Int.le_ceil (ab.2*100000)
  have hl' : (⌊ab.1*100000⌋:ℝ)≤(ab.1:ℝ)*100000 := by exact_mod_cast hl
  have hr' : (ab.2:ℝ)*100000 ≤ (⌈ab.2*100000⌉:ℝ) := by exact_mod_cast hr
  change (ab.1:ℝ)≤column b g k.val ∧ column b g k.val≤(ab.2:ℝ) at h
  have E : (fixedBox m e g).get k=(⌊ab.1*100000⌋,⌈ab.2*100000⌉) := by
    change (List.map _ (realBox m e g))[k.val]=_
    rw [List.getElem_map]
  rw [E]
  change (⌊ab.1*100000⌋:ℝ)≤_ ∧ _≤(⌈ab.2*100000⌉:ℝ)
  constructor <;> linarith only [h.1,h.2,hl',hr']

end AmbidextrousSofa.Radix
