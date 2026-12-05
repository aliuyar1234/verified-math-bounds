import AmbidextrousSofa.PointTables
import AmbidextrousSofa.OtherTables
import AmbidextrousSofa.HingeTables
import AmbidextrousSofa.CoverageMask
import AmbidextrousSofa.ColumnBounds

namespace AmbidextrousSofa.Radix
open Slices Set MeasureTheory

private theorem getD_property {α} (ls : List α) (test : α → Bool) (all : ls.all test=true)
    (fallback : α) (hf : test fallback=true) (i : Nat) : test (ls.getD i fallback)=true := by
  by_cases hi : i<ls.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact List.all_eq_true.mp all _ (List.getElem_mem hi)
  · rwa [List.getD_eq_default _ _ (by omega)]

def readTwo {α} (ls : List (List α)) (fallback : α) (i j : Nat) := (ls.getD i []).getD j fallback
private theorem readTwo_property {α} (ls : List (List α)) (test : α → Bool) (all : ls.all (fun r => r.all test)=true)
    (fallback : α) (hf : test fallback=true) (i j : Nat) : test (readTwo ls fallback i j)=true :=
  getD_property _ test (getD_property ls _ all [] rfl i) fallback hf j

def firstPoint : SourcePoint := Chunk000.entries.head (by decide)
def firstOther : SourceOther := Coupling000.entries.head (by decide)
def firstHinge : SourceHinge := Hinge000.entries.head (by decide)

inductive RowRef where
  | area (row : Fin 45)
  | point (chunk pos : Nat)
  | other (chunk pos : Nat)
  | hinge (chunk pos : Nat)
deriving Inhabited

def pointAt (a b : Nat) := readTwo pointGroups firstPoint a b
def otherAt (a b : Nat) := readTwo otherGroups firstOther a b
def hingeAt (a b : Nat) := readTwo hingeGroups firstHinge a b

theorem pointAt_valid (a b : Nat) : (pointAt a b).check=true :=
  readTwo_property _ _ pointGroups_valid firstPoint (List.all_eq_true.mp Chunk000.valid _ (List.head_mem _)) a b
theorem otherAt_valid (a b : Nat) : (otherAt a b).check=true :=
  readTwo_property _ _ otherGroups_valid firstOther (List.all_eq_true.mp Coupling000.valid _ (List.head_mem _)) a b
theorem hingeAt_valid (a b : Nat) : (hingeAt a b).check=true :=
  readTwo_property _ _ hingeGroups_valid firstHinge (List.all_eq_true.mp Hinge000.valid _ (List.head_mem _)) a b

def RowRef.number : RowRef → Nat
  | .area j => (verifiedAreaIndex j).row
  | .point a b => (pointAt a b).row
  | .other a b => (otherAt a b).row
  | .hinge a b => (hingeAt a b).row

def scope (m e : Fin 8) (g : Grid) (m' e' : Fin 8) (g' : Grid) : Bool :=
  (m==m') && (e==e') && (g.level==g'.level) && (g.cells==g'.cells)

private theorem scope_eq {m e m' e' : Fin 8} {g g' : Grid} (h : scope m e g m' e' g'=true) :
    m=m' ∧ e=e' ∧ g=g' := by
  obtain ⟨⟨⟨hm,he⟩,hl⟩,hc⟩ := by simpa only [scope,Bool.and_eq_true,beq_iff_eq] using h
  refine ⟨hm,he,?_⟩
  cases g;cases g';congr

def RowRef.applies (m e : Fin 8) (g : Grid) (st : FormState) : RowRef → Bool
  | .area i => (verifiedAreaIndex i).cells==g.cells
  | .point a b => let t := pointAt a b; scope m e g t.middle t.exit t.grid
  | .other a b => let t := otherAt a b; scope m e g t.middle t.exit t.grid
  | .hinge a b =>
    let t := hingeAt a b
    let j := rosterAngle m e g t.bracket.angle
    scope m e g t.middle t.exit t.grid && decide (t.bracket.lower≤(st j).1) && decide ((st j).2≤t.bracket.upper)

theorem RowRef.holds {S s m e z} (b : CaseBody S s m e z) (compact : IsCompact S)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) (g : Grid) (st : FormState)
    (bounds : within st (apertureValues s z)) (r : RowRef) (h : r.applies m e g st=true) :
    (IntegerChecks.rows.get r.number).holds (fun i : Fin (columnCount b g) => 100000*column b g i.val) := by
  cases r with
  | area i =>
    have hc := beq_iff_eq.mp h
    obtain ⟨level,cells⟩ := g
    dsimp only at hc
    subst cells
    exact active_area_rows_hold b compact large i level
  | point a d =>
    obtain ⟨rfl,rfl,rfl⟩ := scope_eq (show scope m e g (pointAt a d).middle (pointAt a d).exit (pointAt a d).grid=true from h)
    exact (pointAt a d).realized b (pointAt_valid a d)
  | other a d =>
    obtain ⟨rfl,rfl,rfl⟩ := scope_eq (show scope m e g (otherAt a d).middle (otherAt a d).exit (otherAt a d).grid=true from h)
    exact (otherAt a d).realized b (otherAt_valid a d)
  | hinge a d =>
    obtain ⟨⟨hs,hl⟩,hr⟩ := by simpa only [applies,Bool.and_eq_true,decide_eq_true_eq] using h
    obtain ⟨rfl,rfl,rfl⟩ := scope_eq hs
    exact (hingeAt a d).realized b (state_bracket st bounds _ _ _ hl hr) (hingeAt_valid a d)

def sourceMask (refs : List RowRef) := maskOf (refs.map RowRef.number)

theorem sourceMask_sound {S s m e z} (b : CaseBody S s m e z) (compact : IsCompact S)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) (g : Grid) (st : FormState)
    (bounds : within st (apertureValues s z)) (refs : List RowRef) (he : refs.all (RowRef.applies m e g st)=true)
    (i : Nat) (bit : (sourceMask refs).testBit i=true) :
    (IntegerChecks.rows.get i).holds (fun j : Fin (columnCount b g) => 100000*column b g j.val) := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ((mem_mask _).mp bit)
  exact r.holds b compact large g st bounds (List.all_eq_true.mp he _ hr)

end AmbidextrousSofa.Radix
