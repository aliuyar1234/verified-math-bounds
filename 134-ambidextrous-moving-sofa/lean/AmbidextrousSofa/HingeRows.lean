import AmbidextrousSofa.Apertures
import AmbidextrousSofa.AffineRows
import AmbidextrousSofa.PointRows

namespace AmbidextrousSofa.Radix
open Set MeasureTheory Slices Ordered Schedule

def cellLo (g : Grid) (i : Nat) : ℚ := (i:ℚ)/g.cells
def cellHi (g : Grid) (i : Nat) : ℚ := ((i:ℚ)+1)/g.cells
def hingeQ (l r a : ℚ) : ℚ := if a≤l then (l+r)/2-a else if r≤a then 0 else (r-a)^2/(2*(r-l))
def fixed (x : Int) : ℚ := (x:ℚ)/100000

@[simp] theorem eval_cellLo (g : Grid) (i : Nat) : (cellLo g i:ℝ)=gridLeft g.cells i := by simp [cellLo,gridLeft]
@[simp] theorem eval_cellHi (g : Grid) (i : Nat) : (cellHi g i:ℝ)=gridRight g.cells i := by simp [cellHi,gridRight]
theorem cast_hinge {l r : ℚ} (h : l<r) (a : ℚ) :
    (hingeQ l r a:ℝ)=hingeMean l r a := by
  rw [hingeMean_exact (by exact_mod_cast h)]
  by_cases ha : a≤l
  · have hh : (a:ℝ)≤l := by exact_mod_cast ha
    simp [hingeQ,ha,hh]
  · have hh : ¬(a:ℝ)≤l := by exact_mod_cast ha
    by_cases hr : r≤a
    · have h' : (r:ℝ)≤a := by exact_mod_cast hr
      simp [hingeQ,ha,hh,hr,h']
    · have h' : ¬(r:ℝ)≤a := by exact_mod_cast hr
      simp [hingeQ,ha,hh,hr,h']

def apexExpr (m e : Fin 8) (g : Grid) (j : Nat) : Affine :=
  let k := firstAngle (rosterAngle m e g j)
  let c := co k
  let s := si k
  (((Affine.cn (c^2)).plus ((Affine.var 0).mult (s-c))).plus
    ((Affine.var (supportIndex g j false)).mult s)).sub ((Affine.var (supportIndex g j true)).mult c)

theorem apexExpr_val {S s m e z} (b : CaseBody S s m e z) (g : Grid) {j : Nat} (hj : j<(meshAngles g m e).length) :
    (apexExpr m e g j).val (column b g)=aperture s z (rosterAngle m e g j) := by
  simp only [apexExpr,Affine.eval_sub,Affine.eval_plus,Affine.eval_cn,Affine.eval_mult,Affine.eval_var,
    Rat.cast_sub,Rat.cast_pow,column_zero,column_support b g hj,aperture,rosterAngle]

def armExpr (m e : Fin 8) (g : Grid) (j i : Nat) (right : Bool) : Affine :=
  let k := firstAngle (rosterAngle m e g j)
  let c := if right then si k else co k
  let sn := if right then co k else si k
  let mid := if right then 1-cellMid g.cells i else cellMid g.cells i
  (((Affine.var 0).mult (1-1/c)).sub ((Affine.var (supportIndex g j right)).mult (1/c))).plus (.cn (sn/c*mid))

inductive HingeKind where | lower | upper | cell (i : Nat)
structure Bracket where
  angle : Nat
  lower : Int
  upper : Int

def Bracket.contains (p : Bracket) (s : Set Plane) (z : ℝ) (m e : Fin 8) (g : Grid) :=
  aperture s z (rosterAngle m e g p.angle) ∈ Icc ((fixed p.lower:ℚ):ℝ) ((fixed p.upper:ℚ):ℝ)

def Bracket.rule (p : Bracket) (kind : HingeKind) (m e : Fin 8) (g : Grid) : Affine :=
  let A := fixed p.lower
  let B := fixed p.upper
  let a := apexExpr m e g p.angle
  match kind with
  | .lower => (Affine.cn A).sub a
  | .upper => a.sub (.cn B)
  | .cell i =>
    let k := firstAngle (rosterAngle m e g p.angle)
    let c := co k
    let sn := si k
    let l := cellLo g i
    let r := cellHi g i
    let left := armExpr m e g p.angle i false
    let right := armExpr m e g p.angle i true
    let y := Affine.var (deficitIndex g i (!(decide (48≤rosterAngle m e g p.angle))))
    if r≤A then left.sub y else if B≤l then right.sub y else
      let h := hingeQ l r A
      let beta := (hingeQ l r B-h)/(B-A)
      (left.sub (((Affine.cn h).plus ((a.sub (.cn A)).mult beta)).mult (1/(sn*c)))).sub y

theorem arm_val {S s m e z} (b : CaseBody S s m e z) (g : Grid) (j i : Nat) (right : Bool) :
    let k := firstAngle (rosterAngle m e g j)
    let c : ℝ := if right then si k else co k
    let sn : ℝ := if right then co k else si k
    let mid : ℝ := (cellMid g.cells i:ℝ)
    let P := column b g (supportIndex g j right)
    (armExpr m e g j i right).val (column b g)=sn/c*(if right then 1-mid else mid)-(P/c+z*(1/c-1)) := by
  cases right <;> simp only [armExpr,Bool.false_eq_true,ite_false,ite_true,Affine.eval_plus,Affine.eval_sub,
    Affine.eval_mult,Affine.eval_var,Affine.eval_cn,column_zero,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_sub] <;>ring

theorem bracket_real {S s m e z} (b : CaseBody S s m e z) (g : Grid) (p : Bracket) (kind : HingeKind)
    (angle : p.angle<(meshAngles g m e).length) (hAB : p.lower<p.upper) (box : p.contains s z m e g)
    (cell : ∀ i,kind=.cell i → i<g.cells) : ((p.rule kind m e g).val (column b g))≤0 := by
  let a := rosterAngle m e g p.angle
  let k := firstAngle a
  let A := fixed p.lower
  let B := fixed p.upper
  have ha : aperture s z a ∈ Icc (A:ℝ) (B:ℝ) := box
  cases kind with
  | lower =>
    simp only [Bracket.rule,Affine.eval_sub,Affine.eval_cn,apexExpr_val b g angle,sub_nonpos]
    exact ha.1
  | upper =>
    simp only [Bracket.rule,Affine.eval_sub,Affine.eval_cn,apexExpr_val b g angle,sub_nonpos]
    exact ha.2
  | cell i =>
    have hi := cell i rfl
    obtain ⟨hl,hr,hu⟩ := grid_bounds hi
    have hc : 0<(co k:ℝ) := by exact_mod_cast (table k).1
    have hs : 0<(si k:ℝ) := by exact_mod_cast (table k).2.2.1
    have unit : (co k:ℝ)^2+(si k:ℝ)^2=1 := by exact_mod_cast (table k).2.2.2.1
    have order : (A:ℝ)<(B:ℝ) := by dsimp [A,B,fixed];push_cast;exact div_lt_div_of_pos_right (by exact_mod_cast hAB) (by norm_num)
    have hsum : (si k:ℝ)/co k+(co k:ℝ)/si k=1/((si k:ℝ)*co k) := by field_simp;linarith only [unit]
    have hm := column_inner_mean b g hi angle
    have hb := column_aperture b g angle
    let mid := (gridLeft g.cells i+gridRight g.cells i)/2
    let y := column b g (deficitIndex g i (!(decide (48≤a))))
    let Lb := column b g (supportIndex g p.angle false)/(co k:ℝ)+z*(1/(co k:ℝ)-1)
    let Rb := column b g (supportIndex g p.angle true)/(si k:ℝ)+z*(1/(si k:ℝ)-1)
    have hb' : apex ((si k:ℝ)/co k) ((co k:ℝ)/si k) Lb Rb=aperture s z a := hb
    have rows := tent_bracket_rows (b:=Lb) (c:=Rb) (add_pos (div_pos hs hc) (div_pos hc hs)) hr order (hb' ▸ ha) y hm
    rw [hb'] at rows
    let L := (armExpr m e g p.angle i false).val (column b g)
    let R := (armExpr m e g p.angle i true).val (column b g)
    have EL := arm_val b g p.angle i false
    have ER := arm_val b g p.angle i true
    dsimp only [Bool.false_eq_true,ite_false,ite_true] at EL ER
    rw [cast_mid] at EL ER
    have hy : (cellLo g i)<cellHi g i := by
      have hh : ((cellLo g i:ℚ):ℝ)<(cellHi g i:ℝ) := by simpa only [eval_cellLo,eval_cellHi] using hr
      exact_mod_cast hh
    unfold Bracket.rule
    dsimp only
    split_ifs with h₁ h₂
    · simp only [Affine.eval_sub,Affine.eval_var,sub_nonpos,EL]
      apply rows.1
      have ht := (Rat.cast_le (K:=ℝ)).mpr h₁
      simpa only [eval_cellHi] using ht
    · simp only [Affine.eval_sub,Affine.eval_var,sub_nonpos,ER]
      apply rows.2.1
      have ht := (Rat.cast_le (K:=ℝ)).mpr h₂
      simpa only [eval_cellLo] using ht
    · simp only [Affine.eval_sub,Affine.eval_var,Affine.eval_cn,Affine.eval_mult,Affine.eval_plus,
        Rat.cast_one,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,EL,cast_hinge hy,eval_cellLo,eval_cellHi,apexExpr_val b g angle,sub_nonpos]
      rw [hsum] at rows
      exact rows.2.2

end AmbidextrousSofa.Radix
