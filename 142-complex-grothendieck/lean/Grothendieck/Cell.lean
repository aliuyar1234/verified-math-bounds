import Grothendieck.Phase
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open MeasureTheory

namespace Grothendieck

namespace Cell

private def workingUnit : ℕ := 2^100
private def grid : ℕ := 2^50
private def halfTurn : ℕ := 1024
private def angles : ℕ := 2048
private def ratios : ℕ := 1024
private def piInteger : ℕ := 3982441812995697363688351113952

/-- Truncated sine and cosine on the working grid, before quadrant reduction. -/
private def taylor (x : ℕ) : ℕ → ℕ × ℤ × ℤ
  | 0 => (workingUnit,0,0)
  | k+1 =>
    let (v,c,s) := taylor x k
    let next := v*x/((k+1)*workingUnit)
    match k%4 with
    | 0 => (next,c+v,s)
    | 1 => (next,c,s+v)
    | 2 => (next,c-v,s)
    | _ => (next,c,s-v)

private def circlePoint (k : ℕ) : ℤ × ℤ :=
  let (_,c,s) := taylor (piInteger*(k%(angles/2))/angles) 100
  let (x,y) := match (k/(angles/2))%4 with
    | 0 => (c,s)
    | 1 => (-s,c)
    | 2 => (-c,-s)
    | _ => (s,-c)
  (x*grid/workingUnit, y*grid/workingUnit)

private def roundedDirection (ratio index : ℕ) : ℤ × ℤ :=
  let mirror := halfTurn ≤ index
  let k := if mirror then angles-1-index else index
  let (c,s) := circlePoint (2*k+1)
  let x : ℤ := (ratio*grid : ℕ) + ((ratios-ratio : ℕ) : ℤ)*c
  let y : ℤ := ((ratios-ratio : ℕ) : ℤ)*s
  let size := (x*x+y*y).toNat
  let root := size.sqrt
  let v : ℤ := if root*root < size then root+1 else root
  if v=0 then (grid,0) else
    let im := (y*grid).tdiv v
    ((x*grid).tdiv v, if mirror then -im else im)

noncomputable def unitPhase (z : ℂ) : ℂ := if z=0 then 1 else phase z

theorem unitPhase_norm (z : ℂ) : ‖unitPhase z‖ = 1 := by
  by_cases h : z=0 <;> simp [unitPhase,h,phase_norm_eq]

theorem unitPhase_measurable : Measurable unitPhase := Measurable.ite (measurableSet_singleton 0)
  measurable_const (by unfold phase; fun_prop)

private noncomputable def angularValue (shifts : Array ℤ) (key : ℕ × ℕ × ℕ) : ℂ :=
  let (i,j,k) := key
  if 384 ≤ i ∨ 384 ≤ j then 1 else
    let d := shifts.getD j 0
    let D := 128*d.natAbs
    let s := (2*i+1)*32768
    let ratio := (2*ratios*D+D+s)/(2*(D+s))
    let l := if d<0 then (k+halfTurn)%angles else k
    let (re,im) := roundedDirection ratio l
    let value := unitPhase ((re : ℂ) + (im : ℂ)*Complex.I)
    if d<0 then -value else value

private theorem angularValue_norm (shifts : Array ℤ) (key : ℕ × ℕ × ℕ) :
    ‖angularValue shifts key‖ = 1 := by
  rcases key with ⟨i,j,k⟩
  simp only [angularValue]
  split
  · simp
  · split <;> simp [unitPhase_norm]

private noncomputable def cellIndices (p : ℂ × ℂ) : ℕ × ℕ × ℕ :=
  let arg := Complex.arg (p.1 * star p.2)
  let angle := if arg < 0 then arg+2*Real.pi else arg
  (⌊64*‖p.1‖⌋₊, ⌊64*‖p.2‖⌋₊, ⌊angle*angles/(2*Real.pi)⌋₊ % angles)

/-- The integer radius table and the dyadic direction formula specify the physical output. -/
noncomputable def rule (shifts : Array ℤ) (p : ℂ × ℂ) : ℂ :=
  unitPhase p.2 * angularValue shifts (cellIndices p)

theorem rule_norm (shifts : Array ℤ) (p : ℂ × ℂ) : ‖rule shifts p‖ = 1 := by
  rw [rule, norm_mul, unitPhase_norm, angularValue_norm, one_mul]

theorem rule_measurable (shifts : Array ℤ) : Measurable (rule shifts) := by
  let arg (p : ℂ × ℂ) := Complex.arg (p.1 * star p.2)
  have ha : Measurable arg := by unfold arg; fun_prop
  let ang (p : ℂ × ℂ) := if arg p < 0 then arg p+2*Real.pi else arg p
  have hang : Measurable ang := Measurable.ite (measurableSet_lt ha measurable_const)
    (ha.add_const _) ha
  have hidx : Measurable (fun p => ⌊ang p*angles/(2*Real.pi)⌋₊) := by fun_prop
  have hmod := (measurable_of_countable (fun k : ℕ => k % angles)).comp hidx
  have hc : Measurable cellIndices := Measurable.prodMk (by fun_prop)
    (Measurable.prodMk (by fun_prop) hmod)
  have hv : Measurable (angularValue shifts) := measurable_of_countable _
  exact (unitPhase_measurable.comp measurable_snd).mul (hv.comp hc)

theorem rule_charge {a : Circle} {z w : ℂ} (shifts : Array ℤ) (hw : w ≠ 0) :
    rule shifts (a*z,a*w) = a*rule shifts (z,w) := by
  have ha := Circle.coe_ne_zero a
  have hunit : (a : ℂ)*star (a : ℂ) = 1 := by
    change (a : ℂ)*(starRingEnd ℂ) (a : ℂ) = 1
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, mul_inv_cancel₀ ha]
  have harg : ((a : ℂ)*z)*star ((a : ℂ)*w) = z*star w := by
    rw [star_mul]
    calc
      _ = ((a : ℂ)*star (a : ℂ))*(z*star w) := by ring
      _ = _ := by rw [hunit,one_mul]
  have hindex : cellIndices (a*z,a*w) = cellIndices (z,w) := by
    simp only [cellIndices, norm_mul, Circle.norm_coe, one_mul, harg]
  have hup : unitPhase (a*w) = a*unitPhase w := by
    simpa only [unitPhase, ite_eq_right (mul_ne_zero ha hw), ite_eq_right hw] using phase_charge a w
  simp only [rule, hindex, hup, mul_assoc]

end Cell
end Grothendieck
