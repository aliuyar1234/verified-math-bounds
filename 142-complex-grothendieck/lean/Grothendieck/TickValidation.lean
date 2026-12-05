import Grothendieck.RoundedRows
import Grothendieck.ColumnAggregation

namespace Grothendieck.Harmonic

def DigitVector.fitsTick (v : DigitVector) (n : ℕ) (t : ℤ) : Prop :=
  (t-1)*v.denominator≤v.digit n*compactGrid ∧ v.digit n*compactGrid≤(t+1)*v.denominator

instance (v : DigitVector) (n : ℕ) (t : ℤ) : Decidable (v.fitsTick n t) := by
  unfold DigitVector.fitsTick
  infer_instance

def FitsVector (v : DigitVector) (a : Array ℤ) (count : ℕ) : Prop :=
  Checks (fun k => v.fitsTick (2*k+1) (a[k]?.getD 0)) 0 count

theorem FitsVector.error {v : DigitVector} {a : Array ℤ} {count : ℕ} (h : FitsVector v a count)
    (hd : 0<v.denominator) {k : ℕ} (hk : k<count) : |v.value (2*k+1)-roundedValue a k|≤1/(compactGrid:ℚ) := by
  have hh := h ⟨k,hk⟩
  simp only [Nat.zero_add,DigitVector.fitsTick] at hh
  let t := a[k]?.getD 0
  let b := v.digit (2*k+1)
  have hl : ((t:ℚ)-1)*v.denominator≤(b:ℚ)*compactGrid := by exact_mod_cast hh.1
  have hu : (b:ℚ)*compactGrid≤((t:ℚ)+1)*v.denominator := by exact_mod_cast hh.2
  have hd' : (0:ℚ)<v.denominator := by exact_mod_cast hd
  have hg : (0:ℚ)<compactGrid := by norm_num [compactGrid]
  change |(b:ℚ)/v.denominator-(t:ℚ)/compactGrid|≤1/(compactGrid:ℚ)
  rw [abs_le]
  constructor <;> field_simp [hd',hg] <;> linarith

theorem helperFitsOfEncodings (t : RadialInput) (cs : Array ℚ) (hc : (Row.helper cs).Valid)
    (hi : (Row.helper cs).integralHelper) (a b : Array ℤ)
    (s : HelperEncoding cs false) (p : HelperEncoding cs true)
    (hs : FitsVector s.vector a 360) (hp : FitsVector p.vector b 360) :
    RowFits t (.helper cs) (.helper a b) := by
  have run (pos : Bool) (x : HelperEncoding cs pos) (table : Array ℤ) (f : FitsVector x.vector table 360)
      (k : ℕ) (hk : k<360) : |helperFactor cs pos (2*k+1)-roundedValue table k|≤1/(compactGrid:ℚ) := by
    have hd := hi.1
    have hh := f.error (by unfold HelperEncoding.vector; positivity) hk
    rwa [x.vector_value,show x.factor (2*k+1)=helperFactor cs pos (2*k+1) from x.factor_correct hc hi ⟨_,by omega⟩] at hh
  exact roundedHelper_fits t cs a b (run false s a hs) (run true p b hp)

theorem angularFitsOfEncoding (t : RadialInput) (s : Array ℤ) (c : CovNumbers) {cut : ℕ}
    (hi : 0<cut) (hcut : cut≤610) (hd : 0<c.den) (hp : 0≤c.first ∧ c.first≤1)
    (hq : 0≤c.second ∧ c.second≤1) (cols : EnergyColumns t s cut)
    (e : AngularEncoding c cut cols.words) (arr : Array ℤ) (h : FitsVector (angularVector c cut e.word) arr cut)
    (count : (Row.angular c.first c.second c.neg s).count=cut) :
    RowFits t (.angular c.first c.second c.neg s) (.angular cut (angularTail c.first) arr) := by
  have fitted := roundedAngular_fits t s c.first c.second c.neg arr (by
    intro k hk
    have hk' : k<cut := by simpa only [count] using hk
    have hg : 0<energyGrid := by decide
    have hh := h.error (by unfold angularVector; positivity) hk'
    have hv : angularRead c cut e.word (2*k+1)=angularCenter t s c.first c.second c.neg (2*k+1) := by
      rw [e.checked]
      exact angularWord_correct t s c hi hcut hd hp hq cols (by omega)
    rw [angularVector_value,hv] at hh
    exact hh)
  have he := congrArg (fun n => RoundedRow.angular n (angularTail c.first) arr) count
  exact he ▸ fitted

syntax "fit_vector " ident ident num term : command

open Lean in
macro_rules
  | `(fit_vector $name:ident $arr:ident $count:num $v:term) => do
    let mut cmds := #[]
    let mut groups := #[]
    for b in [0:(count.getNat+15)/16] do
      let g := mkIdent (name.getId.appendAfter ("_g"++toString b))
      let start := Syntax.mkNumLit (b*16).repr
      let size := Syntax.mkNumLit (min 16 (count.getNat-b*16)).repr
      cmds := cmds.push (← `(set_option maxHeartbeats 0 in
        set_option maxRecDepth 8192 in
        theorem $g : Checks (fun k => ($v).fitsTick (2*k+1) (($arr)[k]?.getD 0)) $start $size := by
          intro i
          fin_cases i <;> decide +kernel))
      groups := groups.push g
    let some last := groups.back? | Macro.throwError "expected a nonempty vector"
    let mut out ← `($last)
    for id in groups.pop.reverse do
      out ← `(Checks.append $id $out)
    let proof ← `(theorem $name : FitsVector $v $arr $count := $out)
    pure (Lean.mkNullNode (cmds.push proof))

end Grothendieck.Harmonic
