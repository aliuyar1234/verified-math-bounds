module

public import Lean

/-! Compact syntax for lists of signed integer literals. All relations
between the proposed rows are subsequently checked by reduction. -/
namespace Track175.Interval.Grid
open Lean Elab Term Meta

elab "integers% " s:str : term => do
  let mut vs := #[]
  for a in s.getString.splitOn " " do
    let some v := a.toInt? | throwError "expected an integer"
    vs := vs.push (toExpr v)
  mkListLit (mkConst ``Int) vs.toList

end Track175.Interval.Grid
