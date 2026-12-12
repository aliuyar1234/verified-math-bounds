import Lean.Util.CollectAxioms
import Lean.Elab.Command
import ES7

open Lean Elab Command

#check @ES7.convex_seven_of_72
#print axioms ES7.convex_seven_of_72
#check @ES7.erdos_szekeres_seven
#print axioms ES7.erdos_szekeres_seven
#print axioms ES7.convex_seven_of_75
#print axioms ES7.convex_seven_of_111
#print axioms ES7.convex_seven_of_encoding
#print axioms ES7.encode
#print axioms ES7.no_FInput
#print axioms ES7.no_JInput
#print axioms ES7.T24.unsat

example (S : Finset (ℝ × ℝ)) (size : S.card = 72) (gp : ES7.GeneralPosition S) :
    ∃ T ⊆ S, T.card = 7 ∧ ConvexIndependent ℝ (fun x : ↥T => (x : ℝ × ℝ)) :=
  ES7.convex_seven_of_72 S size.ge gp

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``ES7.convex_seven_of_72, ``ES7.erdos_szekeres_seven,
      ``ES7.convex_seven_of_75, ``ES7.convex_seven_of_111] do
    let uses ← collectAxioms name
    unless allowed.all (uses.contains ·) && uses.all (allowed.contains ·) do
      throwError "Unexpected dependencies for {name} {uses}"
  let mut count : Nat := 0
  let mut refutations : Nat := 0
  for (name, _) in env.constants do
    let visible := (privateToUserName? name).getD name
    if (`ES7).isPrefixOf visible || (`CompileRUP).isPrefixOf visible then
      let uses ← collectAxioms name
      unless uses.all (allowed.contains ·) do
        throwError "Unexpected dependency for {name} {uses}"
      if visible == (visible.getPrefix ++ `unsat) then
        refutations := refutations + 1
        unless allowed.all (uses.contains ·) do throwError "Check dependencies for {name} {uses}"
      count := count+1
  unless refutations == 21 do throwError "Expected 21 refutations, got {refutations}"
  logInfo m!"Checked {count} project declarations, including {refutations} refutations"
