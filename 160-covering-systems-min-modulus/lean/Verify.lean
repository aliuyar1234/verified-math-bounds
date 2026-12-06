import Lean.Util.CollectAxioms
import Lean.Elab.Command
import CoveringSystems

open Lean Elab Command

#check @CoveringSystems.erdos_minimum_modulus_le_13224
#print axioms CoveringSystems.erdos_minimum_modulus_le_13224

example :
    ∀ (S : List (Nat × Int)),
      (∀ p ∈ S, 1 < p.1) →
      (S.map Prod.fst).Nodup →
      (∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ (n - p.2)) →
      ∃ p ∈ S, p.1 ≤ 13224 :=
  @CoveringSystems.erdos_minimum_modulus_le_13224

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let visible := (privateToUserName? name).getD name
    if (`CoveringSystems).isPrefixOf visible then
      let uses ← collectAxioms name
      unless uses.all (allowed.contains ·) do
        throwError "Unexpected dependency for {name}: {uses}"
      count := count + 1
  logInfo m!"Checked {count} declarations in CoveringSystems"
