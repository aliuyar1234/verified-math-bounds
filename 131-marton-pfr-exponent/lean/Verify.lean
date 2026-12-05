import MartonPFR
import Lean.Util.CollectAxioms

namespace MartonPFR.Certificate

theorem retained_positive_row_count :
    ([
      Outer.weights.size - 1, Genboot.weights.size - 1, Branch4.weights.size - 1, Branch5.weights.size - 1,
      Branch6.weights.size - 1, Branch7.weights.size - 1, Branch8.weights.size - 1, Branch9.weights.size - 1,
      Branch10.weights.size - 1, Branch11.weights.size - 1, Branch12.weights.size - 1, Branch13.weights.size - 1,
      Branch14.weights.size - 1, Branch15.weights.size - 1, Branch16.weights.size - 1, Branch17.weights.size - 1,
      Branch18.weights.size - 1, Branch19.weights.size - 1, Branch20.weights.size - 1, Branch21.weights.size - 1,
      Branch22.weights.size - 1, Branch23.weights.size - 1, Branch24.weights.size - 1, Branch25.weights.size - 1,
      Branch26.weights.size - 1, Branch27.weights.size - 1, Branch28.weights.size - 1, Branch29.weights.size - 1,
      Branch30.weights.size - 1, Branch31.weights.size - 1, Branch32.weights.size - 1, Branch33.weights.size - 1,
      Branch34.weights.size - 1, Branch35.weights.size - 1, Branch36.weights.size - 1, Branch37.weights.size - 1,
      Branch38.weights.size - 1, Branch39.weights.size - 1, Branch40.weights.size - 1, Branch41.weights.size - 1,
      Branch42.weights.size - 1, Branch43.weights.size - 1, Branch44.weights.size - 1, Branch45.weights.size - 1,
      Branch46.weights.size - 1, Gen.weights.size - 1, Kl.weights.size - 1, Klbranch4.weights.size - 1,
      Klbranch5.weights.size - 1, Klbranch6.weights.size - 1, Klbranch7.weights.size - 1, Klbranch8.weights.size - 1,
      Klbranch9.weights.size - 1, Klbranch10.weights.size - 1, Klbranch11.weights.size - 1, Klbranch12.weights.size - 1,
      Klbranch13.weights.size - 1, Klbranch14.weights.size - 1, Klbranch15.weights.size - 1, Klbranch16.weights.size - 1,
      Klbranch17.weights.size - 1, Klbranch18.weights.size - 1, Klbranch19.weights.size - 1, Klbranch20.weights.size - 1,
      Klbranch21.weights.size - 1, Klbranch22.weights.size - 1, Klbranch23.weights.size - 1, Klbranch24.weights.size - 1,
      Klbranch25.weights.size - 1, Klbranch26.weights.size - 1, Klbranch27.weights.size - 1, Klbranch28.weights.size - 1,
      Klbranch29.weights.size - 1, Klbranch30.weights.size - 1, Klbranch31.weights.size - 1, Klbranch32.weights.size - 1,
      Klbranch33.weights.size - 1, Klbranch34.weights.size - 1, Klbranch35.weights.size - 1, Klbranch36.weights.size - 1,
      Klbranch37.weights.size - 1, Klbranch38.weights.size - 1, Klbranch39.weights.size - 1, Klbranch40.weights.size - 1,
      Klbranch41.weights.size - 1, Klbranch42.weights.size - 1, Klbranch43.weights.size - 1, Klbranch44.weights.size - 1,
      Klbranch45.weights.size - 1, Klbranch46.weights.size - 1, Klbranch48.weights.size - 1, Klbranch49.weights.size - 1,
      Klbranch50.weights.size - 1, Klbranch51.weights.size - 1, Klbranch52.weights.size - 1, Klbranch53.weights.size - 1,
      Klbranch54.weights.size - 1, Klbranch55.weights.size - 1, Klbranch57.weights.size - 1, Klbranch58.weights.size - 1,
      Klbranch60.weights.size - 1, Klbranch61.weights.size - 1, Klbranch62.weights.size - 1, Klbranch63.weights.size - 1,
      Klstep0.weights.size - 1, Klstep1.weights.size - 1, Klstep2.weights.size - 1, Klstep3.weights.size - 1,
      Klstep4.weights.size - 1, Klstep5.weights.size - 1, Klstep6.weights.size - 1, Klstep7.weights.size - 1,
      Klstep8.weights.size - 1, Klstep9.weights.size - 1, Klstep10.weights.size - 1, Klstep11.weights.size - 1,
      Klstep12.weights.size - 1, Klstep13.weights.size - 1, Klstep14.weights.size - 1, Klstep15.weights.size - 1,
      Klstep16.weights.size - 1, Klstep17.weights.size - 1, Klstep18.weights.size - 1, Klstep19.weights.size - 1,
      Klstep20.weights.size - 1, Klstep21.weights.size - 1, Klstep22.weights.size - 1, Klstep23.weights.size - 1,
      Klstep24.weights.size - 1, Klstep25.weights.size - 1, Klstep26.weights.size - 1, Klstep27.weights.size - 1,
      Klstep28.weights.size - 1
    ] : List Nat).sum = 43741 := by decide +kernel

end MartonPFR.Certificate

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mainResults := #[``MartonPFR.marton_kl_below_four, ``MartonPFR.marton_covering_below_five,
    ``MartonPFR.marton_kl_step9, ``MartonPFR.Certificate.R5KL.milestone_lt_four,
    ``MartonPFR.r5_general_bound, ``MartonPFR.marton_covering_strict_exponent,
    ``MartonPFR.Certificate.R5KL.kl_of_bootstraps, ``MartonPFR.Certificate.R5KL.covering_of_bootstraps,
    ``MartonPFR.sharper_kl, ``MartonPFR.sharper_covering, ``MartonPFR.Admissible.sharper_pair,
    ``MartonPFR.initial_kl, ``MartonPFR.initial_covering,
    ``MartonPFR.Admissible.initial_pair, ``MartonPFR.Admissible.initial_cyclic,
    ``MartonPFR.BinaryRows.CodeWitness.sound, ``MartonPFR.admissible_cyclic_symmetrization,
    ``MartonPFR.kl_cyclic_symmetrization, ``MartonPFR.admissible_ensemble_transfer, ``MartonPFR.ensemble_kl_transfer,
    ``MartonPFR.one_law_kl_transfer, ``MartonPFR.minimumCost_chainPower,
    ``MartonPFR.admissible_chainCost, ``MartonPFR.minimumCost_chainCost,
    ``MartonPFR.BinaryRows.ConditioningWitness.kl, ``MartonPFR.zeroDistance_structure, ``MartonPFR.BinaryRows.RowWitness.sound,
    ``MartonPFR.admissible_klPenalty, ``MartonPFR.klProjection_independent,
    ``MartonPFR.bootstrap_scale, ``MartonPFR.covering_below_five_of_kl,
    ``MartonPFR.optimum_independent, ``MartonPFR.klPenalty_subgroup,
    ``MartonPFR.klPenalty_conditioning, ``MartonPFR.formEntropy_submodular,
    ``MartonPFR.covering_of_kl_subgroup_bound,
    ``MartonPFR.kl_subgroup_projection, ``MartonPFR.klProjection_subgroup,
    ``MartonPFR.entropy_chain, ``MartonPFR.entropy_submodular,
    ``MartonPFR.ruzsa_triangle, ``MartonPFR.fibring, ``MartonPFR.klSum_mixture_le,
    ``MartonPFR.Certificate.sound, ``MartonPFR.Certificate.Klstep28.terminal_bound,
    ``MartonPFR.Certificate.Klstep28.optimum_of_remaining_rows,
    ``MartonPFR.Certificate.Klstep28.covering_of_remaining_rows,
    ``MartonPFR.Certificate.Klstep28.remainingRows_card, ``MartonPFR.Certificate.Klstep28.linkedRow_nonnegative,
    ``MartonPFR.BinaryRows.BridgeWitness.kl, ``MartonPFR.sharedCopies_flip,
    ``MartonPFR.cyclic_comparison_on_fibres, ``MartonPFR.BinaryRows.FlagWitness.kl,
    ``MartonPFR.klExponent_lt_four, ``MartonPFR.coveringExponent_lt_five]
  let mut count := 0
  let mut transposeCount := 0
  let mut klStages := 0
  let mut innerStages := 0
  let mut pairStages := 0
  let mut resolved := 0
  let mut geometry := 0
  let mut hits := 0
  let mut declarations := 0
  for (name, _) in (← getEnv).constants.toList do
    if (`MartonPFR).isPrefixOf (privateToUserName name) then
      declarations := declarations + 1
      let deps ← collectAxioms name
      unless deps.all allowed.contains do
        throwError "Unexpected dependency for {name}: {deps}"
      if mainResults.contains name then
        hits := hits + 1
        logInfo m!"{name}  {deps}"
      if (`MartonPFR.Certificate).isPrefixOf name && (match name with | .str _ "balanced" => true | _ => false) then
        count := count + 1
      if (`MartonPFR.Certificate).isPrefixOf name && (match name with | .str _ "rowsChecked" => true | _ => false) then
        transposeCount := transposeCount + 1
      if (`MartonPFR.Certificate).isPrefixOf name && (match name with | .str _ "applyStage" => true | _ => false) then
        klStages := klStages + 1
      if (`MartonPFR.Certificate).isPrefixOf name && (match name with | .str _ "innerChecked" => true | _ => false) then
        innerStages := innerStages + 1
      if (`MartonPFR.Certificate).isPrefixOf name && (match name with | .str _ "ordinaryChecked" => true | _ => false) then
        pairStages := pairStages + 1
      if (`MartonPFR.Certificate.R5Common).isPrefixOf name && (match name with
        | .str _ s => (s.startsWith "commonRow" && (s.drop 9).toString.toNat?.isSome) ||
            (s.startsWith "specialRow" && (s.drop 10).toString.toNat?.isSome)
        | _ => false) then
        resolved := resolved + 1
      if (`MartonPFR.BinaryRows.Equivalences).isPrefixOf name && (match name with | .str _ s => s.startsWith "checked" | _ => false) then
        geometry := geometry + 1
  unless transposeCount == 133 do throwError "Expected 133 sparse matrix transposes, found {transposeCount}"
  unless klStages == 30 do throwError "Expected 30 KL stage applications, found {klStages}"
  unless innerStages == 100 do throwError "Expected 100 cyclic branch matrices, found {innerStages}"
  unless pairStages == 3 do throwError "Expected 3 pair matrices, found {pairStages}"
  unless resolved == 4395 do throwError "Expected 4395 specialized signed rows, found {resolved}"
  logInfo m!"Checked {resolved} specialized cyclic diagram rows."
  unless geometry == 4348 do throwError "Expected 4348 geometric witnesses, found {geometry}"
  unless hits == mainResults.size do throwError "Missing one or more requested declarations"
  logInfo m!"Checked dependencies of {declarations} declarations in the MartonPFR namespace."
  logInfo m!"Checked {geometry} coordinate and basis witnesses."
  unless count == 133 do throwError "Expected 133 checked certificates, found {count}"
  logInfo m!"Checked {count} certificate matrices."

open Convexity MartonPFR
open scoped Pointwise

example {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G] :
    KLSubgroupBound G klExponent := @marton_kl_below_four G _ _ _

example (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty) :
    ∃ (H : AddSubgroup (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧ A ⊆ T + points H ∧
        (T.card : ℝ) ≤ 2 * (((A + A).card : ℝ) / A.card) ^ coveringExponent :=
  marton_covering_below_five n A hA

example (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty) :
    coveringExponent < 5 ∧ ∃ (H : AddSubgroup (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧ A ⊆ T + points H ∧
        (T.card : ℝ) ≤ 2 * (((A + A).card : ℝ) / A.card) ^ coveringExponent :=
  marton_covering_strict_exponent n A hA

#check @MartonPFR.marton_kl_below_four
#check @MartonPFR.marton_covering_below_five
#check @MartonPFR.marton_covering_strict_exponent
#print axioms MartonPFR.marton_kl_below_four
#print axioms MartonPFR.marton_covering_below_five
#print axioms MartonPFR.marton_covering_strict_exponent
