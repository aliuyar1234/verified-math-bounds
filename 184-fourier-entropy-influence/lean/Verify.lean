module

import all Solution
import all Challenge
import all FEI.Activation
import all FEI.ActivationCheck
import all FEI.AuxScalar
import all FEI.Auxiliary
import all FEI.Axis
import all FEI.AxisBase
import all FEI.AxisCost
import all FEI.AxisDeriv
import all FEI.AxisPivot
import all FEI.AxisSums
import all FEI.AxisUnate
import all FEI.BiasedPivot
import all FEI.BitFlow
import all FEI.Boundary
import all FEI.BudgetBound
import all FEI.CapCheck
import all FEI.Chains
import all FEI.Code
import all FEI.Comparison
import all FEI.Conditional
import all FEI.Cube
import all FEI.Curvature
import all FEI.Data
import all FEI.Entropy
import all FEI.Envelope
import all FEI.FairPivot
import all FEI.FairProfile
import all FEI.FairScalar
import all FEI.Forest
import all FEI.GapBudget
import all FEI.GapCheck
import all FEI.GapGrid
import all FEI.GapJump
import all FEI.GapProof
import all FEI.GapTable
import all FEI.GapTail
import all FEI.Gaps
import all FEI.General
import all FEI.Headlines
import all FEI.JumpCheck
import all FEI.Ladder
import all FEI.LocalLoss
import all FEI.Majority
import all FEI.Mixed
import all FEI.Mode
import all FEI.ModeConcave
import all FEI.ModeTaylor
import all FEI.ModeUpper
import all FEI.OneLoss
import all FEI.Order
import all FEI.PairEntropy
import all FEI.PairLoss
import all FEI.Path
import all FEI.PivotCurve
import all FEI.PivotCurvePoly
import all FEI.PivotMono
import all FEI.Pivotal
import all FEI.Potential
import all FEI.Product
import all FEI.R10Base
import all FEI.Rates
import all FEI.ReadOnce
import all FEI.Regular
import all FEI.RegularPoly
import all FEI.Relabel
import all FEI.RelabelBase
import all FEI.Remainder
import all FEI.Reveal
import all FEI.RowBounds
import all FEI.SliceMass
import all FEI.SliceProof
import all FEI.Slices
import all FEI.SlopeCheck
import all FEI.SortedSelect
import all FEI.Spectrum
import all FEI.Sperner
import all FEI.Substitution
import all FEI.Threshold
import all FEI.Transport
import all FEI.Trees
public meta import Lean

open Lean Elab Command

example : FEI.Claims.weightedProduct := FEI.Results.weightedProduct
example : FEI.Claims.weightedTree := @FEI.Results.weightedTree
example : FEI.Claims.ordinaryFair := @FEI.Results.ordinaryFair
example : FEI.Claims.transfer := @FEI.Results.transfer
example : FEI.Claims.endpoints := FEI.Results.no_endpoint_constant

elab "#audit_result " decl:ident : command => do
  let deps ← collectAxioms decl.getId
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless deps.size == allowed.size && allowed.all (deps.contains ·) do
    throwError "Unexpected dependencies {deps} in {decl}"
  let sig ← Lean.ofExcept (Parser.runParserCategory (← getEnv) `command ("#check " ++ decl.getId.toString))
  elabCommand sig
  let cmd ← Lean.ofExcept (Parser.runParserCategory (← getEnv) `command ("#print axioms " ++ decl.getId.toString))
  elabCommand cmd

#audit_result FEI.Results.weightedProduct
#audit_result FEI.Results.weightedTree
#audit_result FEI.Results.ordinaryFair
#audit_result FEI.Results.correctedFair
#audit_result FEI.Results.transfer
#audit_result FEI.gap_inequality
#audit_result FEI.Threshold.profile
#audit_result FEI.Threshold.drop
#audit_result FEI.flow_loss
#audit_result FEI.general_pivot
#audit_result FEI.regular_pivot
#audit_result FEI.Results.read_once_counterexamples
#audit_result FEI.Results.weighted_counterexamples
#audit_result FEI.Results.read_two_counterexamples
#audit_result FEI.Results.no_endpoint_constant
#audit_result FEI.Results.read_once_and_or
#audit_result FEI.Results.nested_thresholds
#audit_result FEI.Results.weighted_trees_of_gate_bound
#audit_result FEI.Results.fair_of_gap_profile
#audit_result FEI.Results.transfer_with_estimates
#audit_result FEI.Results.regular_with_estimates
#audit_result FEI.gates_from_local
#audit_result FEI.pivotal_deficit
#audit_result FEI.pivotal_entropy
#audit_result FEI.fair_pivotal_drop
#audit_result FEI.extend_product
#audit_result FEI.gap_kraft
#audit_result FEI.profile_of_slices
#audit_result FEI.disjoint_composition
#audit_result FEI.pair_entropy
#audit_result FEI.general_row
#audit_result FEI.auxiliary_row
#audit_result FEI.regular_row
#audit_result FEI.fair_constant_bounds

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (decl, _) in env.constants.toList do
    if (`FEI).isPrefixOf (privateToUserName decl) then
      count := count + 1
      for dep in ← collectAxioms decl do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "Unexpected dependency {dep} in {decl}"
  logInfo m!"Audited {count} FEI declarations"
