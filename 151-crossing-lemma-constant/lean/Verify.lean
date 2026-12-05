import CrossingLemma
import Lean.Elab.Command

#print axioms CrossingLemma.cr_ge_inv_26_99_at_734
#print axioms CrossingLemma.cr_ge_inv_26_98_at_7369
#print axioms CrossingLemma.cr_ge_inv_26_96_at_757
#print axioms CrossingLemma.cr_ge_inv_26_584_at_20
#print axioms CrossingLemma.cr_ge_inv_26_432_at_78
#print axioms CrossingLemma.cr_ge_inv_26_4212_at_309
#print axioms CrossingLemma.cr_ge_inv_26_4199_at_463
#print axioms CrossingLemma.cr_ge_inv_26_41971_at_772
#print axioms CrossingLemma.cr_ge_inv_26_908_at_18
#print axioms CrossingLemma.cr_ge_inv_26_692_at_71
#print axioms CrossingLemma.cr_ge_inv_26_575_at_194
#print axioms CrossingLemma.prtt_conjecture_5_7
#print axioms CrossingLemma.four_plane_deduction
#print axioms CrossingLemma.simple_5_planar_160_23
#print axioms CrossingLemma.simple_5_planar_440_63
#print axioms CrossingLemma.weighted_5_plane_4613_16
#print axioms CrossingLemma.Disk.finite_disk_signature
#print axioms CrossingLemma.bounded_power_sound
#print axioms CrossingLemma.six_marked_replay
#print axioms CrossingLemma.vertex_integrality
#print axioms CrossingLemma.ordering_amplifier
#print axioms CrossingLemma.convex_partner_comparison
#print axioms CrossingLemma.sampled_weight_closed
#print axioms CrossingLemma.FivePlane.coarse_optimal
#print axioms CrossingLemma.FivePlane.refined_optimal

#print axioms CrossingLemma.DrawingSemantics.marked
#print axioms CrossingLemma.sparse_input
#print axioms CrossingLemma.gain_lattice_bound
#print axioms CrossingLemma.latticeLedger
#print axioms CrossingLemma.Disk.port_occurrences
#print axioms CrossingLemma.Hexagon.auxiliary_hexagon_insertion

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[index.toNat]!
    unless modName.getRoot == `CrossingLemma do continue
    count := count + 1
    if let .axiomInfo _ := info then
      throwError "Project module {modName} introduced an assumption in {name}"
  if count == 0 then throwError "No project declarations found"
  logInfo m!"Checked {count} project declarations. No project-defined logical axioms."
