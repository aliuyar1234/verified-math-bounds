import Lean
import HypergraphTransversal

open HypergraphTransversal

example : ∀ {n : Nat} (H : Hypergraph n), (∀ e ∈ H.edges, 5 ≤ e.length) →
    ∃ T : List (Fin n), T.Nodup ∧ IsTransversal H T ∧ 1425*T.length ≤ 369*n+176*H.edges.length :=
  @transversal_ge5_elementary

example : ∀ {n : Nat} (G : SimpleGraph n), (∀ v, 5 ≤ graphDegree G v) →
    ∃ T : List (Fin n), T.Nodup ∧ IsTotalDominating G T ∧ 285*T.length ≤ 109*n :=
  @total_domination_deg5_elementary

example : Deg4BaseFive → ∀ {n : Nat} (H : Hypergraph n), (∀ e ∈ H.edges, 5 ≤ e.length) →
    ∃ T : List (Fin n), T.Nodup ∧ IsTransversal H T ∧ 92625*T.length ≤ 23373*n+11542*H.edges.length :=
  @transversal_ge5_record

example : Deg4BaseFive → ∀ {n : Nat} (G : SimpleGraph n), (∀ v, 5 ≤ graphDegree G v) →
    ∃ T : List (Fin n), T.Nodup ∧ IsTotalDominating G T ∧ 18525*T.length ≤ 6983*n :=
  @total_domination_deg5_record

example : Deg4BaseSix → ∀ {n : Nat} (H : Hypergraph n), (∀ e ∈ H.edges, 6 ≤ e.length) →
    ∃ T : List (Fin n), T.Nodup ∧ IsTransversal H T ∧ 1012662*T.length ≤ 226387*n+112325*H.edges.length :=
  @transversal_ge6_record

example : Deg4BaseSix → ∀ {n : Nat} (G : SimpleGraph n), (∀ v, 6 ≤ graphDegree G v) →
    ∃ T : List (Fin n), T.Nodup ∧ IsTotalDominating G T ∧ 168777*T.length ≤ 56452*n :=
  @total_domination_deg6_record

example : EHY2016Named → Deg4BaseFive := ehy_named_implies_deg4_base
example : EHY2016 → Deg4BaseFive := ehy2016_implies_deg4_base
example : HenningYeo2025Theorem2 → Deg4BaseSix := deg4BaseSix_of_henningYeo2025

example : 109*44 < 17*285 := elementary_improves
example : 6983*6500 < 2453*18525 := five_improves
example : 56452*2821 < 946*168777 := six_improves
example : HasTau z11 4 := z11_tau
example : HasTau z13 4 := z13_tau
example : HasTau ehy 2 := ehy_tau
example : HasTau sb 2 := sb_tau

#print axioms HypergraphTransversal.transversal_ge5_elementary
#print axioms HypergraphTransversal.total_domination_deg5_elementary
#print axioms HypergraphTransversal.transversal_ge5_record
#print axioms HypergraphTransversal.total_domination_deg5_record
#print axioms HypergraphTransversal.transversal_ge6_record
#print axioms HypergraphTransversal.total_domination_deg6_record
#print axioms HypergraphTransversal.ehy2016_implies_deg4_base
#print axioms HypergraphTransversal.deg4BaseSix_of_henningYeo2025
#print axioms HypergraphTransversal.z11_tau
#print axioms HypergraphTransversal.z13_tau
#print axioms HypergraphTransversal.ehy_tau
#print axioms HypergraphTransversal.sb_tau

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut proofs : Nat := 0
  let mut modules : NameSet := {}
  let mut dependencies : NameSet := {}
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[index.toNat]!
    unless mod.getRoot == `HypergraphTransversal do continue
    modules := modules.insert mod
    count := count + 1
    if let .axiomInfo _ := info then throwError "Unexpected declaration without a body: {name}"
    if let .thmInfo _ := info then proofs := proofs + 1
    for dep in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
        throwError "Unexpected dependency {dep} in {name} ({mod})"
      dependencies := dependencies.insert dep
  if proofs == 0 then throwError "No project theorems found"
  logInfo m!"Checked {count} declarations, including {proofs} theorems, in {modules.toList.length} modules. Dependencies: {dependencies.toList}"
