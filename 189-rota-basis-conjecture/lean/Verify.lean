import Rota.RankFive
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Rota.Certificates.Repeat
import Rota.Certificates.GirthFour4
import Rota.Certificates.GirthFour5
import Rota.Certificates.Cyclic
import Rota.Certificates.ScheduleChoice
import Rota.Certificates.Residual231
import Rota.Certificates.Residual227
import Rota.Certificates.Residual261
import Rota.Certificates.Linked
import Rota.Certificates.Residual133
import Rota.Certificates.IsolatedThree
import Rota.Certificates.IsolatedFour
import Rota.Certificates.Residual164
import Rota.Certificates.Residual127
import Rota.Certificates.Residual140
import Rota.Certificates.TwoDefects
import Rota.Certificates.Residual137
import Rota.Certificates.Residual134
import Rota.Certificates.ScheduleExistence
import Rota.Certificates.RepairThree
import Rota.Certificates.RepairFive
import Rota.Certificates.RepairFour

open Lean Elab Command
open Rota

#check @Ends.rank_four_schedule
#print axioms Rota.Ends.rank_four_schedule
#check @Ends.choose_order
#print axioms Rota.Ends.choose_order
#check @Ends.contribution
#print axioms Rota.Ends.contribution
#check @Ends.layout
#print axioms Rota.Ends.layout
#check @Ends.point_case
#print axioms Rota.Ends.point_case
#check @Ends.hyper_case
#print axioms Rota.Ends.hyper_case
#check @Ends.end_split_of_completion
#print axioms Rota.Ends.end_split_of_completion
#check @Reduction.end_split
#print axioms Rota.Reduction.end_split
#check @rank_five
#print axioms Rota.rank_five
#check @rank_five_reduction
#print axioms Rota.rank_five_reduction
#check @rank_five_sparse
#print axioms Rota.rank_five_sparse
#check @rank_five_common
#print axioms Rota.rank_five_common
#check @rank_three
#print axioms Rota.rank_three
#check @Nine.three_planes
#print axioms Rota.Nine.three_planes
#check @RankFn.partition
#print axioms Rota.RankFn.partition
#check @RankFn.normalized
#print axioms Rota.RankFn.normalized
#check @normalize_row
#print axioms Rota.normalize_row
#check @Prefix.common_prefix
#print axioms Rota.Prefix.common_prefix
#check @Initial.second
#print axioms Rota.Initial.second
#check @common_three_of_completion
#print axioms Rota.common_three_of_completion
#check @Reduction.rank_five_of_steps
#print axioms Rota.Reduction.rank_five_of_steps
#check @Reduction.initialization
#print axioms Rota.Reduction.initialization
#check @Reduction.two_defects
#print axioms Rota.Reduction.two_defects
#check @Reduction.parallel_pair
#print axioms Rota.Reduction.parallel_pair
#check @Reduction.repair_five
#print axioms Rota.Reduction.repair_five
#check @Reduction.sparse_near
#print axioms Rota.Reduction.sparse_near
#check @Reduction.last_of_repair
#print axioms Rota.Reduction.last_of_repair
#check @Reduction.rank_five_of_three_steps
#print axioms Rota.Reduction.rank_five_of_three_steps
#check @Fifteen.Repair.repair_three
#print axioms Rota.Fifteen.Repair.repair_three
#check @Fifteen.Repair.repair_four
#print axioms Rota.Fifteen.Repair.repair_four
#check @Reduction.middle_repair
#print axioms Rota.Reduction.middle_repair
#check @Reduction.last_column
#print axioms Rota.Reduction.last_column
#check @Reduction.sparse_square
#print axioms Rota.Reduction.sparse_square
#check @Reduction.rank_five_of_two_steps
#print axioms Rota.Reduction.rank_five_of_two_steps
#check @Residual.Mix.normalize_both
#print axioms Rota.Residual.Mix.normalize_both
#check @Residual.Mix.minimize
#print axioms Rota.Residual.Mix.minimize
#check @Residual.Mix.finish
#print axioms Rota.Residual.Mix.finish
#check @Residual.finite_completion
#print axioms Rota.Residual.finite_completion
#check @rank_five_common_three
#print axioms Rota.rank_five_common_three
#check @Reduction.rank_five_of_end_split
#print axioms Rota.Reduction.rank_five_of_end_split
#print axioms Rota.Resolution.resolve
#print axioms Rota.Certificates.RepairFour.refuted

example {α : Type*} (M : Matroid α) (A : Fin 5 → Set α)
    (hr : M.eRank = 5) (ha : ∀ i, M.IsBase (A i)) (hs : NoSharedTriple M A) :
    ∃ b : Fin 5 → Fin 5 → α, (∀ i, Set.BijOn (b i) Set.univ (A i)) ∧
      ∀ j, M.IsBase (Set.range fun i => b i j) :=
  rank_five_sparse hr A ha hs

example : Reduction.LastColumn := Reduction.last_column
example {M : Reduction.Board} (h : Reduction.Input M) (hs : Reduction.Sparse M) :
    ∃ p, Solves M p := Reduction.sparse_square h hs
example (mix : Residual.FiniteCompletion) (ends : Reduction.EndSplit) (α : Type*) :
    Square 5 α := Reduction.rank_five_of_two_steps mix ends α

example : Residual.FiniteCompletion := Residual.finite_completion
example (ends : Reduction.EndSplit) (α : Type*) : Square 5 α :=
  Reduction.rank_five_of_end_split ends α

example : Reduction.EndSplit := Reduction.end_split
example (α : Type*) : Rota.Square 5 α := Rota.rank_five α
example {α : Type*} (M : Matroid α) (hr : M.eRank = 5)
    (A : Fin 5 → Set α) (ha : ∀ i, M.IsBase (A i)) :
    ∃ b : Fin 5 → Fin 5 → α, (∀ i, Set.BijOn (b i) Set.univ (A i)) ∧
      ∀ j, M.IsBase (Set.range fun i => b i j) :=
  Rota.rank_five α M hr A ha

example : Reduction.Initialize := Reduction.initialization
example : Reduction.TwoDefects := Reduction.two_defects
example {M : Reduction.Board} (h : Reduction.Input M) (hs : Reduction.Sparse M) :
    ∃ p, Reduction.Stage M p 4 ∧ Reduction.Quality M p 3 := Reduction.sparse_near h hs
example (mix : Residual.FiniteCompletion) (ends : Reduction.EndSplit)
    (repair : Reduction.MiddleRepair) (α : Type*) : Square 5 α :=
  Reduction.rank_five_of_three_steps mix ends repair α

example : (∀ α : Type, Square 5 α) ↔ OccurrenceProblem 5 := rank_five_reduction

example {α : Type*} (M : Matroid α) (H : Set α) (A : Fin 5 → Set α)
    (hr : M.eRank = 5) (ha : ∀ i, M.IsBase (A i))
    (hH : M.eRk H = 2 ∨ M.eRk H = 3) (sat : ∀ i, M.IsBasis (A i ∩ H) H) :
    ∃ b : Fin 5 → Fin 5 → α, (∀ i, Set.BijOn (b i) Set.univ (A i)) ∧
      ∀ j, M.IsBase (Set.range fun i => b i j) :=
  rank_five_common hr A ha hH sat

example (α : Type*) : Square 3 α := rank_three α

example (v : Nat → Prop) : ¬ Certificates.RankThree.Inputs v := Certificates.RankThree.refuted v
example (v : Nat → Prop) : ¬ Certificates.Repeat.Inputs v := Certificates.Repeat.refuted v
example (v : Nat → Prop) : ¬ Certificates.GirthFour4.Inputs v := Certificates.GirthFour4.refuted v
example (v : Nat → Prop) : ¬ Certificates.ThreePlanes.Inputs v := Certificates.ThreePlanes.refuted v
example (v : Nat → Prop) : ¬ Certificates.GirthFour5.Inputs v := Certificates.GirthFour5.refuted v
example (v : Nat → Prop) : ¬ Certificates.Cyclic.Inputs v := Certificates.Cyclic.refuted v
example (v : Nat → Prop) : ¬ Certificates.ScheduleChoice.Inputs v := Certificates.ScheduleChoice.refuted v
example (v : Nat → Prop) : ¬ Certificates.Residual231.Inputs v := Certificates.Residual231.refuted v
example (v : Nat → Prop) : ¬ Certificates.Residual227.Inputs v := Certificates.Residual227.refuted v
example (v : Nat → Prop) : ¬ Certificates.Residual261.Inputs v := Certificates.Residual261.refuted v
example (v : Nat → Prop) : ¬ Certificates.Linked.Inputs v := Certificates.Linked.refuted v
example (v : Nat → Prop) : ¬ Certificates.Residual133.Inputs v := Certificates.Residual133.refuted v
example (v : Nat → Prop) : ¬ Certificates.IsolatedThree.Inputs v := Certificates.IsolatedThree.refuted v
example (v : Nat → Prop) : ¬ Certificates.IsolatedFour.Inputs v := Certificates.IsolatedFour.refuted v
example (v : Nat → Prop) : ¬ Certificates.Residual164.Inputs v := Certificates.Residual164.refuted v
example (v : Nat → Prop) : ¬ Certificates.Residual127.Inputs v := Certificates.Residual127.refuted v
example (v : Nat → Prop) : ¬ Certificates.Residual140.Inputs v := Certificates.Residual140.refuted v
example (v : Nat → Prop) : ¬ Certificates.TwoDefects.Inputs v := Certificates.TwoDefects.refuted v
example (v : Nat → Prop) : ¬ Certificates.Residual137.Inputs v := Certificates.Residual137.refuted v
example (v : Nat → Prop) : ¬ Certificates.Residual134.Inputs v := Certificates.Residual134.refuted v
example (v : Nat → Prop) : ¬ Certificates.ScheduleExistence.Inputs v := Certificates.ScheduleExistence.refuted v
example (v : Nat → Prop) : ¬ Certificates.RepairThree.Inputs v := Certificates.RepairThree.refuted v
example (v : Nat → Prop) : ¬ Certificates.RepairFive.Inputs v := Certificates.RepairFive.refuted v
example (v : Nat → Prop) : ¬ Certificates.RepairFour.Inputs v := Certificates.RepairFour.refuted v

example (mix : Residual.FiniteCompletion) (ends : Reduction.EndSplit)
    (base : Reduction.Initialize) (two : Reduction.TwoDefects) (last : Reduction.LastColumn)
    (α : Type*) : Square 5 α := Reduction.rank_five_of_steps mix ends base two last α

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Rota.rank_five_reduction, ``Rota.rank_five_sparse, ``Rota.rank_five_common, ``Rota.rank_three,
      ``Rota.Nine.three_planes, ``Rota.RankFn.partition, ``Rota.RankFn.normalized,
      ``Rota.normalize_row, ``Rota.Prefix.common_prefix, ``Rota.Initial.second,
      ``Rota.common_three_of_completion, ``Rota.Reduction.rank_five_of_steps,
      ``Rota.Reduction.initialization,
      ``Rota.Reduction.two_defects,
      ``Rota.Reduction.parallel_pair,
      ``Rota.Reduction.repair_five,
      ``Rota.Reduction.sparse_near,
      ``Rota.Reduction.last_of_repair,
      ``Rota.Reduction.rank_five_of_three_steps,
      ``Rota.Fifteen.Repair.repair_three,
      ``Rota.Fifteen.Repair.repair_four,
      ``Rota.Reduction.middle_repair,
      ``Rota.Reduction.last_column,
      ``Rota.Reduction.sparse_square,
      ``Rota.Reduction.rank_five_of_two_steps,
      ``Rota.Residual.Mix.normalize_both,
      ``Rota.Residual.Mix.minimize,
      ``Rota.Residual.Mix.finish,
      ``Rota.Residual.finite_completion,
      ``Rota.rank_five_common_three,
      ``Rota.Reduction.rank_five_of_end_split,
      ``Rota.Ends.rank_four_schedule,
      ``Rota.Ends.choose_order,
      ``Rota.Ends.contribution,
      ``Rota.Ends.layout,
      ``Rota.Ends.point_case,
      ``Rota.Ends.hyper_case,
      ``Rota.Ends.end_split_of_completion,
      ``Rota.Reduction.end_split,
      ``Rota.rank_five] do
    let uses ← collectAxioms name
    unless uses.size == allowed.size && allowed.all (uses.contains ·) do
      throwError "Unexpected theorem dependencies for {name}: {uses}"
  let mut checks : Nat := 0
  let mut fiveChecks : Nat := 0
  let mut nIsolatedThree : Nat := 0
  let mut nIsolatedFour : Nat := 0
  let mut nThree : Nat := 0
  let mut nFour : Nat := 0
  let mut mixChecks : Nat := 0
  let mut scheduleChecks : Nat := 0
  let mut count : Nat := 0
  let mut lines : Nat := 0
  let mut roots : Nat := 0
  for (name, _) in env.constants do
    let visible := (privateToUserName? name).getD name
    if (`Rota).isPrefixOf visible || (`RotaGen).isPrefixOf visible then
      let uses ← collectAxioms name
      unless uses.all (allowed.contains ·) do
        throwError "Unexpected dependency for {name}: {uses}"
      count := count + 1
      if `Rota.Fifteen.Two == visible.getPrefix then
        if let .str _ last := visible then
          if last.startsWith "verify" then checks := checks + 1
      if `Rota.Fifteen.Repair.Five == visible.getPrefix then
        if let .str _ last := visible then
          if last.startsWith "verify" then fiveChecks := fiveChecks + 1
      if `Rota.Fifteen.Repair.IsolatedThree == visible.getPrefix then
        if let .str _ last := visible then
          if last.startsWith "verify" then nIsolatedThree := nIsolatedThree + 1
      if `Rota.Fifteen.Repair.IsolatedFour == visible.getPrefix then
        if let .str _ last := visible then
          if last.startsWith "verify" then nIsolatedFour := nIsolatedFour + 1
      if `Rota.Fifteen.Repair.Three == visible.getPrefix then
        if let .str _ last := visible then
          if last.startsWith "verify" then nThree := nThree + 1
      if `Rota.Fifteen.Repair.Four == visible.getPrefix then
        if let .str _ last := visible then
          if last.startsWith "verify" then nFour := nFour + 1
      if (`Rota.Residual.Mix).isPrefixOf visible then
        if let .str _ last := visible then
          if last.startsWith "verify" then mixChecks := mixChecks + 1
      if (`Rota.Ends).isPrefixOf visible then
        if let .str _ last := visible then
          if last.startsWith "verify" then scheduleChecks := scheduleChecks + 1
      if (`Rota.Certificates).isPrefixOf visible then
        if let .str _ last := visible then
          if last.startsWith "line" then lines := lines + 1
          if last == "refuted" then roots := roots + 1
  unless nIsolatedThree == 4239 do
    throwError "Wrong count of IsolatedThree input groups: {nIsolatedThree}"
  logInfo m!"Checked {nIsolatedThree} groups covering the IsolatedThree inputs"
  unless nIsolatedFour == 5393 do
    throwError "Wrong count of IsolatedFour input groups: {nIsolatedFour}"
  logInfo m!"Checked {nIsolatedFour} groups covering the IsolatedFour inputs"
  unless nThree == 10495 do
    throwError "Wrong count of Three input groups: {nThree}"
  logInfo m!"Checked {nThree} groups covering the Three inputs"
  unless nFour == 21310 do
    throwError "Wrong count of Four input groups: {nFour}"
  logInfo m!"Checked {nFour} groups covering the Four inputs"
  unless mixChecks == 11280 do
    throwError "Wrong count of two-row input groups: {mixChecks}"
  logInfo m!"Checked {mixChecks} groups covering the nine two-row inputs"
  unless scheduleChecks == 5518 do
    throwError "Wrong count of schedule input groups: {scheduleChecks}"
  logInfo m!"Checked {scheduleChecks} groups covering both schedule inputs"
  unless fiveChecks == 20731 do
    throwError "Wrong count of size-five input groups: {fiveChecks}"
  logInfo m!"Checked {fiveChecks} groups covering the size-five repair inputs"
  unless checks == 9977 do
    throwError "Wrong count of two-defect input groups: {checks}"
  logInfo m!"Checked {checks} groups covering the two-defect inputs"
  unless lines == 1057490 && roots == 24 do
    throwError "Wrong certificate inventory ({lines}, {roots})"
  logInfo m!"Checked {count} declarations including {lines} derived clauses and {roots} refutations"
