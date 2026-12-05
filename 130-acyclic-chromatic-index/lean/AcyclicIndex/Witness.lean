import AcyclicIndex.Graphs
import AcyclicIndex.Trajectory
import AcyclicIndex.Conditioning
import AcyclicIndex.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

namespace AcyclicIndex

theorem multiplicity_limit : Filter.Tendsto (fun r : Nat => (5:ℝ)^r/4^r) Filter.atTop Filter.atTop := by
  simpa only [div_pow] using tendsto_pow_atTop_atTop_of_one_lt (show 1 < (5/4:ℝ) by norm_num)

theorem number_of_words (r : Nat) : Fintype.card (Fin r → Fin 5) = 5^r := by simp

namespace KLS.Forest
theorem record_inputs (t : Forest) : t.record.map Prod.fst = t.inputs := by
  induction t with
  | nil => rfl
  | cons m s ch rest hc hr => simp [record,inputs,hc,hr]
end KLS.Forest

namespace KLS.Sibling
/-- Every intermediate coloring, including all retained assignments, is checked
for properness and bichromatic squares, both at initialization and inside calls. -/
def safeDuring (target : State) : State → List Nat → Bool
  | s, [] => fourSafe graph s
  | s, e::es => fourSafe graph s && safeDuring target (s.set e (hue target e)) es

def schedule (m : Mark) := machine.priority.filter (fun e => (scope m).contains e)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem every_write_safe :
    safeDuring initial (List.replicate 15 0) machine.priority = true ∧
    safeDuring both initial (schedule parent) = true ∧
    safeDuring lastChild both (schedule left) = true ∧
    safeDuring doneState lastChild (schedule right) = true ∧
    acyclic graph doneState = true := by decide +kernel
end KLS.Sibling

namespace FLM
/-- Edge IDs are their write times in initialization. Within a cycle, take the
earliest edge and then the earliest edge at the opposite position parity. -/
def seeds (cycle : List Nat) (time : Nat → Nat) : List Nat :=
  let earliest (es : List Nat) := es.minOn? time
  match earliest cycle with
  | none => []
  | some e =>
    let opposite := cycle.filter (fun f => cycle.idxOf f % 2 != cycle.idxOf e % 2)
    e :: (earliest opposite).toList

theorem seed_policies :
    seeds Hexagon.order id = [0,1] ∧
    seeds Hexagon.order (fun e => if e < 2 then e else 6+(e-2)) = [0,1] ∧
    seeds LastWrite.T id = [0,1] ∧ seeds LastWrite.D id = [0,1] := by decide +kernel

theorem repeated_input :
    KLS.triple (5,Hexagon.order) = (5,0,3) ∧
    Hexagon.order.getLast? = some 5 ∧ Hexagon.scope.getLast? = some 5 ∧
    Hexagon.order.filter (fun e => !(seeds Hexagon.order id).contains e) = Hexagon.scope := by decide +kernel

theorem trajectory_masses :
    (Hexagon.main.weightedLeaves.map (fun p => p.2.2)).sum = 1 ∧
    (Hexagon.colorVal.weightedLeaves.map (fun p => p.2.2)).sum = 1 :=
  ⟨Tree.total_weight _,Tree.total_weight _⟩

theorem trajectory_event_probabilities :
    (Hexagon.main.weightedLeaves.map (fun p => p.2.2*Hexagon.reward p.2.1)).sum = 15/4096 ∧
    (Hexagon.colorVal.weightedLeaves.map (fun p => p.2.2*Hexagon.reward p.2.1)).sum = 1/1296 :=
  ⟨(Tree.weightedLeaves_mean ..).trans Hexagon.main_probability,
    (Tree.weightedLeaves_mean ..).trans Hexagon.colorVal_probability⟩

end FLM
end AcyclicIndex
