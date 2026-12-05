import AcyclicIndex.Writes

namespace AcyclicIndex.Hexagon

def graph : Graph := ⟨6, circuit [0,1,2,3,4,5]⟩
def order := [0,1,2,3,4,5]
def scope := [2,3,4,5]
def blank : State := [0,0,0,0,0,0]

private def table : List Constraints :=
  [⟨[1,5],[]⟩,⟨[0,2],[]⟩,⟨[1,3],[]⟩,⟨[2,4],[]⟩,⟨[3,5],[]⟩,⟨[0,4],[]⟩]

theorem geometry : graph.valid = true ∧ graph.cycles = [order] ∧ graph.maxDegree = 2 := by decide
private theorem table_correct : graph.table = table := by decide

/-- Runs up to two main calls. True labels exactly those trajectories where the
second call returns and the graph is then acyclic. -/
def main : Tree Bool := (writes graph.table 4 2 order blank).bind fun s =>
  if bichrom s order then (writes graph.table 4 2 scope s).bind fun t =>
    if bichrom t order then (writes graph.table 4 2 scope t).bind fun u =>
      .leaf (!(bichrom u order))
    else .leaf false
  else .leaf false

/-- The repeated validator input is (edge 5, successor 0, half-length 3).
Fallback picks the same unique cycle. Both phases recolor even after failure. -/
def colorVal : Tree Bool := (writes graph.table 4 2 order blank).bind fun s =>
  (writes graph.table 4 4 scope s).bind fun t =>
    (writes graph.table 4 4 scope t).bind fun _ =>
      .leaf (bichrom s order && bichrom t order)

def reward (b : Bool) : ℚ := if b then 1 else 0

def mainTwoCallProb := main.mean reward
def colorValTwoCallProb := colorVal.mean reward

theorem totalMass : main.mean (fun _ => 1) = 1 ∧ colorVal.mean (fun _ => 1) = 1 :=
  ⟨Tree.mean_const _ _, Tree.mean_const _ _⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem main_probability : mainTwoCallProb = 15/4096 := by
  unfold mainTwoCallProb main
  rw [table_correct]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem colorVal_probability : colorValTwoCallProb = 1/1296 := by
  unfold colorValTwoCallProb colorVal
  rw [table_correct]
  simp only [Tree.mean_bind, Tree.mean, Tree.mean_const]
  decide +kernel

theorem printed_inequality_fails : colorValTwoCallProb < mainTwoCallProb := by
  rw [main_probability, colorVal_probability]
  norm_num

end AcyclicIndex.Hexagon
