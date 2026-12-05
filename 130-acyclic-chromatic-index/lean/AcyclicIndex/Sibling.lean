import AcyclicIndex.KLS

namespace AcyclicIndex.KLS.Sibling

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def graph : Graph := ⟨12, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5), (0, 6), (6, 7), (7, 8), (8, 9), (1, 9), (2, 10), (6, 10), (0, 11), (1, 11)]⟩
def initial : State := [1, 4, 1, 2, 1, 2, 5, 1, 3, 1, 3, 5, 4, 4, 5]
private def enumerated : List Cycle := [
  [0, 1, 2, 3, 4, 5],
  [0, 1, 11, 12, 6],
  [0, 10, 9, 8, 7, 6],
  [0, 10, 9, 8, 7, 12, 11, 2, 3, 4, 5],
  [0, 14, 13],
  [5, 4, 3, 2, 1, 10, 9, 8, 7, 6],
  [5, 4, 3, 2, 1, 14, 13],
  [5, 4, 3, 2, 11, 12, 6],
  [5, 4, 3, 2, 11, 12, 7, 8, 9, 10, 14, 13],
  [6, 7, 8, 9, 10, 14, 13],
  [6, 12, 11, 1, 14, 13],
  [1, 11, 12, 7, 8, 9, 10]]
def orientations : List Cycle := [
  [1, 11, 12, 6, 13, 14],
  [0, 1, 2, 3, 4, 5],
  [0, 6, 7, 8, 9, 10],
  [0, 1, 11, 12, 6],
  [0, 10, 9, 8, 7, 12, 11, 2, 3, 4, 5],
  [0, 14, 13],
  [5, 4, 3, 2, 1, 10, 9, 8, 7, 6],
  [5, 4, 3, 2, 1, 14, 13],
  [5, 4, 3, 2, 11, 12, 6],
  [5, 4, 3, 2, 11, 12, 7, 8, 9, 10, 14, 13],
  [6, 7, 8, 9, 10, 14, 13],
  [1, 11, 12, 7, 8, 9, 10]]
private def table : List Constraints := [
  ⟨[1, 5, 6, 10, 13, 14],[]⟩,
  ⟨[0, 2, 10, 11, 14],[]⟩,
  ⟨[1, 3, 11],[]⟩,
  ⟨[2, 4],[]⟩,
  ⟨[3, 5],[]⟩,
  ⟨[0, 4, 6, 13],[]⟩,
  ⟨[0, 5, 7, 12, 13],[]⟩,
  ⟨[6, 8, 12],[]⟩,
  ⟨[7, 9],[]⟩,
  ⟨[8, 10],[]⟩,
  ⟨[0, 1, 9, 14],[]⟩,
  ⟨[1, 2, 12],[]⟩,
  ⟨[6, 7, 11],[]⟩,
  ⟨[0, 5, 6, 14],[]⟩,
  ⟨[0, 1, 10, 13],[]⟩]
def machine : Machine := ⟨graph,16,[1, 6, 0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14],orientations⟩

private theorem cycles_eq : graph.cycles = enumerated := by decide +kernel
theorem wellFormed : machine.wellFormed = true := by
  unfold Machine.wellFormed machine
  simp only [cycles_eq]
  decide +kernel

theorem geometry : graph.valid = true ∧ graph.edges.length = 15 ∧
    graph.maxDegree = 4 := by decide +kernel

private theorem table_eq : graph.table = table := by
  decide +kernel

theorem initialization : paint graph.table 16 initial machine.priority (List.replicate 15 0) = some initial := by
  rw [table_eq]
  decide +kernel

def parent : Mark := (1, graph.ids [1,2,10,6,0,11])
def left : Mark := (1, graph.ids [0,1,2,3,4,5])
def right : Mark := (6, graph.ids [1,0,6,7,8,9])
def both := (initial.set 1 2).set 6 3
def lastChild := both.set 1 6
def doneState := lastChild.set 6 7

def execution : Forest :=
  .cons parent both (.cons left lastChild .nil (.cons right doneState .nil .nil)) .nil

private theorem recolor_parent : machine.recolor initial parent both = some both := by
  unfold Machine.recolor
  change paint graph.table _ _ _ _ = _
  rw [table_eq]
  decide

private theorem recolor_left : machine.recolor both left lastChild = some lastChild := by
  unfold Machine.recolor
  change paint graph.table _ _ _ _ = _
  rw [table_eq]
  decide

private theorem recolor_right : machine.recolor lastChild right doneState = some doneState := by
  unfold Machine.recolor
  change paint graph.table _ _ _ _ = _
  rw [table_eq]
  decide

theorem terminating_execution : Forest.Runs machine machine.priority initial execution doneState := by
  apply Forest.Runs.call (after := doneState) (by decide) recolor_parent
  · apply Forest.Runs.call (after := lastChild) (by decide) recolor_left
    · exact .stop (by decide)
    · apply Forest.Runs.call (after := doneState) (by decide) recolor_right
      · exact .stop (by decide)
      · exact .stop (by decide)
  · exact .stop (by decide)

theorem sibling_share : graph.edges[0]! = (0,1) ∧
    left.2.filter (fun e => right.2.contains e) = [0] := by decide

end AcyclicIndex.KLS.Sibling
