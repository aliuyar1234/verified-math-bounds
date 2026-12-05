import AcyclicIndex.Petals
import AcyclicIndex.Sibling
import AcyclicIndex.LastWrite
import AcyclicIndex.Hexagon

namespace AcyclicIndex
instance (g : Graph) : DecidableRel g.simpleGraph.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ edge x.val y.val ∈ g.edges))

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem petals_graph_size : KLS.Petals.graph.simpleGraph.edgeFinset.card = 42 ∧
    KLS.Petals.graph.simpleGraph.maxDegree = 3 := by decide +kernel

theorem lastWrite_graph_size : LastWrite.graph.simpleGraph.edgeFinset.card = 17 ∧
    LastWrite.graph.simpleGraph.maxDegree = 3 := by decide +kernel

theorem sibling_graph_size : KLS.Sibling.graph.simpleGraph.edgeFinset.card = 15 ∧
    KLS.Sibling.graph.simpleGraph.maxDegree = 4 := by decide +kernel

theorem hexagon_graph_size : Hexagon.graph.simpleGraph.edgeFinset.card = 6 ∧
    Hexagon.graph.simpleGraph.maxDegree = 2 := by decide +kernel
end AcyclicIndex
