import AcyclicIndex

-- Availability
#print axioms AcyclicIndex.legal_draw_capacity
#print axioms AcyclicIndex.hexagon_draw_capacity
#print axioms AcyclicIndex.validator_draw_capacity

-- Available
#print axioms AcyclicIndex.Codegree.star_bound
#print axioms AcyclicIndex.Codegree.far_eq
#print axioms AcyclicIndex.Codegree.blocked_bound
#print axioms AcyclicIndex.Codegree.observed_star
#print axioms AcyclicIndex.Codegree.square_blocked
#print axioms AcyclicIndex.Codegree.proper_write

-- Bounds
#print axioms AcyclicIndex.unbounded_multiplicity
#print axioms AcyclicIndex.Codegree.unrestricted_identity
#print axioms AcyclicIndex.Codegree.golden_bound
#print axioms AcyclicIndex.Codegree.restricted_bound
#print axioms AcyclicIndex.Codegree.rounded_restricted_bound

-- Colorings
#print axioms AcyclicIndex.Codegree.mem_colorings
#print axioms AcyclicIndex.Codegree.mask_some
#print axioms AcyclicIndex.Codegree.restrict_coloring
#print axioms AcyclicIndex.Codegree.empty_coloring

-- Conditioning
#print axioms AcyclicIndex.LastWrite.prefix_conditioning
#print axioms AcyclicIndex.LastWrite.prefix_anterior
#print axioms AcyclicIndex.LastWrite.prefix_ranks
#print axioms AcyclicIndex.LastWrite.strict_anterior
#print axioms AcyclicIndex.LastWrite.gkpt_conditioned_last_write
#print axioms AcyclicIndex.LastWrite.flm_conditioned_last_write

-- Corollaries
#print axioms AcyclicIndex.Codegree.finite_graph_coloring
#print axioms AcyclicIndex.Codegree.four_delta
#print axioms AcyclicIndex.Codegree.one_fifth
#print axioms AcyclicIndex.Codegree.one_fifth_rounding

-- Counting
#print axioms AcyclicIndex.Codegree.iterated_deletion
#print axioms AcyclicIndex.Codegree.cycle_series

-- CycleTables
#print axioms AcyclicIndex.Graph.cycles_exact
#print axioms AcyclicIndex.Graph.all_four_cycle_tables

-- Enumeration
#print axioms AcyclicIndex.Graph.enumeration_complete
#print axioms AcyclicIndex.Graph.valid_neighbors

-- Erasure
#print axioms AcyclicIndex.Codegree.agree_on_path
#print axioms AcyclicIndex.Codegree.fiber_bound

-- Extensions
#print axioms AcyclicIndex.Codegree.keyed_mem
#print axioms AcyclicIndex.Codegree.keyed_card
#print axioms AcyclicIndex.Codegree.eligible_lower
#print axioms AcyclicIndex.Codegree.successes_bound

-- Graphs
#print axioms AcyclicIndex.petals_graph_size
#print axioms AcyclicIndex.lastWrite_graph_size
#print axioms AcyclicIndex.sibling_graph_size
#print axioms AcyclicIndex.hexagon_graph_size

-- Hexagon
#print axioms AcyclicIndex.Hexagon.geometry
#print axioms AcyclicIndex.Hexagon.totalMass
#print axioms AcyclicIndex.Hexagon.main_probability
#print axioms AcyclicIndex.Hexagon.colorVal_probability
#print axioms AcyclicIndex.Hexagon.printed_inequality_fails

-- KLSProbability
#print axioms AcyclicIndex.KLS.Petals.positive_initialization
#print axioms AcyclicIndex.KLS.Sibling.positive_initialization
#print axioms AcyclicIndex.KLS.paint_positive
#print axioms AcyclicIndex.KLS.Forest.Runs.positive
#print axioms AcyclicIndex.KLS.Petals.positive_family
#print axioms AcyclicIndex.KLS.Sibling.positive_execution

-- LastWrite
#print axioms AcyclicIndex.LastWrite.geometry
#print axioms AcyclicIndex.LastWrite.octagons
#print axioms AcyclicIndex.LastWrite.phaseTwoOctagon
#print axioms AcyclicIndex.LastWrite.prefix_positive
#print axioms AcyclicIndex.LastWrite.prefix_safe
#print axioms AcyclicIndex.LastWrite.legal_probe
#print axioms AcyclicIndex.LastWrite.dispatch
#print axioms AcyclicIndex.LastWrite.gkpt_counterexample
#print axioms AcyclicIndex.LastWrite.flm_counterexample

-- Octagons
#print axioms AcyclicIndex.circuit_length
#print axioms AcyclicIndex.cycle_ids_length
#print axioms AcyclicIndex.LastWrite.unique_anchored_octagons

-- Paths
#print axioms AcyclicIndex.Codegree.common_le
#print axioms AcyclicIndex.Codegree.forward_bound
#print axioms AcyclicIndex.Codegree.completion_bound
#print axioms AcyclicIndex.Codegree.completion_length

-- Petals
#print axioms AcyclicIndex.KLS.Petals.wellFormed
#print axioms AcyclicIndex.KLS.Petals.geometry
#print axioms AcyclicIndex.KLS.Petals.initialization
#print axioms AcyclicIndex.KLS.Petals.five_choices

-- Probability
#print axioms AcyclicIndex.Tree.mean_const
#print axioms AcyclicIndex.Tree.mean_bind
#print axioms AcyclicIndex.Tree.mean_nonneg
#print axioms AcyclicIndex.Tree.uniform_lower

-- Route
#print axioms AcyclicIndex.Codegree.links_length
#print axioms AcyclicIndex.Codegree.alternating_of_chain
#print axioms AcyclicIndex.Codegree.completion_mem
#print axioms AcyclicIndex.Codegree.long_obstruction

-- Sibling
#print axioms AcyclicIndex.KLS.Sibling.wellFormed
#print axioms AcyclicIndex.KLS.Sibling.geometry
#print axioms AcyclicIndex.KLS.Sibling.initialization
#print axioms AcyclicIndex.KLS.Sibling.terminating_execution
#print axioms AcyclicIndex.KLS.Sibling.sibling_share

-- Trajectory
#print axioms AcyclicIndex.Tree.weightedLeaves_mean
#print axioms AcyclicIndex.Tree.total_weight

-- Universal
#print axioms AcyclicIndex.Codegree.deletion_ratio
#print axioms AcyclicIndex.Codegree.acyclic_list_coloring

-- Witness
#print axioms AcyclicIndex.multiplicity_limit
#print axioms AcyclicIndex.number_of_words
#print axioms AcyclicIndex.KLS.Forest.record_inputs
#print axioms AcyclicIndex.KLS.Sibling.every_write_safe
#print axioms AcyclicIndex.FLM.seed_policies
#print axioms AcyclicIndex.FLM.repeated_input
#print axioms AcyclicIndex.FLM.trajectory_masses
#print axioms AcyclicIndex.FLM.trajectory_event_probabilities

-- Writes
#print axioms AcyclicIndex.writes_preserve
#print axioms AcyclicIndex.path_lower
