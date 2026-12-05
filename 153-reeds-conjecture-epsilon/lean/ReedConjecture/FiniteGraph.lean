import ReedConjecture.Residual
import ReedConjecture.Structural
namespace Reed.Critical

/-- Equation (2) for the actual complement of any finite vertex-minimal obstruction. -/
theorem critical_matching_edges (Q : Graph) (U cs : List Nat) (ud : U.Nodup) (cd : cs.Nodup)
    (D E : Nat) (size : D+1 = E+cs.length)
    (maxDegree : ∀ x ∈ U, Hall.card U (conflict Q x) ≤ D)
    (noncolour : ¬ colouring Q U cs (fun _ => True))
    (minimal : ∀ x ∈ U, colouring Q U cs (· ≠ x)) (layout : Layout Q U) :
    (layout.ps.length-E)*(layout.vs.length-layout.ps.length-E) ≤ edges Q layout.vs :=
  match_bound Q U E (critical_residual Q U cs ud cd D E size maxDegree noncolour minimal) layout
end Reed.Critical
