import CrossingVariants.DrawingModel

namespace CrossingVariants

def latticeLine (l : Line) (q : Nat) (t : Q) : Line :=
  ⟨latticeA l.a (offset l.b q) t,latticeB l.b (1/(q : Q)) (offset l.b q) t⟩

theorem lattice_rule {S l t} {q : Nat} (F : DrawingSemantics S) (line : Valid S l)
    (hq : 0 < q) (u : Int) (slope : (q : Q)*l.a = u)
    (ha : 0 ≤ l.a) (hl : 0 ≤ t) (hu : t ≤ 1) (den : 0 < latticeD (offset l.b q) t) :
    Valid S (latticeLine l q t) := by
  intro n m X d
  let P := F.presentation d
  let E := P.cylinders.edges
  let C := P.cylinders.crossings
  let L := latticeLedger l.a l.b q hq u slope E C P.cylinders.edgeSize P.cylinders.crossingSize
  let pick := fun i : Fin P.dimension => decide (0 < (incidence C i : Q)-l.a*incidence E i+l.b)
  have cond (s) : S (observed L.vertices s) (observed L.edges s) (observed L.crossings s) := by
    change S (observed (P.vertices.map fun w => selectEligible w pick) s)
      (observed (E.map fun w => selectEligible w pick) s) (observed (C.map fun w => selectEligible w pick) s)
    rw [observed_eligible,observed_eligible,observed_eligible]
    exact F.sampling.induced d _
  have hn : (0 : Q) < q := by exact_mod_cast hq
  have inv : 0 ≤ 1/(q : Q) := by
    apply Rat.le_of_mul_le_mul_right (c := (q : Q)) _ hn; rw [Rat.div_mul_cancel (by grind)]; grind
  have h := vertex_integrality L ha inv (offset_range _ _).1 (Rat.le_of_lt (offset_range _ _).2) hl hu den
    (fun s => line (cond s))
  change _*((E.map _).length : Q)-_*((P.vertices.map _).length : Q) ≤ ((C.map _).length : Q) at h
  simp only [E,C,DrawingPresentation.cylinders,List.length_map,P.vertex_length] at h
  have x := F.crossingCount d
  change numberX P.crosses P.edges = X at x
  change _*(_ : Q)-_*(_ : Q) ≤ numberX P.crosses P.edges at h
  rw [show (P.edges.length : Q) = m from F.edgeCount d,show (P.dimension : Q) = n from F.vertexCount d,x] at h; exact h
end CrossingVariants
