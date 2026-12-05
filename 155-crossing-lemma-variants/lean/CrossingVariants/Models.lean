import CrossingVariants.Amplifier
import CrossingVariants.Certificates
namespace CrossingVariants

/-- A class of finite drawings, parametrized only by the counts needed by
the universal lines. All closure interfaces below specify concrete counts. -/
abbrev DrawingClass := Q → Q → Q → Prop

abbrev Valid (S : DrawingClass) (l : Line) := ∀ {n m X}, S n m X → l.a*m-l.b*n ≤ X

structure SampleChartAt (n m X : Q) where
  dimension : Nat
  drawing : SimpleDrawingModel dimension
  vertices : (drawing.vertices.length : Q) = n
  edges : (drawing.edges.length : Q) = m
  crossings : (drawing.crossings.length : Q) = X

structure VertexRestriction (S : DrawingClass) where
  chart : ∀ {n m X}, S n m X → SampleChartAt n m X
  induced : ∀ {n m X} (d : S n m X), let C := (chart d).drawing
    ∀ s, S (observed C.vertices s) (observed C.edges s) (observed C.crossings s)

abbrev CubicClaim (S : DrawingClass) (d D : Q) := ∀ {n m X}, S n m X → 0 < n → d*n ≤ m → (1/D)*m^3/n^2 ≤ X

theorem anchored_rule {S l z d D} (geo : VertexRestriction S) (line : Valid S l)
    (hz : 0 < z) (scale : z ≤ d) (coefficient : 1/D ≤ anchored l.a l.b z) : CubicClaim S d D := by
  intro n m X mem hn hm
  let C := geo.chart mem
  have zn := Rat.mul_pos hz hn
  have le := Rat.mul_le_mul_of_nonneg_right scale (Rat.le_of_lt hn)
  have mp : 0 < m := by grind
  let p := z*n/m
  have pn : p*m = z*n := Rat.div_mul_cancel (by grind)
  have pp : 0 < p := by
    by_cases h : 0 < p
    · exact h
    · have h' : p ≤ 0 := by grind
      have impossible := Rat.mul_le_mul_of_nonneg_right h' (Rat.le_of_lt mp)
      rw [pn] at impossible; grind
  have pu : p ≤ 1 := Rat.le_of_mul_le_mul_right (by grind) mp
  have sample := standard_vertex_sampling (D := C.drawing) (fun s => line (geo.induced mem s)) pp pu
  rw [C.vertices,C.edges,C.crossings] at sample
  have n₂ := Rat.pow_pos (n := 2) hn
  have m₃ := Rat.pow_pos (n := 3) mp
  have z₃ := Rat.pow_pos (n := 3) hz
  have nz (k : Nat) : p^k ≠ 0 := by have := Rat.pow_pos (n := k) pp; grind
  have a := Rat.div_mul_cancel (a := l.a) (nz 2)
  have b := Rat.div_mul_cancel (a := l.b) (nz 3)
  have anch := Rat.div_mul_cancel (a := l.a*z-l.b) (show z^3 ≠ 0 by grind)
  have left := Rat.div_mul_cancel (a := 1/D*m^3) (show n^2 ≠ 0 by grind)
  have coeff := Rat.mul_le_mul_of_nonneg_right coefficient (Rat.le_of_lt m₃)
  have eq : (l.a/p^2*m-l.b/p^3*n)*n^2 = anchored l.a l.b z*m^3 := by unfold anchored; grind
  have bound := Rat.mul_le_mul_of_nonneg_right sample (Rat.le_of_lt n₂)
  apply Rat.le_of_mul_le_mul_right (c := n^2) _ n₂
  rw [left]; rw [eq] at bound; exact Rat.le_trans coeff bound

end CrossingVariants
