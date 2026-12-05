import CrossingLemma.Amplifier
import CrossingLemma.Certificates
import CrossingLemma.Discharging
namespace CrossingLemma

/-- A class of finite drawings, parametrized only by the counts needed by
the universal lines. All closure interfaces below specify concrete counts. -/
abbrev DrawingClass := Q → Q → Q → Prop

def Valid (S : DrawingClass) (l : Line) := ∀ {n m X}, S n m X → l.a*m-l.b*n ≤ X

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

structure OrderedAt (n m X : Q) where
  dimension : Nat
  chart : OrderingChart dimension
  vertices : (chart.vertices.length : Q) = n
  edges : (chart.edges.length : Q) = m
  handed : total chart.edges (fun e => ((chart.partners e).length : Q)) = 2*X

structure OrderingRestriction (S : DrawingClass) where
  chart : ∀ {n m X}, S n m X → OrderedAt n m X
  keptSubdrawing : ∀ {n m X} (d : S n m X) (a : Q),
    let C := (chart d).chart
    ∀ s ys, ys.Perm (C.sample s) → let counts := ordersCore C.conflict a (fun _ => 0) (fun _ => 0) ys
      S (observed C.vertices s) counts.1 counts.2.1

structure EligibleAt (S : DrawingClass) (n m X : Q) where
  dimension : Nat
  chart : LatticeIncidences dimension 5 (45/2) 1 (1/2)
  vertices : (chart.vertices.length : Q) = n
  edges : (chart.edges.length : Q) = m
  crossings : (chart.crossings.length : Q) = X
  induced : ∀ s, S (observed chart.vertices s) (observed chart.edges s) (observed chart.crossings s)

structure EligibleRestriction (S : DrawingClass) where
  chart : ∀ {n m X}, S n m X → EligibleAt S n m X

/-- Topological representation of the sparse input, with the trivial small
orders and the separate five-crossing deletions down to a four-plane residual. -/
inductive SparseTopology (n m X : Q) : Prop where
  | small : 0 ≤ X → m ≤ n → 0 ≤ n → SparseTopology n m X
  | deletion (r x : Q) (remaining : SparseDrawingInput n r x) (cap : r ≤ 6*(n-2))
      (cost : x+5*(m-r) ≤ X)

theorem structural_seed {S} (geo : ∀ {n m X}, S n m X → SparseTopology n m X) : Valid S prttSeed := by
  intro n m X d; change 5*m-45/2*n ≤ X
  cases geo d with
  | small hx hm hn => grind
  | deletion r x rem cap cost => have := four_plane_deduction rem cap cost; grind

theorem lattice_rule {S} (geo : EligibleRestriction S) (line : Valid S prttSeed) : Valid S latticeSeed := by
  intro n m X d
  let C := geo.chart d
  have ans := vertex_integrality C.chart (t := 1/650) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s => line (C.induced s))
  rw [C.vertices,C.edges,C.crossings] at ans; exact ans

theorem ordering_rule {S l p t k} (geo : OrderingRestriction S) (line : Valid S l)
    (certificate : validPriority l p t k = true) : Valid S (certifiedLine l p t k) := by
  obtain ⟨hl,hu,q₀,q₁,lo,hi,hb,vpos,spos⟩ := of_decide_eq_true certificate
  let F := fun j => binomial (p^2) j (priority l.a) 0
  let s := F k-F (k+1)
  have H := weight_bounds_sound lo hi q₀ q₁ k
  have H' := weight_bounds_sound lo hi q₀ q₁ (k+1)
  have h₁ : stepLo l.a p t k ≤ s := by unfold stepLo s F; dsimp only at H H'; grind
  have h₂ : s ≤ stepHi l.a p t k := by unfold stepHi s F; dsimp only at H H'; grind
  have hs : 0 < s := by grind
  have upper := Rat.mul_pos (a := 2) (by decide +kernel) (show 0 < stepHi l.a p t k by grind)
  have lower := Rat.mul_pos (Rat.mul_pos (a := 2) (by decide +kernel) hl) spos
  have mid := Rat.mul_pos (a := 2) (by decide +kernel) hs
  have den := Rat.mul_pos (Rat.mul_pos (a := 2) (by decide +kernel) hl) hs
  let v := (weightBounds l.a p t k).lo
  have weakA : v/(2*stepHi l.a p t k) ≤ F k/(2*s) := by
    have comp := Rat.mul_le_mul_of_nonneg_left h₂ vpos
    have comp' := Rat.mul_le_mul_of_nonneg_right H.1 (Rat.le_of_lt (show 0 < stepHi l.a p t k by grind))
    have denU := Rat.div_mul_cancel (a := v) (show 2*stepHi l.a p t k ≠ 0 by grind)
    have denM := Rat.div_mul_cancel (a := F k) (show 2*s ≠ 0 by grind)
    apply Rat.le_of_mul_le_mul_right (c := (2*s)*(2*stepHi l.a p t k)) _ (Rat.mul_pos mid upper)
    have e₁ : v/(2*stepHi l.a p t k)*((2*s)*(2*stepHi l.a p t k)) = 2*v*s := by grind
    have e₂ : F k/(2*s)*((2*s)*(2*stepHi l.a p t k)) = 2*F k*stepHi l.a p t k := by grind
    rw [e₁,e₂]; change v*stepHi l.a p t k ≤ F k*stepHi l.a p t k at comp'; change v*s ≤ v*stepHi l.a p t k at comp; grind
  have weakB : l.b/(2*p*s) ≤ l.b/(2*p*stepLo l.a p t k) := by
    have comp := Rat.mul_le_mul_of_nonneg_left h₁ (Rat.mul_nonneg (Rat.le_of_lt hl) hb)
    have dl := Rat.div_mul_cancel (a := l.b) (show 2*p*stepLo l.a p t k ≠ 0 by grind)
    have dm := Rat.div_mul_cancel (a := l.b) (show 2*p*s ≠ 0 by grind)
    apply Rat.le_of_mul_le_mul_right (c := (2*p*s)*(2*p*stepLo l.a p t k)) _ (Rat.mul_pos den lower)
    have e₁ : l.b/(2*p*s)*((2*p*s)*(2*p*stepLo l.a p t k)) = 2*((p*l.b)*stepLo l.a p t k) := by grind
    have e₂ : l.b/(2*p*stepLo l.a p t k)*((2*p*s)*(2*p*stepLo l.a p t k)) = 2*((p*l.b)*s) := by grind
    rw [e₁,e₂]; grind
  intro n m X d
  let D := geo.chart d
  have ans := ordering_amplifier (a := l.a) (b := l.b) D.chart hl hu (by
    intro mask ys perm
    have H := line (geo.keptSubdrawing d l.a mask ys perm)
    change l.a*(ordersCore D.chart.conflict l.a (fun _ => 0) (fun _ => 0) ys).1-
      l.b*observed D.chart.vertices mask ≤ (ordersCore D.chart.conflict l.a (fun _ => 0) (fun _ => 0) ys).2.1 at H
    dsimp only; grind)
    k D.handed hs
  change ((k : Q)/2+F k/(2*s))*D.chart.edges.length-l.b/(2*p*s)*D.chart.vertices.length ≤ X at ans
  rw [D.edges,D.vertices] at ans
  have hn : (0 : Q) ≤ n := by rw [← D.vertices]; exact_mod_cast Nat.zero_le _
  have hm : (0 : Q) ≤ m := by rw [← D.edges]; exact_mod_cast Nat.zero_le _
  have aa := Rat.mul_le_mul_of_nonneg_right weakA hm; have bb := Rat.mul_le_mul_of_nonneg_right weakB hn
  change ((k : Q)/2+v/(2*stepHi l.a p t k))*m-l.b/(2*p*stepLo l.a p t k)*n ≤ X; grind

def CubicClaim (S : DrawingClass) (d D : Q) := ∀ {n m X}, S n m X → 0 < n → d*n ≤ m → (1/D)*m^3/n^2 ≤ X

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

theorem optimized_rule {S l d D} (geo : VertexRestriction S) (line : Valid S l)
    (cert : validOpt l d D = true) : CubicClaim S d D := by
  obtain ⟨ha,hb,hz,scale,bound⟩ := of_decide_eq_true cert
  apply anchored_rule geo line hz scale
  rw [anchored_optimum ha hb]; exact bound
end CrossingLemma
