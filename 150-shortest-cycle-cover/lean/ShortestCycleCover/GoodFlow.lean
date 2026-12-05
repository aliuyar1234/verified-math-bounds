import ShortestCycleCover.ProjectedCovers
import ShortestCycleCover.TiltCover

namespace ShortestCycleCover.Graph

def verticesOf (G : Graph) (C : G.Mask) : G.Vertex → Bool := fun v => decide (0<G.degree C v)

/-- Boundary incidences of a factor circuit include both ends of a chord.
    A color is absent just when no matching edge of that color is incident. -/
def MissingIncident (G : Graph) (F C : G.Mask) (q : G.Flow) (a : Color) :=
  ∀ e, F e=false → (G.verticesOf C (G.tail e) || G.verticesOf C (G.head e))=true → label q e≠a

def FactorCircuit (G : Graph) (F C : G.Mask) := G.Circuit C ∧ ∀ e, C e=true → F e=true

/-- Data from the protected two-pentagon block of Lemma 15. The block contains
    the two factor circuits and the matching edges joining them. -/
structure ProtectedPair (G : Graph) (F : G.Mask) where
  first : G.Mask
  second : G.Mask
  block : G.Mask
  firstCircuit : G.FactorCircuit F first
  secondCircuit : G.FactorCircuit F second
  firstFive : G.size first=5
  secondFive : G.size second=5
  distinct : first≠second
  firstInside : ∀ e, first e=true → block e=true
  secondInside : ∀ e, second e=true → block e=true

/-- A convenient existential consequence of Lukoťka's good-flow construction.
    The ordering and S-assignment are allowed to be chosen with the witnesses.
    This interface records the support, local zero ceilings, and six-circuit
    and pair alternatives used by the discharging argument. -/
structure GoodFlowData (G : Graph) (F : G.Mask) where
  q : G.Flow
  exterior : ∀ e, F e=false → q.support e=true
  generic : ∀ C, G.FactorCircuit F C → 4*zeros C q ≤ G.size C
  small : ∀ C, G.FactorCircuit F C → G.size C ∈ [4,8,12,16] → 4*zeros C q < G.size C
  unpaired : List G.Mask
  pairs : List (ProtectedPair G F)
  unpairedClean : ∀ C ∈ unpaired, zeros C q=0
  paired : ∀ pair ∈ pairs, zeros pair.block q ≤ 1 ∧
    (zeros pair.block q=0 ∨ ∃ a : Color, a≠(false,false) ∧
      ∀ e, G.cut (G.verticesOf pair.block) e=true → label q e≠a)
  classification : ∀ C, G.FactorCircuit F C → G.size C=5 → G.IsolatedPentagon C ∨
    C ∈ unpaired ∨ ∃ pair ∈ pairs, C=pair.first ∨ C=pair.second
  six : ∀ C, G.FactorCircuit F C → G.size C=6 →
    (∃ a : Color, a≠(false,false) ∧ G.MissingIncident F C q a) ∨
    ∀ a : Color, a≠(false,false) → classCount C q a%2=zeros C q%2

/-- Original published good flow and original, unprojected cover mixture.
    This asserts no savings after dummy-edge contraction or subdivision. -/
structure LukotkaGood extends Lukotka19 where
  good : ∀ (G : Graph) (F : G.Mask), G.Cubic → G.Bridgeless →
    (∀ v, G.degree F v=2) → G.OddFiveAfter F → Nonempty (GoodFlowData G F)
  mixture : ∀ (G : Graph) (F : G.Mask), G.Cubic → G.Bridgeless →
    (∀ v, G.degree F v=2) → G.OddFiveAfter F →
    ∀ ps : List G.Mask, ps.Nodup → (∀ P, P ∈ ps ↔ G.IsFactorPentagon F P) →
    ∃ (data : GoodFlowData G F) (evenF : G.Even F) (B : G.Cover),
      let A := coverA F evenF data.q data.exterior
      3*A.length+6*B.length ≤ 14*G.m+6*ps.length

theorem published_projection (lk : LukotkaGood) (G : Graph) (F D : G.Mask)
    (c : G.Cubic) (br : G.Bridgeless) (reg : ∀ v, G.degree F v=2) (odd : G.OddFiveAfter F)
    (ps : List G.Mask) (nd : ps.Nodup) (pent : ∀ P, P ∈ ps ↔ G.IsFactorPentagon F P) :
    ∃ A B : (G.core D).Cover,
      3*A.length+6*B.length+9*(G.size D)+3*G.size (fun e => D e && !F e) ≤ 14*G.m+6*ps.length := by
  obtain ⟨data,ef,B,cost⟩ := lk.mixture G F c br reg odd ps nd pent
  let A := coverA F ef data.q data.exterior
  have lossA := coverA_projection_loss F D ef data.q data.exterior
  have lossB := projection_loss B D
  have lower : G.size D ≤ nsum (G.edges.filter D) B.multiplicity := by
    have le (e : G.Edge) : 1 ≤ B.multiplicity e := by
      have := B.covers e
      unfold Cover.multiplicity
      by_cases a : B.red e <;> by_cases b : B.green e <;> by_cases c : B.blue e <;> simp_all
    have := nsum_mono (xs:=G.edges.filter D) (f:=fun _ => 1) (g:=B.multiplicity) (fun e _ => le e)
    simpa [size,nsum_const] using this
  change 3*A.length+6*B.length ≤ _ at cost
  change (A.real D).project.length+G.size D+G.size (fun e => D e && !F e) ≤ A.length at lossA
  exact ⟨(A.real D).project,(B.real D).project,by omega⟩

end ShortestCycleCover.Graph
