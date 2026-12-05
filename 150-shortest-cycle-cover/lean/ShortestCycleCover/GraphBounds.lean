import ShortestCycleCover.FactorBounds
import ShortestCycleCover.TiltCover

namespace ShortestCycleCover.Graph

/-- Structural data in the connected non-circuit branch. The simultaneous
marginals concern the distribution of projected factor/ear descriptions. -/
structure CoreGeometry (G : Graph) where
  n₂ : Nat
  surplus : Nat
  high : Nat
  positive : 1 ≤ high
  degreeTwo : n₂ ≤ G.m
  handshake : 3*G.n+surplus=2*G.m+n₂
  coreDegree : 3*high+surplus=2*(G.m-n₂)
  factors : Distribution (EarFactor G)
  meanF : factors.mean (fun f => (f.factorSize:Rat))=2*(G.m:Rat)/3
  meanD : factors.mean (fun f => (f.omitted:Rat))=(n₂:Rat)/3
  circuits : List (ThreadCircuit G)
  disjoint : DisjointCircuits G circuits
  sizeLimit : ∀ c ∈ circuits, c.geometry.j ≤ high
  odd : G.OddFiveAfter (earUnion (circuits.map ThreadCircuit.mask))
  large : 2*G.m ≤ 3*G.size (earUnion (circuits.map ThreadCircuit.mask))

theorem log_of_core_geometry (sz : SongZhuThreads) (ja : Jaeger) (G : Graph) (geo : CoreGeometry G) :
    ∃ C : G.Cover, IsShortest C ∧ 3*C.length ≤ 5*G.m ∧
      2*G.m ≤ (5*G.m-3*C.length)*2^(4*(5*G.m-3*C.length)-6) := by
  obtain ⟨C,shortest,deficit,fromCover⟩ := graph_thread_cover sz ja geo.circuits geo.disjoint geo.high
    geo.sizeLimit geo.odd geo.large
  have hh : 3*(G.n:Rat)+(geo.surplus:Rat)=2*(G.m:Rat)+(geo.n₂:Rat) := by exact_mod_cast geo.handshake
  obtain ⟨A,_,ear⟩ := ear_factor_bound sz.toSongZhuUnit ja geo.factors (geo.n₂:Rat) (geo.surplus:Rat) (by grind) geo.meanF geo.meanD
  have comp : (C.length:Rat) ≤ (A.length:Rat) := by exact_mod_cast shortest A
  have nat : 18*C.length+3*geo.surplus+9 ≤ 29*G.m+geo.n₂ := by
    exact_mod_cast (show 18*(C.length:Rat)+3*(geo.surplus:Rat)+9 ≤ 29*(G.m:Rat)+(geo.n₂:Rat) by grind)
  have := geo.degreeTwo
  exact ⟨C,shortest,deficit,LogSaving.core_implicit _ _ geo.high (G.m-geo.n₂) geo.surplus
    geo.positive fromCover geo.coreDegree (by omega)⟩

structure OptimalComponent where
  G : Graph
  C : G.Cover
  shortest : IsShortest C
  deficit : 3*C.length ≤ 5*G.m
  implicitBound : 2*G.m ≤ (5*G.m-3*C.length)*2^(4*(5*G.m-3*C.length)-6)

def empty : Graph := ⟨0,0,Fin.elim0,Fin.elim0⟩

def emptyCover : empty.Cover := ⟨fun _ => false,fun _ => false,fun _ => false,
  empty.even_empty,empty.even_empty,empty.even_empty,Fin.elim0⟩

def OptimalComponent.emptyGraph : OptimalComponent := ⟨empty,emptyCover,fun _ => Nat.zero_le _,
  Nat.le_refl _,Nat.zero_le _⟩

def OptimalComponent.join (a b : OptimalComponent) : OptimalComponent where
  G := a.G.union b.G
  C := unionCover a.C b.C
  shortest := union_shortest a.shortest b.shortest
  deficit := by rw [union_length]; change 3*_ ≤ 5*(a.G.m+b.G.m); have := a.deficit; have := b.deficit; omega
  implicitBound := by
    rw [union_length]
    change 2*(a.G.m+b.G.m) ≤ (5*(a.G.m+b.G.m)-3*(a.C.length+b.C.length))*2^_
    let k := fun x : OptimalComponent => 5*x.G.m-3*x.C.length
    have h := LogSaving.component_sum [a,b] (fun x => x.G.m) k (fun x _ => x.implicitBound)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at h
    have eq : 5*(a.G.m+b.G.m)-3*(a.C.length+b.C.length)=k a+k b := by
      have := a.deficit; have := b.deficit; dsimp [k]; omega
    change 2*(a.G.m+b.G.m) ≤ (5*(a.G.m+b.G.m)-3*(a.C.length+b.C.length))*
      2^(4*(5*(a.G.m+b.G.m)-3*(a.C.length+b.C.length))-6)
    rw [eq]; exact h

def OptimalComponent.unions (xs : List OptimalComponent) : OptimalComponent :=
  xs.foldr OptimalComponent.join OptimalComponent.emptyGraph

theorem OptimalComponent.union_bound (xs : List OptimalComponent) (pos : 1 ≤ (unions xs).G.m) :
    let a := unions xs
    IsShortest a.C ∧ 2*a.G.m ≤ (5*a.G.m-3*a.C.length)*2^(4*(5*a.G.m-3*a.C.length)-6) ∧
      a.G.m^3 < 2^(13*(5*a.G.m-3*a.C.length)-18) := by
  let a := unions xs
  exact ⟨a.shortest,a.implicitBound,LogSaving.strict_power _ _ pos a.implicitBound⟩

theorem circuit_component (G : Graph) (deg : ∀ v, G.degree (fun _ => true) v=2) :
    ∃ a : OptimalComponent, a.G=G := by
  obtain ⟨C,h,shortest⟩ := even_graph_length G ((even_iff_degree ..).mpr (by simp [deg]))
  refine ⟨⟨G,C,shortest,by omega,?_⟩,rfl⟩
  have eq : 5*G.m-3*C.length=2*G.m := by omega
  rw [eq]; exact LogSaving.pure_circuit _

theorem general_component (sz : SongZhuThreads) (ja : Jaeger) (G : Graph) (g : CoreGeometry G) :
    ∃ a : OptimalComponent, a.G=G := by
  obtain ⟨C,shortest,gap,implicitBound⟩ := log_of_core_geometry sz ja G g
  exact ⟨⟨G,C,shortest,gap,implicitBound⟩,rfl⟩

end ShortestCycleCover.Graph
