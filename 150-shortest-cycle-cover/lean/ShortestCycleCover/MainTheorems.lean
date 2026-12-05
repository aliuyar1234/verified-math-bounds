import ShortestCycleCover.ComponentOffset
import ShortestCycleCover.CyclicBound
import ShortestCycleCover.WholeLog
import ShortestCycleCover.AdditiveBound
import ShortestCycleCover.GeneralRows
import ShortestCycleCover.PublishedPairs
import ShortestCycleCover.MergedCover

namespace ShortestCycleCover

open Graph

/-- The extra term is nonnegative by the ear residue inequality.
    The ear-count identity cancels the quotient component count k exactly. -/
theorem Ear.mixingIdentity (m n f d k r u o : Rat) (count : r=f-(n-d)+k) :
    (5/6)*(2*m-f/2-u/2)+(1/6)*(m+3*k+d-3+f/2-o/2)+(5*u+o-6*r)/12 =
      (11/6)*m-(5/6)*f+n/2-d/3-1/2 := by grind

theorem earRow (ed : Edmonds) (sz : SongZhuUnit) (ja : Jaeger) (G : Graph)
    (br : G.Bridgeless) (pos : 1≤G.m) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat)≤(29*(G.m:Rat)+(G.lowCount:Rat))/18-(G.degreeSurplus:Rat)/6-1/2 :=
  first_ear_row ed sz ja G br pos

/-- Inequality (2), allowing degree-two vertices, loops and disconnected graphs. -/
theorem projectionRow (ed : Edmonds) (lk : LukotkaPairedFlow) (sz : SongZhuUnit) (ja : Jaeger)
    (G : Graph) (br : G.Bridgeless) :
    ∃ C : G.Cover, IsShortest C ∧
      (C.length:Rat)≤(212*(G.m:Rat)+88*(G.lowCount:Rat)+59*(G.degreeSurplus:Rat))/135 :=
  second_projection_row ed lk.figure sz ja G br

/-- Minimum degree three, with the offset for the actual number of components. -/
theorem minimumDegreeThree (ed : Edmonds) (lk : LukotkaPairedFlow) (sz : SongZhuUnit) (ja : Jaeger)
    (G : Graph) (br : G.Bridgeless) (degree : ∀ v,3≤G.wholeDegree v) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat)≤(2347/1467)*(G.m:Rat)-(59/163)*(G.componentCount:Rat) :=
  minimum_degree_components ed lk.figure sz ja G br degree

/-- The cyclically four-edge-connected theorem uses only printed Lemma 19 and Edmonds. -/
theorem cyclicFour (ed : Edmonds) (lk : Lukotka19) (G : Graph) (c : G.Cubic)
    (br : G.Bridgeless) (cyclic : G.CyclicallyFourEdgeConnected) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat)≤(3877/2475)*(G.m:Rat) :=
  cyclic_four_bound ed lk G c br cyclic

/-- The additive estimate applies in particular to connected cubic graphs. -/
theorem cubicAdditive (ed : Edmonds) (lk : LukotkaPairedFlow) (G : Graph) (c : G.Cubic)
    (br : G.Bridgeless) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat)≤max (14*(G.m:Rat)/9) (212*(G.m:Rat)/135-1/3) :=
  cubic_additive_bound ed lk.figure G c br

/-- With k = 3g, the exponent in the cubed strict inequality is 39g−18. -/
theorem logarithmicSaving (ed : Edmonds) (sz : SongZhuSwitch) (ja : Jaeger) (G : Graph)
    (br : G.Bridgeless) (pos : 1≤G.m) :
    ∃ (C : G.Cover) (k : Nat), IsShortest C ∧ k+3*C.length=5*G.m ∧ 2≤k ∧
      2*G.m≤k*2^(4*k-6) ∧ G.m^3<2^(13*k-18) ∧
      (2≤G.m → G.m.log2+6≤4*k+(G.m.log2+1).log2) :=
  logarithmic_saving ed sz ja G br pos

/-- The comparison applies to any nonnegative logarithm. The integer version
    below also checks the exponent corresponding to the published bound. -/
theorem logarithmicComparison (x : Rat) (nonnegative : 0≤x) :
    x/42<(x+6)/13 ∧ (1/12 : Rat)=(7/2)*(1/42) := by constructor <;> grind

theorem songZhuComparison (ed : Edmonds) (sz : SongZhuSwitch) (ja : Jaeger) (G : Graph)
    (br : G.Bridgeless) (pos : 1≤G.m) :
    ∃ (C : G.Cover) (k : Nat), IsShortest C ∧ k+3*C.length=5*G.m ∧
      G.m^3<2^(13*k-18) ∧ G.m<2^(14*k) := by
  obtain ⟨C,k,short,deficit,_,_,strong,_⟩ := logarithmicSaving ed sz ja G br pos
  have monotone := Nat.pow_le_pow_right (by decide : 0<2) (show 13*k-18≤14*k by omega)
  have cube : G.m≤G.m^3 := by
    obtain ⟨u,h⟩ : ∃ u, G.m=u+1 := ⟨G.m-1,by omega⟩
    rw [h]; grind
  exact ⟨C,k,short,deficit,strong,by omega⟩

end ShortestCycleCover
