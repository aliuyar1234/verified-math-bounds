import ShortestCycleCover.ProjectedCovers
import ShortestCycleCover.Palette

namespace ShortestCycleCover.Graph

@[reducible] def subdivide (G : Graph) (e : G.Edge) : Graph where
  n := G.n+1
  m := G.m+1
  tail := Fin.lastCases (Fin.last G.n) (fun i => (G.tail i).castSucc)
  head := Fin.lastCases (G.head e).castSucc (fun i => if i=e then Fin.last G.n else (G.head i).castSucc)

def prolong {G : Graph} (e : G.Edge) (F : G.Mask) : (G.subdivide e).Mask := Fin.lastCases (F e) F

theorem nsum_last {n : Nat} (f : Fin (n+1) → Nat) :
    nsum (List.finRange (n+1)) f=nsum (List.finRange n) (fun i => f i.castSucc)+f (Fin.last n) := by
  unfold nsum
  rw [List.finRange_succ_last,List.map_append,List.sum_append]
  simp [List.map_map,Function.comp_def]

/-- Every old degree is preserved. The new vertex has selected degree zero or two. -/
theorem subdivision_degrees (G : Graph) (e : G.Edge) (F : G.Mask) :
    (∀ v, (G.subdivide e).degree (prolong e F) v.castSucc=G.degree F v) ∧
    (G.subdivide e).degree (prolong e F) (Fin.last G.n)=2*(F e).toNat := by
  have ll (x y : G.Vertex) : x.castSucc=y.castSucc ↔ x=y :=
    ⟨fun h => Fin.ext (congrArg (fun z : Fin (G.n+1) => z.val) h),fun h => h ▸ rfl⟩
  have neq (x : G.Vertex) : x.castSucc≠Fin.last G.n := by
    intro h; have := congrArg (fun z : Fin (G.n+1) => z.val) h
    change x.val=G.n at this; omega
  have rneq (x : G.Vertex) := Ne.symm (neq x)
  constructor
  · intro v
    let extra := fun i : G.Edge => if F i then (decide (G.head i=v)).toNat else 0
    let base := fun i : G.Edge => if F i then (decide (G.tail i=v)).toNat+
      (decide ((if i=e then Fin.last G.n else (G.head i).castSucc)=v.castSucc)).toNat else 0
    have split (i : G.Edge) : (if F i then (decide (G.tail i=v)).toNat+(decide (G.head i=v)).toNat else 0) =
        base i + (if e=i then extra i else 0) := by
      by_cases h : i=e <;> cases b : F i <;> simp_all [base,extra] <;> grind
    unfold degree
    change nsum (List.finRange (G.m+1)) _ = nsum G.edges _
    rw [nsum_last]
    simp only [subdivide,prolong,Fin.lastCases_castSucc,Fin.lastCases_last,ll,rneq,decide_false,Bool.toNat_false,Nat.zero_add]
    change nsum G.edges base+extra e=nsum G.edges _
    simp only [split,nsum_add,nsum_pick _ (List.nodup_finRange _) e,List.mem_finRange,↓reduceIte]
  · unfold degree
    change nsum (List.finRange (G.m+1)) _=_
    rw [nsum_last]
    simp only [subdivide,prolong,Fin.lastCases_castSucc,Fin.lastCases_last,neq,decide_false,Bool.toNat_false,
      decide_true,Bool.toNat_true,Nat.zero_add,Nat.add_zero]
    have eq (i : G.Edge) : (if F i then (decide ((if i=e then Fin.last G.n else (G.head i).castSucc)=Fin.last G.n)).toNat else 0) =
        (if e=i then (F i).toNat else 0) := by
      by_cases h : i=e <;> cases b : F i <;> simp_all <;> grind
    simp only [eq,nsum_pick _ (List.nodup_finRange _) e,List.mem_finRange,↓reduceIte]
    cases F e <;> decide

theorem subdivision_even {G : Graph} (e : G.Edge) (F : G.Mask) (even : G.Even F) :
    (G.subdivide e).Even (prolong e F) := by
  obtain ⟨old,last⟩ := G.subdivision_degrees e F
  apply (even_iff_degree ..).mpr
  exact Fin.lastCases (by rw [last]; omega) (fun v => by rw [old]; exact (even_iff_degree ..).mp even v)

def Cover.subdivide {G : Graph} (C : G.Cover) (e : G.Edge) : (G.subdivide e).Cover where
  red := prolong e C.red
  green := prolong e C.green
  blue := prolong e C.blue
  red_even := subdivision_even e _ C.red_even
  green_even := subdivision_even e _ C.green_even
  blue_even := subdivision_even e _ C.blue_even
  covers := Fin.lastCases (by simpa [prolong] using C.covers e) (fun i => by simpa [prolong] using C.covers i)

theorem Cover.subdivision_length {G : Graph} (C : G.Cover) (e : G.Edge) :
    (C.subdivide e).length=C.length+C.multiplicity e := by
  change nsum (List.finRange (G.m+1)) _=_
  rw [nsum_last]; simp [Cover.subdivide,Cover.multiplicity,prolong]; rfl

/-- Pruning replaces a real matching edge only by blue (multiplicity one). -/
def exteriorMultiplicity (a : Color) : Nat := 2*a.1.toNat+a.2.toNat

theorem matching_palette_cost (x y : Bool) (nz : (x || y)=true) :
    nsum (List.finRange 6) (fun i => exteriorMultiplicity (shuffle i (x,y)))=12 := by
  have all : ∀ x y : Bool, (x || y)=true →
      nsum (List.finRange 6) (fun i => exteriorMultiplicity (shuffle i (x,y)))=12 := by decide
  exact all x y nz

theorem pruned_palette_cost {Q : Graph} (q : Q.Flow) (e : Q.Edge) (nz : q.support e=true)
    (out : Fin 6 → Q.Flow) (pruned : ∀ i, PrunedFrom (palette q i) (out i)) :
    nsum (List.finRange 6) (fun i => exteriorMultiplicity (label (out i) e)) ≤ 12 := by
  have base := matching_palette_cost (q.fst e) (q.snd e) nz
  have h : nsum (List.finRange 6) (fun i => exteriorMultiplicity (label (out i) e)) ≤
      nsum (List.finRange 6) (fun i => exteriorMultiplicity (shuffle i (label q e))) := by
    apply nsum_mono
    intro i _
    rcases pruned i e with same|blue
    · rw [same,palette_label]; exact Nat.le_refl _
    · rw [blue]
      have h : ∀ i : Fin 6, ∀ x y : Bool, (x || y)=true →
          exteriorMultiplicity blueColor ≤ exteriorMultiplicity (shuffle i (x,y)) := by decide
      exact h i _ _ nz
  exact Nat.le_trans h (Nat.le_of_eq base)

theorem subdivision_budget {G : Graph} (D : Distribution G.Mask) (e : G.Edge)
    (marginal : D.mean (fun M => indicator (M e))=1/3) (A B : G.Mask → Rat)
    (inA : ∀ M ∈ D.outcomes, A M ≤ 3+(-1)*indicator (M e))
    (inB : ∀ M ∈ D.outcomes, B M ≤ 2) :
    D.mean A ≤ 8/3 ∧ (1/3)*D.mean A+(2/3)*D.mean B ≤ 20/9 := by
  have a := D.mono inA; have b := D.mono inB
  simp only [Distribution.add,Distribution.scale,Distribution.const,marginal] at a b
  constructor <;> grind

end ShortestCycleCover.Graph
