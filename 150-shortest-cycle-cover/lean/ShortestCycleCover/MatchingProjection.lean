import ShortestCycleCover.MarkedMatching
import ShortestCycleCover.ProjectedB
import ShortestCycleCover.SelectedRepairs

namespace ShortestCycleCover.Graph

/-- Both projected covers are constructed for the very same matching.
    The inequality is integral so every matching- and palette-weight can
    subsequently be averaged without rounding. -/
theorem matching_projection (fig : LukotkaFigure) (sz : SongZhuUnit) (H : Graph)
    (c : H.Cubic) (br : H.Bridgeless) (D : H.Mask) (forest : H.Forest D) (o : DummyOwnership H D)
    (ps : List H.Mask) (nd : ps.Nodup) (all : ∀ P,P ∈ ps ↔ H.IsolatedPentagon P)
    (M : H.Mask) (matching : H.Matching M) (odd : H.OddFiveAfter (complement M))
    (extra : List (H.core D).Edge) (L : Nat) (minimal : ∀ C : (H.core D).Cover,L≤C.length+nsum extra C.multiplicity) :
    let ns := ps.filter (fun P => selects P M)
    let marked := ns.filter (fun P => decide (0<H.size (o.internal P)))
    45*L+45*H.size D+15*H.size (fun e => D e && M e)+30*marked.length+6*nsum ns (fun P => H.size (o.leaves P))+15*nsum extra (fun i => (M ((H.realEdges D).get i)).toNat)≤
      70*H.m+30*ns.length+105*extra.length := by
  let F := complement M
  let ns := ps.filter (fun P => selects P M)
  let marked := ns.filter (fun P => decide (0<H.size (o.internal P)))
  let T := o.marked ns
  have valid (P : H.Mask) : P ∈ ns ↔ H.IsFactorPentagon F P := by
    simp only [ns,List.mem_filter,all,selects_iff,IsFactorPentagon,F,complement,Bool.not_eq_true']
  have ndN : ns.Nodup := List.filter_sublist.nodup nd
  have deg (v : H.Vertex) : H.degree F v=2 := by
    have d := complement_degree M v; have := c v; have := matching v; change H.degree (complement M) v=2; omega
  have ef := (H.even_iff_degree F).mpr (by simp [deg])
  obtain ⟨z⟩ := factor_quotient H F
  obtain ⟨data,groups,apart,excluded,figure⟩ := fig.table H F ef c br deg odd z ns ndN valid
  let sel := selectedNode z ns
  obtain ⟨sub,proper,owned,capacity⟩ := o.marked_geometry c matching z deg ns (fun P h => (valid P).mp h)
  have noReserve (g) (hg : g ∈ groups) (v) (hv : v ∈ OriginalDiscount.vertices g) : sel v=false := by
    cases h : sel v with
    | false => rfl
    | true =>
      have mem := (selected_node_iff z ns _).mp h
      exact False.elim (excluded g hg v hv ((valid _).mp mem).1)
  have hB := projected_B z deg D T sub data.q data.exterior groups apart sel noReserve proper owned capacity extra L minimal
  have markedProperties (P : H.Mask) (hp : P ∈ marked) :
      H.IsolatedPentagon P ∧ Submask P F ∧ ∃ e,P e=true ∧ D e=true := by
    obtain ⟨hn,pos⟩ := List.mem_filter.mp hp
    obtain ⟨is,subP⟩ := (valid P).mp hn
    have yes := (List.mem_filter.mp hn).2
    exact ⟨is,subP,o.rim_dummy c is.1 matching odd yes (of_decide_eq_true pos)⟩
  obtain ⟨A,edgeA,hA⟩ := selected_projection_A sz H D F forest ef data marked (List.filter_sublist.nodup ndN) markedProperties
  let A0 := coverA F ef data.q data.exterior
  let zero := fun P : H.Mask => decide (zeros P data.q=0)
  have few : (marked.filter zero).length ≤ (ns.filter zero).length :=
    (List.filter_sublist.filter _).length_le
  let base := H.m+nsum (List.finRange z.n) (fun v => H.size (z.part v)/2)+3*z.n
  let values := nsum groups OriginalDiscount.value
  have eqX := o.marked_size c ns ndN (fun P hp => ((valid P).mp hp).1)
  have eqM : (fun e => D e && !F e)=(fun e => D e && M e) := by funext e; simp [F,complement]
  rw [eqM] at hA
  change A.length+H.size D+H.size (fun e => D e && M e)+2*marked.length≤A0.length+2*(marked.filter zero).length at hA
  change 5*L+5*H.size D+H.size T+5*values≤5*base+10*extra.length at hB
  change 3*(A0.length+2*(ns.filter zero).length)+6*base≤14*H.m+6*ns.length+6*values at figure
  change H.size T=_ at eqX
  have minA := minimal A
  have unit (i : (H.core D).Edge) : A.multiplicity i+(M ((H.realEdges D).get i)).toNat≤3 := by
    have bound := edgeA i
    change A.multiplicity i≤2+(!(M ((H.realEdges D).get i))).toNat at bound
    have single (b : Bool) (n : Nat) (u : n≤2+(!b).toNat) : n+b.toNat≤3 := by
      cases b <;> simp_all
    exact single _ _ bound
  have copies := nsum_mono (xs:=extra) (fun i _ => unit i)
  rw [nsum_add,nsum_const] at copies
  change 45*L+45*H.size D+15*H.size (fun e => D e && M e)+30*marked.length+6*nsum ns (fun P => H.size (o.leaves P))+15*nsum extra (fun i => (M ((H.realEdges D).get i)).toNat)≤70*H.m+30*ns.length+105*extra.length
  omega

end ShortestCycleCover.Graph
