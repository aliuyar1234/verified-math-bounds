import ShortestCycleCover.Components
import ShortestCycleCover.CubicCyc4

namespace ShortestCycleCover

theorem total_filter (xs : List α) (p : α → Bool) (f : α → Rat) :
    total xs (fun x => f x * Graph.indicator (p x)) = total (xs.filter p) f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h,Graph.indicator] at ih ⊢ <;> grind

theorem total_perm {xs ys : List α} (perm : xs.Perm ys) (f : α → Rat) : total xs f = total ys f := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [total_cons]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem nsum_perm {xs ys : List α} (perm : xs.Perm ys) (f : α → Nat) : nsum xs f=nsum ys f := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [nsum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

namespace Cubic

inductive WeightRole
  | centerRim (v : Fin 5) | centerSpoke (v : Fin 5)
  | otherRim (mask : Fin 32) (v : Fin 5) | otherSpoke (mask : Fin 32) (v : Fin 5)
  | ordinary | reduced | raised

def WeightRole.units : WeightRole → Int
  | .centerRim v => Cubic.centerRim v
  | .centerSpoke v => Cubic.centerSpoke v
  | .otherRim m v => noncenterRim m v
  | .otherSpoke m v => noncenterSpoke m v
  | .ordinary => 5 | .reduced => 3 | .raised => 9

theorem WeightRole.floor (w : WeightRole) : 3 ≤ w.units := by
  cases w with
  | centerRim v => exact (center_weights v).2.2
  | centerSpoke v => exact (center_weights v).2.1
  | otherRim m v => exact (noncenter_weights m v).2.1
  | otherSpoke m v => exact (noncenter_weights m v).2.2
  | ordinary | reduced | raised => decide

inductive VertexRole
  | center (v : Fin 5) | other (mask : Fin 32) (v : Fin 5) | ordinary | receiver

def VertexRole.star : VertexRole → List WeightRole
  | .center v => [.centerSpoke v,.centerRim v,.centerRim (prev v)]
  | .other m v => [.otherSpoke m v,.otherRim m v,.otherRim m (prev v)]
  | .ordinary => [.ordinary,.ordinary,.ordinary]
  | .receiver => [.raised,.reduced,.reduced]

def weight (w : WeightRole) : Rat := (w.units:Rat)/15

theorem star_sum (v : VertexRole) : total v.star weight=1 := by
  cases v with
  | ordinary | receiver => simp only [VertexRole.star,total_cons,total_nil,weight,WeightRole.units]; grind
  | center v =>
    have h := (center_weights v).1
    have eq : (centerSpoke v:Rat)+(centerRim v:Rat)+(centerRim (prev v):Rat)=15 := by exact_mod_cast h
    simp only [VertexRole.star,total_cons,total_nil,weight,WeightRole.units]; grind
  | other m v =>
    have h := (noncenter_weights m v).1
    have eq : (noncenterSpoke m v:Rat)+(noncenterRim m v:Rat)+(noncenterRim m (prev v):Rat)=15 := by exact_mod_cast h
    simp only [VertexRole.star,total_cons,total_nil,weight,WeightRole.units]; grind

end Cubic
namespace Graph

/-- On bridgeless cubic graphs this is the three-cut condition used by the
    cyclically four-edge-connected argument. -/
def TrivialThreeCuts (G : Graph) := ∀ S, G.size (G.cut S)=3 → ∃ v, G.cut S=G.endParity v

def TiltStars (G : Graph) (role : G.Edge → Cubic.WeightRole) :=
  ∀ v, ∃ t : Cubic.VertexRole, (((G.edges.filter (G.endParity v)).map (fun e => Cubic.weight (role e))).Perm (t.star.map Cubic.weight))

theorem tilted_distribution (ed : Edmonds) (G : Graph) (c : G.Cubic) (br : G.Bridgeless)
    (trivial : G.TrivialThreeCuts) (role : G.Edge → Cubic.WeightRole) (stars : G.TiltStars role) :
    let y := fun e => Cubic.weight (role e)
    ∃ D : Distribution G.Mask, (∀ M ∈ D.outcomes, G.Matching M ∧ G.OddFiveAfter (complement M)) ∧
      ∀ e, D.mean (fun M => indicator (M e))=y e := by
  let y := fun e => Cubic.weight (role e)
  have floor (e : G.Edge) : 1/5 ≤ y e := by
    have h : (3:Rat) ≤ ((role e).units:Rat) := by exact_mod_cast (role e).floor
    dsimp [y,Cubic.weight]; grind
  have vertex (v : G.Vertex) : total G.edges (fun e => y e*indicator (G.endParity v e))=1 := by
    rw [total_filter]
    obtain ⟨t,ht⟩ := stars v
    have h := total_perm ht (fun x => x)
    have unit := Cubic.star_sum t
    simpa [total,List.map_map,Function.comp_def,y] using (h.trans (by simpa [total,List.map_map,Function.comp_def] using unit))
  have frac : G.fractional y := by
    refine ⟨fun e => by have := floor e; grind,vertex,?_⟩
    intro S odd
    have hand := cubic_cut c S
    by_cases small : G.size (G.cut S)=3
    · obtain ⟨v,hv⟩ := trivial S small; rw [hv,vertex]; exact Rat.le_refl
    · have hbr := br S
      have five : 5 ≤ G.size (G.cut S) := by omega
      have h := total_mono (xs:=G.edges.filter (G.cut S)) (f:=fun _ => 1/5) (g:=y) (fun e _ => floor e)
      rw [total_const] at h; rw [total_filter]
      have hsize : (5:Rat) ≤ ((G.edges.filter (G.cut S)).length:Rat) := by exact_mod_cast five
      grind
  have order := cubic_order c
  obtain ⟨D,support,marginal⟩ := ed.decompose G y (cubic_loopless c br) (by omega) frac
  refine ⟨D,fun M hm => ⟨(support M hm).1,tight_cut_factors c br D y support marginal ?_ M hm⟩,marginal⟩
  intro S hs
  obtain ⟨v,hv⟩ := trivial S hs
  simp only [hv,Rat.mul_comm (indicator _) (y _)]
  exact vertex v

def selects {G : Graph} (P M : G.Mask) : Bool := G.edges.all (fun e => !P e || !M e)

theorem selects_iff {G : Graph} (P M : G.Mask) :
    selects P M=true ↔ ∀ e, P e=true → M e=false := by
  simp [selects,List.all_eq_true,List.mem_finRange]; grind

theorem crossing_star {G : Graph} (c : G.Cubic) (br : G.Bridgeless) (M : G.Mask) (v : G.Vertex) :
    G.degree M v=nsum (G.edges.filter (G.endParity v)) (fun e => (M e).toNat) := by
  have h (xs : List G.Edge) :
      nsum xs (fun e => if M e then (decide (G.tail e=v)).toNat+(decide (G.head e=v)).toNat else 0) =
      nsum (xs.filter (G.endParity v)) (fun e => (M e).toNat) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have loops := cubic_loopless c br a
      by_cases l : G.tail a=v <;> by_cases r : G.head a=v <;> cases h : M a <;>
        simp_all [endParity,cut]
  exact h _

/-- Geometry of the five spokes, recorded as actual lists of edge IDs. -/
structure FiveSpokes (G : Graph) (P : G.Mask) where
  side : G.Vertex → Bool
  port : Fin 5 → G.Edge
  odd : (G.vertices.filter side).length%2=1
  border : (G.edges.filter (G.cut side)).Perm ((List.finRange 5).map port)
  atRim : ∀ i, ∃ v a b, P a=true ∧ P b=true ∧
    (G.edges.filter (G.endParity v)).Perm [a,b,port i]

theorem FiveSpokes.selected_port {G : Graph} {P M : G.Mask} (s : FiveSpokes G P)
    (c : G.Cubic) (br : G.Bridgeless) (m : G.Matching M) (inFactor : selects P M=true)
    (i : Fin 5) : M (s.port i)=true := by
  obtain ⟨v,a,b,ha,hb,ports⟩ := s.atRim i
  have h := m v
  rw [crossing_star c br,nsum_perm ports] at h
  have na := (selects_iff ..).mp inFactor a ha
  have nb := (selects_iff ..).mp inFactor b hb
  simp only [nsum_cons,nsum_nil,na,nb,Bool.toNat_false,Nat.zero_add,Nat.add_zero] at h
  exact Bool.toNat_eq_one.mp h

theorem FiveSpokes.cross_count {G : Graph} {P : G.Mask} (s : FiveSpokes G P) (M : G.Mask) :
    G.crossing M s.side=nsum (List.finRange 5) (fun i => (M (s.port i)).toNat) := by
  have filterCount (xs : List G.Edge) : (xs.filter (fun e => M e && G.cut s.side e)).length =
      nsum (xs.filter (G.cut s.side)) (fun e => (M e).toNat) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => cases m : M a <;> cases h : G.cut s.side a <;> simp [m,h,ih] <;> omega
  change (G.edges.filter _).length = _
  rw [filterCount,nsum_perm s.border]; simp [nsum,List.map_map,Function.comp_def]

theorem FiveSpokes.probability {G : Graph} {P : G.Mask} (s : FiveSpokes G P)
    (c : G.Cubic) (br : G.Bridgeless) (D : Distribution G.Mask) (y : G.Edge → Rat)
    (valid : ∀ M ∈ D.outcomes, G.Matching M)
    (marginal : ∀ e, D.mean (fun M => indicator (M e))=y e) :
    let π := D.mean (fun M => indicator (selects P M))
    (∀ i, π ≤ y (s.port i)) ∧ 4*π+1 ≤ total (List.finRange 5) (fun i => y (s.port i)) := by
  dsimp only
  constructor
  · intro i
    rw [← marginal]
    apply D.mono; intro M hm
    have h := s.selected_port c br (valid M hm) (i:=i)
    cases e : selects P M <;> cases m : M (s.port i) <;> simp_all [indicator] <;> grind
  · have row (M : G.Mask) (hm : M ∈ D.outcomes) :
        4*indicator (selects P M)+1 ≤ total (List.finRange 5) (fun i => indicator (M (s.port i))) := by
      have p := regular_cut (valid M hm) s.side
      have odd := s.odd
      rw [s.cross_count] at p
      have eq (b : Bool) : (b.toNat:Rat)=indicator b := by cases b <;> rfl
      have cast := rat_nsum (List.finRange 5) (fun i => (M (s.port i)).toNat)
      simp only [eq] at cast
      cases he : selects P M with
      | false =>
        have low : 1 ≤ nsum (List.finRange 5) (fun i => (M (s.port i)).toNat) := by omega
        have r : (1:Rat) ≤ _ := (show (1:Rat) ≤ (nsum (List.finRange 5) (fun i => (M (s.port i)).toNat):Rat) by exact_mod_cast low)
        rw [show indicator false=0 from rfl, ← cast]; grind
      | true =>
        have allports := s.selected_port c br (valid M hm) he
        simp only [allports,indicator,↓reduceIte,total_const,List.length_finRange]; grind
    have h := D.mono row
    simp only [Distribution.add, Distribution.scale, Distribution.const, Distribution.sum, marginal] at h
    exact h

end Graph
end ShortestCycleCover
