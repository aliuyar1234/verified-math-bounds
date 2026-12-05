import ShortestCycleCover.TiltMatching

namespace ShortestCycleCover.Cubic

/-- The four possibilities for the far end of an edge at an exterior vertex. -/
inductive SpokeEnd | exterior | other | low | high deriving DecidableEq

def SpokeEnd.chosen : SpokeEnd → Bool
  | .low | .high => true
  | _ => false

def SpokeEnd.value (receives : Bool) : SpokeEnd → Int
  | .exterior => 5
  | .other => if receives then 3 else 5
  | .low => 5
  | .high => 9

theorem exterior_table (a b c : SpokeEnd)
    (exclusive : a.chosen.toNat+b.chosen.toNat+c.chosen.toNat≤1)
    (clean : (a=.high ∨ b=.high ∨ c=.high) → a≠.exterior ∧ b≠.exterior ∧ c≠.exterior) :
    let receives := decide (a=.high ∨ b=.high ∨ c=.high)
    a.value receives+b.value receives+c.value receives=15 := by
  revert exclusive clean
  cases a <;> cases b <;> cases c <;> decide

end ShortestCycleCover.Cubic
namespace ShortestCycleCover.Graph
open Cubic

/-- Edge incidence charts use only an indexed pentagon rim, a link between
    pentagons, a spoke to an exterior vertex, or an exterior edge. -/
inductive PortEdge (P V : Type)
  | rim (p : P) (i : Fin 5)
  | link
  | spoke (p : P) (i : Fin 5) (outside : V)
  | exterior

def portEnd (center : P → Bool) : PortEdge P V → SpokeEnd
  | .spoke p i _ => if center p then (if i.val<2 then .low else .high) else .other
  | _ => .exterior

structure PortChart (G : Graph) (P : Type) where
  center : P → Bool
  shape : G.Edge → PortEdge P G.Vertex
  port : P → Fin 5 → G.Edge
  rim : P → Fin 5 → G.Edge
  rimShape : ∀ p i, shape (rim p i)=.rim p i
  portShape : ∀ p i, (∃ o, shape (port p i)=.spoke p i o) ∨ (center p=false ∧ shape (port p i)=.link)
  /-- Outside a selected clean pentagon each modified vertex meets only
      spokes. Disjoint selected neighborhoods give at most one chosen spoke. -/
  vertices : ∀ v,
    (∃ p i, (G.edges.filter (G.endParity v)).Perm [port p i,rim p i,rim p (prev i)]) ∨
    (∃ a b c, (G.edges.filter (G.endParity v)).Perm [a,b,c] ∧
      (∀ e ∈ [a,b,c], shape e=.exterior ∨ ∃ p i, shape e=.spoke p i v) ∧
      (let term := fun e => portEnd center (shape e)
       (term a).chosen.toNat+(term b).chosen.toNat+(term c).chosen.toNat≤1) ∧
      (let term := fun e => portEnd center (shape e)
       (term a=.high ∨ term b=.high ∨ term c=.high) →
         term a≠.exterior ∧ term b≠.exterior ∧ term c≠.exterior))

def PortChart.receiver {G : Graph} {P : Type} (x : PortChart G P) (v : G.Vertex) :=
  (G.edges.filter (G.endParity v)).any (fun e => decide (portEnd x.center (x.shape e)=SpokeEnd.high))

def PortChart.drop {G : Graph} {P : Type} (x : PortChart G P) (p : P) (i : Fin 5) :=
  match x.shape (x.port p i) with
  | .link => true
  | .spoke _ _ v => x.receiver v
  | _ => false

def PortChart.role {G : Graph} {P : Type} (x : PortChart G P) (e : G.Edge) : WeightRole :=
  match x.shape e with
  | .rim p i => if x.center p then .centerRim i else .otherRim (maskOf (x.drop p)) i
  | .link => .reduced
  | .spoke p i v => if x.center p then .centerSpoke i else (if x.receiver v then .reduced else .ordinary)
  | .exterior => .ordinary

theorem PortChart.port_units {G : Graph} {P : Type} (x : PortChart G P) (p : P) (i : Fin 5) :
    (x.role (x.port p i)).units =
      (if x.center p then centerSpoke i else noncenterSpoke (maskOf (x.drop p)) i) := by
  rcases x.portShape p i with ⟨o,sp⟩|⟨hc,ln⟩
  · cases h : x.center p <;> cases hr : x.receiver o <;>
      simp [role,drop,sp,h,hr,noncenterSpoke,maskOf_exact,WeightRole.units]
  · simp [role,drop,ln,hc,WeightRole.units,noncenterSpoke,maskOf_exact]

theorem int_sum_perm {xs ys : List α} (perm : xs.Perm ys) (f : α → Int) :
    (xs.map f).sum=(ys.map f).sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ left right => exact left.trans right

theorem PortChart.vertex_units {G : Graph} {P : Type} (x : PortChart G P) (v : G.Vertex) :
    ((G.edges.filter (G.endParity v)).map (fun e => (x.role e).units)).sum=15 := by
  rcases x.vertices v with ⟨p,i,h⟩|⟨a,b,c,h,shape,exclusive,clean⟩
  · rw [int_sum_perm h]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,x.port_units]
    cases hc : x.center p with
    | false =>
      simpa only [role,x.rimShape,hc,Bool.false_eq_true,↓reduceIte,WeightRole.units,Int.add_assoc] using
        (noncenter_weights (maskOf (x.drop p)) i).1
    | true =>
      simpa only [role,x.rimShape,hc,↓reduceIte,WeightRole.units,Int.add_assoc] using (center_weights i).1
  · let t := fun e => portEnd x.center (x.shape e)
    have receives : x.receiver v=decide (t a=.high ∨ t b=.high ∨ t c=.high) := by
      apply Bool.eq_iff_iff.mpr
      simp only [receiver,List.any_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨e,he,hh⟩
        rcases (show e=a ∨ e=b ∨ e=c by simpa using h.mem_iff.mp he) with rfl|rfl|rfl <;> simp_all [t]
      · rintro (ha|hb|hc)
        · exact ⟨a,h.mem_iff.mpr (by simp),ha⟩
        · exact ⟨b,h.mem_iff.mpr (by simp),hb⟩
        · exact ⟨c,h.mem_iff.mpr (by simp),hc⟩
    have unit (e : G.Edge) (he : e ∈ [a,b,c]) : (x.role e).units=(t e).value (x.receiver v) := by
      rcases shape e he with outside|⟨p,i,sp⟩
      · simp [t,role,outside,WeightRole.units,portEnd,SpokeEnd.value]
      · cases hc : x.center p <;> by_cases low : i.val<2 <;> cases r : x.receiver v <;>
          simp [t,role,sp,portEnd,hc,low,r,SpokeEnd.value,WeightRole.units,centerSpoke]
    rw [int_sum_perm h]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    rw [unit a (by simp),unit b (by simp),unit c (by simp),receives]
    simpa [Int.add_assoc] using exterior_table (t a) (t b) (t c) exclusive clean

theorem PortChart.vertex_sum {G : Graph} {P : Type} (x : PortChart G P) (v : G.Vertex) :
    total G.edges (fun e => weight (x.role e)*indicator (G.endParity v e))=1 := by
  rw [total_filter]
  have cast (xs : List G.Edge) :
      total xs (fun e => weight (x.role e))=(((xs.map (fun e => (x.role e).units)).sum:Int):Rat)/15 := by
    induction xs with
    | nil => simp only [total_nil,List.map_nil,List.sum_nil]; push_cast; grind
    | cons a xs ih =>
      change weight (x.role a)+total xs (fun e => weight (x.role e))=_
      rw [ih]; simp only [List.map_cons,List.sum_cons,weight]; push_cast; grind
  rw [cast,x.vertex_units]; push_cast; grind

/-- The matching vector is computed from the unweighted incidence chart.
    Every odd cut of size at least five receives total weight at least one. -/
theorem PortChart.matchings {G : Graph} {P : Type} (x : PortChart G P)
    (ed : Edmonds) (c : G.Cubic) (br : G.Bridgeless) (tri : G.TrivialThreeCuts) :
    ∃ D : Distribution G.Mask, (∀ M ∈ D.outcomes, G.Matching M ∧ G.OddFiveAfter (complement M)) ∧
      ∀ e, D.mean (fun M => indicator (M e))=weight (x.role e) := by
  let y := fun e => weight (x.role e)
  have floor (e : G.Edge) : 1/5 ≤ y e := by
    have h : (3:Rat) ≤ ((x.role e).units:Rat) := by exact_mod_cast (x.role e).floor
    dsimp [y,weight]; grind
  have frac : G.fractional y := by
    refine ⟨fun e => by have := floor e; grind,x.vertex_sum,?_⟩
    intro S odd
    by_cases small : G.size (G.cut S)=3
    · obtain ⟨v,hv⟩ := tri S small; rw [hv,x.vertex_sum]; exact Rat.le_refl
    · have hbr := br S; have hand := cubic_cut c S
      have five : 5 ≤ G.size (G.cut S) := by omega
      have h := total_mono (xs:=G.edges.filter (G.cut S)) (f:=fun _ => 1/5) (g:=y) (fun e _ => floor e)
      rw [total_const] at h; rw [total_filter]
      have hsize : (5:Rat) ≤ ((G.edges.filter (G.cut S)).length:Rat) := by exact_mod_cast five
      grind
  have order := cubic_order c
  obtain ⟨D,support,marginal⟩ := ed.decompose G y (cubic_loopless c br) (by omega) frac
  refine ⟨D,fun M hm => ⟨(support M hm).1,tight_cut_factors c br D y support marginal ?_ M hm⟩,marginal⟩
  intro S hs
  obtain ⟨v,hv⟩ := tri S hs
  simp only [hv,Rat.mul_comm (indicator _) (y _)]
  exact x.vertex_sum v

end ShortestCycleCover.Graph
