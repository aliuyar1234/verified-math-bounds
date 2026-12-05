import ShortestCycleCover.ThreadFlows
import ShortestCycleCover.EarFlows
import ShortestCycleCover.MinDegThree

namespace ShortestCycleCover.MinDeg

/-- Counts local to a quotient vertex in a nontrivial group. A selected
pentagon has five ports and cannot lose a published small-circuit discount. -/
structure MergedVertex where
  selected : Bool
  owned : Nat
  incident : Nat
  lost : Nat
  charge : owned ≤ incident
  ports : selected=true → incident ≤ 5
  nonowner : selected=false → owned=0
  discount : lost ≤ if selected then 0 else 2

def selectedCount (vs : List MergedVertex) := (vs.filter MergedVertex.selected).length

theorem group_from_incidence (vs : List MergedVertex) (marked : Nat)
    (nontrivial : 2 ≤ vs.length) (hasPentagon : 1 ≤ selectedCount vs)
    (assigned : nsum vs MergedVertex.owned=marked)
    (ends : nsum vs MergedVertex.incident=2*marked) :
    marked ≤ 5*(vs.length-1) ∧ nsum vs MergedVertex.lost+(vs.length-1) ≤ 3*(vs.length-1) := by
  have count : nsum vs (fun v => v.selected.toNat)=selectedCount vs := nsum_bool .. 
  have owners := nsum_mono (xs:=vs) (f:=MergedVertex.owned) (g:=fun v => 5*v.selected.toNat) (by
    intro v _; have := v.charge
    cases h : v.selected <;> first | simp [v.nonowner h] | simpa using Nat.le_trans v.charge (v.ports h))
  rw [nsum_scale,count,assigned] at owners
  have allsel (eq : selectedCount vs=vs.length) (v : MergedVertex) (hv : v ∈ vs) : v.selected=true := by
    have parts (ls : List MergedVertex) :
        (ls.filter MergedVertex.selected).length + (ls.filter (fun v => !v.selected)).length=ls.length := by
      induction ls with
      | nil => rfl
      | cons a xs ih => cases h : a.selected <;> simp [h] <;> omega
    have hp := parts vs
    change (vs.filter MergedVertex.selected).length=vs.length at eq
    cases he : v.selected with
    | true => rfl
    | false =>
      have mem : v ∈ vs.filter (fun v => !v.selected) := List.mem_filter.mpr ⟨hv,by simp [he]⟩
      have := List.length_pos_of_mem mem; omega
  have endpoints (eq : selectedCount vs=vs.length) : 2*marked ≤ 5*vs.length := by
    have h := nsum_mono (xs:=vs) (f:=MergedVertex.incident) (g:=fun _ => 5) (fun v hv => v.ports (allsel eq v hv))
    rwa [ends,nsum_const] at h
  have lost := nsum_mono (xs:=vs) (f:=fun v => v.lost+2*v.selected.toNat) (g:=fun _ => 2) (by
    intro v _; have := v.discount; cases h : v.selected <;> simp_all)
  rw [nsum_add,nsum_scale,count,nsum_const] at lost
  have part : selectedCount vs ≤ vs.length := List.length_filter_le _ _
  let g : MergedGroup := ⟨vs.length,selectedCount vs,marked,nsum vs MergedVertex.lost,
    nontrivial,hasPentagon,part,owners,endpoints,by omega⟩
  exact ⟨group_rank g,group_saving g⟩

end ShortestCycleCover.MinDeg
namespace ShortestCycleCover.Graph

/-- If at least one internal pentagon edge is artificial, the contracted real
    remainder has at most four edges. Its real zero count can be reduced to zero. -/
theorem repair_marked_pentagon (sz : SongZhuUnit) (G : Graph) (C D : G.Mask)
    (q : G.Flow) (inside : ∀ e, D e=true → C e=true)
    (circ : (G.collapse D).Circuit (surviving C D))
    (short : G.size (surviving C D) ≤ 4) :
    ∃ t : G.Flow, sameOutside C q t ∧ zeros (surviving C D) t=0 := by
  let R := surviving C D
  obtain ⟨a,ext,hz⟩ := sz.improve _ _ (projectFlow D q) circ
  obtain ⟨t,agree⟩ := G.lift_flow D a
  have support (e : G.Edge) (he : D e=false) : t.support e=a.support e := by
    simp [Flow.support,(agree e he).1,(agree e he).2]
  refine ⟨t,?_,?_⟩
  · intro e he
    have d : D e=false := by have := inside e; cases h : D e <;> simp_all
    have hs := ext e (by simp [surviving,he]); exact hs.trans (support e d).symm
  · have eq := zeros_of_support (G:=G) (H:=G.collapse D) rfl R R t a (fun _ => rfl) (by
      intro e he; exact support _ (by have := Bool.and_eq_true _ _ |>.mp he; simpa using this.2))
    change 4*zeros (G:=G.collapse D) R a+1 ≤ G.size R at hz
    change G.size R ≤ 4 at short
    change zeros R t=0; omega

/-- Marginals of the same matching distribution control both the number of
    factor edges after subdivision and the omitted degree-two vertices. -/
theorem factor_means {G : Graph} (D : Distribution G.Mask)
    (marginal : ∀ e, D.mean (fun M => indicator (M e))=1/3)
    (w extra : G.Edge → Rat) :
    D.mean (fun M => total G.edges (fun e => w e*indicator (!(M e))))=(2/3)*total G.edges w ∧
    D.mean (fun M => total G.edges (fun e => extra e*indicator (M e)))=(1/3)*total G.edges extra := by
  have comp (b : Bool) : indicator (!b)=1+(-1)*indicator b := by cases b <;> simp [indicator] <;> grind
  have mcomp (e : G.Edge) : D.mean (fun M => indicator (!(M e)))=2/3 := by
    simp only [comp,Distribution.add,Distribution.scale,Distribution.const,marginal]; grind
  simp only [Distribution.sum,Distribution.scale,mcomp,marginal]
  constructor <;> rw [← total_scale] <;> apply congrArg (total G.edges) <;> funext e <;> grind

end ShortestCycleCover.Graph
