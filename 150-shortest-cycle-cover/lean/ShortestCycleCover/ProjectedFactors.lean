import ShortestCycleCover.CubicExpansion
import ShortestCycleCover.Projection

namespace ShortestCycleCover.Graph

theorem Split.project_odd {G : Graph} (s : G.Split) (f : s.graph.Mask) (odd : s.graph.OddFiveAfter f) :
    G.OddFiveAfter (fun e => f e.castSucc) := by
  intro S closed
  let S' : s.graph.Vertex → Bool := Fin.lastCases (S s.vertex) S
  have link : s.graph.cut S' (Fin.last G.m)=false := by simp [cut,S']
  have old (e : G.Edge) : s.graph.cut S' e.castSucc=G.cut S e := by simpa [S'] using s.cross_old S' link e
  have closed' : ∀ i, f i=true → s.graph.cut S' i=false :=
    Fin.lastCases (fun _ => link) (fun e he => (old e).trans (closed e he))
  have eq := s.crossing_old S' link (fun _ => true) true
  have all : splitLabels s (fun _ => true) true=fun _ => true :=
    funext (Fin.lastCases (by simp [splitLabels]) (fun i => by simp [splitLabels]))
  rw [all] at eq
  have pair := odd S' closed'; simp only [crossing,Bool.true_and] at eq
  simpa [eq,S'] using pair

theorem Split.spanning {G : Graph} (s : G.Split) (f : s.graph.Mask) (ef : s.graph.Even f)
    (degree : ∀ u, 2 ≤ s.graph.degree f u) (v : G.Vertex) : 2 ≤ G.degree (fun e => f e.castSucc) v := by
  let F : G.Mask := fun e => f e.castSucc
  have parity := (even_iff_degree ..).mp (s.project_even f ef) v
  by_cases zero : G.degree F v=0
  · have off (e : G.Edge) (inc : G.tail e=v ∨ G.head e=v) : F e=false := by
      cases h : F e with
      | false => rfl
      | true =>
        have hit := G.degree_hits_end h
        rcases inc with ht|hh <;> simp_all
    have ll (x y : G.Vertex) : x.castSucc=y.castSucc ↔ x=y :=
      ⟨fun h => Fin.ext (congrArg (fun z : Fin (G.n+1) => z.val) h),fun h => h ▸ rfl⟩
    have ne (v : G.Vertex) : Fin.last G.n ≠ v.castSucc := by
      intro h; have := congrArg Fin.val h; change G.n=v.val at this; omega
    have term (e : G.Edge) : (if f e.castSucc then s.graph.incidences v.castSucc e.castSucc else 0)=0 := by
      cases h : f e.castSucc with
      | false => rfl
      | true =>
        have outside : ¬(G.tail e=v ∨ G.head e=v) := by
          intro inc; have z := off e inc; change f e.castSucc=false at z; simp_all
        cases a : s.moveTail e <;> cases b : s.moveHead e <;> simp_all [incidences,graph]
    have low := degree v.castSucc
    change 2 ≤ nsum (List.finRange (G.m+1)) (fun e => if f e then s.graph.incidences v.castSucc e else 0) at low
    rw [nsum_last,nsum_zero _ _ (fun e _ => term e)] at low
    simp only [incidences,graph,Fin.lastCases_last,ne,decide_false,Bool.toNat_false,Nat.add_zero,Nat.zero_add] at low
    cases last : f (Fin.last G.m) <;> by_cases self : s.vertex=v <;> simp_all
  · change G.degree F v%2=0 at parity
    change 2 ≤ G.degree F v; omega

theorem Expansion.real_edges {G H : Graph} {k} (x : Expansion G H k) :
    ∃ embed : G.Edge → H.Edge, (∀ i j, embed i=embed j → i=j) ∧
      (∀ f, H.Even f → G.Even (fun e => f (embed e))) ∧
      (∀ f, H.OddFiveAfter f → G.OddFiveAfter (fun e => f (embed e))) ∧
      (∀ f, H.Even f → (∀ v, 2 ≤ H.degree f v) → ∀ w, 2 ≤ G.degree (fun e => f (embed e)) w) := by
  induction x with
  | refl => exact ⟨id,fun _ _ h => h,fun _ h => h,fun _ h => h,fun _ _ h => h⟩
  | @step G H k s _ _ ih =>
    obtain ⟨embed,inj,ev,odd,d⟩ := ih
    refine ⟨fun e => embed e.castSucc,?_,fun f h => s.project_even _ (ev _ h),
      fun f h => s.project_odd _ (odd _ h),fun f h two => s.spanning _ (ev _ h) (d _ h two)⟩
    intro i j eq
    exact Fin.ext (congrArg (fun z : Fin (G.m+1) => z.val) (inj _ _ eq))

/-- A distribution on actual spanning even masks of the original graph. The
    outcome index remains the matching on the cubic expansion, so different
    matchings that project to the same mask retain their separate weights. -/
theorem spanning_factors (ed : Edmonds) (G : Graph) (br : G.Bridgeless) (minDeg : ∀ v, 3 ≤ G.wholeDegree v) :
    ∃ (H : Graph) (D : Distribution H.Mask) (factor : H.Mask → G.Mask),
      (∀ M ∈ D.outcomes, G.Even (factor M) ∧ G.OddFiveAfter (factor M) ∧ ∀ v, 2 ≤ G.degree (factor M) v) ∧
      (∀ e, D.mean (fun M => indicator (factor M e))=2/3) ∧
      D.mean (fun M => (G.size (factor M):Rat))=2*(G.m:Rat)/3 := by
  obtain ⟨H,expand,cubic,bridgeless⟩ := cubic_expansion G br minDeg
  obtain ⟨embed,_,ev,odd,degree⟩ := expand.real_edges
  obtain ⟨D,support,marginal⟩ := uniform_factors ed H cubic bridgeless
  let factor := fun (M : H.Mask) (e : G.Edge) => complement M (embed e)
  have marg (e : G.Edge) : D.mean (fun M => indicator (factor M e))=2/3 := by
    have comp (b : Bool) : indicator (!b)=1+(-1)*indicator b := by cases b <;> simp [indicator] <;> grind
    simp only [factor,complement,comp,Distribution.add,Distribution.scale,Distribution.const,marginal]; grind
  refine ⟨H,D,factor,?_,marg,?_⟩
  · intro M hm
    have deg (v : H.Vertex) : H.degree (complement M) v=2 := by
      have := complement_degree M v; have := cubic v; have := (support M hm).1 v; omega
    have even := (even_iff_degree ..).mpr (show ∀ v, H.degree (complement M) v%2=0 by simp [deg])
    exact ⟨ev _ even,odd _ (support M hm).2,degree _ even (fun v => Nat.le_of_eq (deg v).symm)⟩
  · simp only [rat_size,Distribution.sum,marg,total_const,List.length_finRange]; grind

end ShortestCycleCover.Graph
