import ShortestCycleCover.TiltMatching

namespace ShortestCycleCover

theorem total_map (xs : List α) (f : α → β) (g : β → Rat) :
    total (xs.map f) g=total xs (fun x => g (f x)) := by simp [total,List.map_map,Function.comp_def]

theorem total_append (xs ys : List α) (f : α → Rat) :
    total (xs++ys) f=total xs f+total ys f := by
  induction xs with
  | nil => simp only [List.nil_append,total_nil]; grind
  | cons a xs ih => simp only [List.cons_append,total_cons,ih]; grind

theorem total_flatMap (xs : List α) (f : α → List β) (g : β → Rat) :
    total (xs.flatMap f) g=total xs (fun a => total (f a) g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,total_append,total_cons,ih]

theorem total_replicate (n : Nat) (a : α) (f : α → Rat) :
    total (List.replicate n a) f=(n:Rat)*f a := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ,total_cons,ih]; push_cast; grind

theorem total_indicator (xs : List α) (f : α → Bool) :
    total xs (fun x => Graph.indicator (f x))=((xs.filter f).length:Rat) := by
  rw [← nsum_bool,rat_nsum]
  congr 1; funext x; cases f x <;> rfl

namespace Graph

/-- An incidence description of the layout constructed in R2 section 3.
    The edges and masks belong to the same graph as the resulting cover. -/
structure TiltLayout (G : Graph) where
  pentagons : List G.Mask
  distinct : pentagons.Nodup
  complete : ∀ P, P ∈ pentagons ↔ G.IsolatedPentagon P
  geometry : ∀ P, P ∈ pentagons → FiveSpokes G P
  port : G.Mask → Fin 5 → G.Edge
  samePort : ∀ P h, (geometry P h).port=port P
  center : G.Mask → Bool
  role : G.Edge → Cubic.WeightRole
  stars : G.TiltStars role
  centerPort : ∀ P ∈ pentagons, center P=true → ∀ i, role (port P i)=.centerSpoke i
  interPentagon : Nat
  outsideOutside : Nat
  crossings : Nat
  insideCount : 5*pentagons.length=2*interPentagon+crossings
  outsideCount : 3*G.n=15*pentagons.length+crossings+2*outsideOutside
  /-- Dirty pentagons are charged to endpoints of impermissible edges.
      Clean pentagons are partitioned by the first chosen center blocking them. -/
  spoiledByLink : Nat
  spoiledOutside : Nat
  clusters : List Nat
  classified : pentagons.length ≤ spoiledByLink+spoiledOutside+clusters.sum
  linkEndpoints : spoiledByLink ≤ 2*interPentagon
  dirtyEndpoints : spoiledOutside ≤ 4*outsideOutside
  clusterBound : ∀ k ∈ clusters, k ≤ 11
  clusterCenters : clusters.length=(pentagons.filter center).length
  receivers : Nat
  ordinary : Nat
  /-- An inter-pentagon edge occurs twice among the spokes. A modified outside
      star occurs as one raised spoke and two lowered spokes. -/
  changes : ((pentagons.flatMap (fun P => (List.finRange 5).map (port P))).map
      (fun e => (role e).units-5)).Perm
      (List.replicate (2*interPentagon) (-2) ++
       (List.replicate receivers ([4,-2,-2] : List Int)).flatten ++ List.replicate ordinary 0)

def TiltLayout.spokeWeight {G : Graph} (t : TiltLayout G) (P : G.Mask) : Rat :=
  total (List.finRange 5) (fun i => Cubic.weight (t.role (t.port P i)))

theorem TiltLayout.total_spokes {G : Graph} (t : TiltLayout G) :
    total t.pentagons t.spokeWeight = (5/3)*(t.pentagons.length:Rat)-(4/15)*t.interPentagon := by
  let debit := fun x : Int => (x:Rat)/15
  have perm := total_perm t.changes debit
  have blocks (r : Nat) : total (List.replicate r ([4,-2,-2] : List Int)).flatten debit=0 := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [List.replicate_succ,List.flatten_cons,total_append,ih]
      simp only [total_cons,total_nil,debit]; grind
  simp only [total_append,total_replicate,blocks,total_map,total_flatMap] at perm
  have single (e : G.Edge) : debit ((t.role e).units-5) = Cubic.weight (t.role e)+(-(1/3)) := by
    unfold debit Cubic.weight; push_cast; grind
  simp only [single,total_add,total_const,List.length_finRange] at perm
  change _ = _ at perm
  dsimp [debit] at perm; push_cast at perm
  unfold spokeWeight
  grind

theorem TiltLayout.center_count {G : Graph} (t : TiltLayout G) :
    t.pentagons.length ≤ 11*(t.pentagons.filter t.center).length+2*t.interPentagon+4*t.outsideOutside := by
  have bound := nsum_mono (f:=fun k => k) (g:=fun _ => 11) t.clusterBound
  rw [nsum_const, t.clusterCenters] at bound
  have eq : nsum t.clusters (fun k => k)=t.clusters.sum := by simp [nsum]
  rw [eq] at bound
  have := t.classified; have := t.linkEndpoints; have := t.dirtyEndpoints; omega

theorem TiltLayout.mean {G : Graph} (t : TiltLayout G) (c : G.Cubic) (br : G.Bridgeless)
    (D : Distribution G.Mask) (valid : ∀ M ∈ D.outcomes, G.Matching M)
    (hy : ∀ e, D.mean (fun M => indicator (M e))=Cubic.weight (t.role e)) :
    total t.pentagons (fun P => D.mean (fun M => indicator (selects P M))) ≤
      (t.pentagons.length:Rat)/6-(t.interPentagon:Rat)/15-((t.pentagons.filter t.center).length:Rat)/30 := by
  let π := fun P : G.Mask => D.mean (fun M => indicator (selects P M))
  have one (P : G.Mask) (h : P ∈ t.pentagons) :
      π P ≤ (1/4)*t.spokeWeight P+(-(1/4))+(-(1/30))*indicator (t.center P) := by
    have ⟨single,five⟩ := (t.geometry P h).probability c br D _ valid hy
    rw [t.samePort P h] at single five
    change 4*π P+1 ≤ t.spokeWeight P at five
    cases hc : t.center P with
    | false => rw [show indicator false=0 from rfl]; grind
    | true =>
      have s := single 0
      rw [t.centerPort P h hc] at s
      have low : Cubic.weight (.centerSpoke 0)=1/3 := by
        change ((5:Int):Rat)/15=1/3; grind
      rw [low] at s
      have sum : t.spokeWeight P=37/15 := by
        unfold spokeWeight; simp only [t.centerPort P h hc]
        change total [0,1,2,3,4] (fun i => Cubic.weight (.centerSpoke i)) = 37/15
        change (5:Rat)/15+(5/15+(9/15+(9/15+(9/15+0))))=37/15
        grind
      rw [sum,show indicator true=1 from rfl]; change π P ≤ _ at s; grind
  have agg := total_mono one
  simp only [total_add,total_scale,total_const,total_indicator,t.total_spokes] at agg
  change total t.pentagons π ≤ _
  grind

theorem lukotka_mean (lk : Lukotka19) (G : Graph) (c : G.Cubic) (br : G.Bridgeless)
    (ps : List G.Mask) (distinct : ps.Nodup) (complete : ∀ P, P ∈ ps ↔ G.IsolatedPentagon P)
    (D : Distribution G.Mask) (valid : ∀ M ∈ D.outcomes, G.Matching M ∧ G.OddFiveAfter (complement M)) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤
      14*(G.m:Rat)/9+(2/3)*total ps (fun P => D.mean (fun M => indicator (selects P M))) := by
  have per (M : G.Mask) (hm : M ∈ D.outcomes) :
      ∃ C : G.Cover, 9*C.length ≤ 14*G.m+6*(ps.filter (fun P => selects P M)).length := by
    obtain ⟨m,odd⟩ := valid M hm
    have deg (v : G.Vertex) : G.degree (complement M) v=2 := by
      have := complement_degree M v; have := c v; have := m v; omega
    apply lk.cover G _ c br deg odd _ (List.filter_sublist.nodup distinct)
    intro P; simp only [List.mem_filter,complete,selects_iff,IsFactorPentagon,complement,Bool.not_eq_true']
  obtain ⟨M,hm⟩ := D.nonempty
  obtain ⟨initial,_⟩ := per M hm
  obtain ⟨C,shortest⟩ := shortest_exists initial
  refine ⟨C,shortest,?_⟩
  have each (M : G.Mask) (hm : M ∈ D.outcomes) :
      (C.length:Rat) ≤ (14/9)*(G.m:Rat)+(2/3)*total ps (fun P => indicator (selects P M)) := by
    obtain ⟨other,h⟩ := per M hm
    have := shortest other
    have n : 9*C.length ≤ 14*G.m+6*(ps.filter (fun P => selects P M)).length := by omega
    have r : 9*(C.length:Rat) ≤ 14*(G.m:Rat)+6*((ps.filter (fun P => selects P M)).length:Rat) := by exact_mod_cast n
    rw [total_indicator]; grind
  have h := D.mono each
  simp only [Distribution.const,Distribution.add,Distribution.scale,Distribution.sum] at h; grind

theorem cyclic_four_of_layout (ed : Edmonds) (lk : Lukotka19) (G : Graph)
    (c : G.Cubic) (br : G.Bridgeless) (small : G.TrivialThreeCuts) (t : TiltLayout G) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (3877/2475)*(G.m:Rat) := by
  obtain ⟨D,support,hy⟩ := tilted_distribution ed G c br small t.role t.stars
  obtain ⟨C,shortest,cost⟩ := lukotka_mean lk G c br t.pentagons t.distinct t.complete D support
  have probs := t.mean c br D (fun M hm => (support M hm).1) hy
  have inc := Cubic.incidence _ _ _ _ _ t.insideCount t.outsideCount
  have hinc : 20*(t.pentagons.length:Rat)+2*(t.outsideOutside:Rat)=3*(G.n:Rat)+2*(t.interPentagon:Rat) := by exact_mod_cast inc
  have hcen : (t.pentagons.length:Rat) ≤ 11*((t.pentagons.filter t.center).length:Rat)+2*(t.interPentagon:Rat)+4*(t.outsideOutside:Rat) := by exact_mod_cast t.center_count
  have count := Cubic.pentagon_mean (t.pentagons.length:Rat) (t.interPentagon:Rat) (t.outsideOutside:Rat)
    (G.n:Rat) ((t.pentagons.filter t.center).length:Rat) _ (by grind) (by grind) probs
  refine ⟨C,shortest,Cubic.cyclic_coefficient _ _ _ _ _ _ ?_ ?_ ?_ count cost⟩
  · exact_mod_cast Nat.zero_le _
  · exact_mod_cast Nat.zero_le _
  · exact_mod_cast cubic_order c

end Graph
end ShortestCycleCover
