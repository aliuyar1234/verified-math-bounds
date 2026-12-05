import ShortestCycleCover.GeneralEars

namespace ShortestCycleCover

theorem Distribution.congr (D : Distribution α) {f g : α → Rat} (h : ∀ x ∈ D.outcomes, f x=g x) :
    D.mean f=D.mean g := Rat.le_antisymm (D.mono (fun x hx => (by rw [h x hx]; exact Rat.le_refl)))
      (D.mono (fun x hx => (by rw [h x hx]; exact Rat.le_refl)))

namespace Graph

/-- Adding loops at low-degree vertices supplies a cubic-expansion distribution
    without suppressing any original edge, even if that edge is itself a loop. -/
@[reducible] def addLoops (G : Graph) (vs : List G.Vertex) : Graph :=
  ⟨G.n,G.m+vs.length,Fin.addCases G.tail (fun i => vs[i]),Fin.addCases G.head (fun i => vs[i])⟩

theorem loops_cut (G : Graph) (vs : List G.Vertex) (S : G.Vertex → Bool) (f : (G.addLoops vs).Mask) :
    (G.addLoops vs).crossing f S=G.crossing (fun e => f (e.castAdd vs.length)) S := by
  unfold crossing size; simp only [← nsum_bool]
  change nsum (List.finRange (G.m+vs.length)) _=_
  rw [split_sum (m:=G.m) (n:=vs.length)]
  simp only [cut,Fin.addCases_left,Fin.addCases_right,Bool.xor_self,Bool.and_false,Bool.toNat_false,
    nsum_const,Nat.zero_mul,Nat.add_zero]

theorem loops_size (G : Graph) (vs : List G.Vertex) (S : G.Vertex → Bool) :
    (G.addLoops vs).size ((G.addLoops vs).cut S)=G.size (G.cut S) := by
  simpa only [crossing,Bool.true_and] using loops_cut G vs S (fun _ => true)

theorem loops_degree (G : Graph) (vs : List G.Vertex) (f : (G.addLoops vs).Mask) (v : G.Vertex) :
    (G.addLoops vs).degree f v=G.degree (fun e => f (e.castAdd vs.length)) v+
      2*nsum (List.finRange vs.length) (fun i => if f (i.natAdd G.m) then (decide (vs[i]=v)).toNat else 0) := by
  unfold degree
  change nsum (List.finRange (G.m+vs.length)) _=_
  rw [split_sum (m:=G.m) (n:=vs.length),← nsum_scale]
  simp only [addLoops,Fin.addCases_left,Fin.addCases_right]
  congr 1
  apply nsum_congr; intro i _; cases f (i.natAdd G.m) <;> simp <;> omega

theorem degree_two_omission {G : Graph} (F : G.Mask) (ef : G.Even F) (v : G.Vertex) (degree : G.wholeDegree v=2)
    (e : G.Edge) (hit : G.incident v e=true) : decide (G.degree F v=0)= !F e := by
  have pos (f : G.Mask) (h : f e=true) : 0<G.degree f v := by
    have hs := G.degree_hits_end h
    rcases (show G.tail e=v ∨ G.head e=v by simpa [incident] using hit) with a|a <;> simp_all
  have total := complement_degree F v
  change G.degree (complement F) v+G.degree F v=G.wholeDegree v at total
  have p := (even_iff_degree ..).mp ef v
  cases h : F e with
  | false =>
    have := pos (complement F) (by simp [complement,h])
    have zero : G.degree F v=0 := by omega
    simp [zero]
  | true => have := pos F h; simp [show G.degree F v≠0 by omega]

theorem factors_with_omissions (ed : Edmonds) (G : Graph) (br : G.Bridgeless) (minTwo : ∀ v, 2 ≤ G.wholeDegree v) :
    let n₂ := (G.vertices.filter (fun v => decide (G.wholeDegree v=2))).length
    ∃ (H : Graph) (D : Distribution H.Mask) (factor : H.Mask → G.Mask),
      (∀ M ∈ D.outcomes, G.Even (factor M) ∧ G.OddFiveAfter (factor M) ∧
        ∀ v, 3 ≤ G.wholeDegree v → 2 ≤ G.degree (factor M) v) ∧
      (∀ e, D.mean (fun M => indicator (factor M e))=2/3) ∧
      D.mean (fun M => (G.size (factor M):Rat))=2*(G.m:Rat)/3 ∧
      D.mean (fun M => ((G.vertices.filter (fun v => decide (G.degree (factor M) v=0))).length:Rat))=(n₂:Rat)/3 := by
  let low := G.vertices.filter (fun v => decide (G.wholeDegree v=2))
  let aug := G.addLoops low
  have min (v : aug.Vertex) : 3 ≤ aug.wholeDegree v := by
    have eq := G.loops_degree low (fun _ => true) v
    change aug.wholeDegree v=G.wholeDegree v+2*nsum (List.finRange low.length) (fun i => (decide (low[i]=v)).toNat) at eq
    by_cases two : G.wholeDegree v=2
    · have mem : v ∈ low := by simp [low,two]
      obtain ⟨i,hi,eqv⟩ := List.getElem_of_mem mem
      let j : Fin low.length := ⟨i,hi⟩
      have positive := nsum_member (List.mem_finRange j) (fun k : Fin low.length => (decide (low[k]=v)).toNat)
      change (decide (low[i]=v)).toNat ≤ _ at positive
      rw [eqv] at positive; simp only [decide_true,Bool.toNat_true] at positive; omega
    · have := minTwo v; change 3 ≤ aug.wholeDegree v; omega
  have bri : aug.Bridgeless := fun S => by rw [G.loops_size]; exact br S
  obtain ⟨H,D,f,valid,marg,_⟩ := spanning_factors ed aug bri min
  let factor := fun (M : H.Mask) (e : G.Edge) => f M (e.castAdd low.length)
  have good (M : H.Mask) (hm : M ∈ D.outcomes) : G.Even (factor M) ∧ G.OddFiveAfter (factor M) ∧
      ∀ v, 3 ≤ G.wholeDegree v → 2 ≤ G.degree (factor M) v := by
    obtain ⟨ef,odd,deg⟩ := valid M hm
    refine ⟨G.balanced_even _ (fun S => by rw [← G.loops_cut low S (f M)]; exact aug.even_balanced _ ef S),?_,?_⟩
    · intro S closed
      have extended : ∀ e, f M e=true → aug.cut S e=false := by
        refine Fin.addCases (fun e he => ?_) (fun i _ => ?_)
        · simpa [aug,addLoops,cut] using closed e he
        · simp [aug,cut]
      simpa only [aug,G.loops_size] using odd S extended
    · intro v high
      have notLow : v ∉ low := by simp [low]; omega
      have zero := nsum_zero (List.finRange low.length)
        (fun i => if f M (i.natAdd G.m) then (decide (low[i]=v)).toNat else 0) (by
          intro i _
          have ne : low[i]≠v := fun eq => notLow (eq ▸ List.getElem_mem i.isLt)
          cases f M (i.natAdd G.m) <;> first | rfl | exact congrArg Bool.toNat (decide_eq_false ne))
      have eq := G.loops_degree low (f M) v; rw [zero,Nat.mul_zero,Nat.add_zero] at eq
      exact eq ▸ deg v
  have marg' (e : G.Edge) : D.mean (fun M => indicator (factor M e))=2/3 := marg _
  have omitted (v : G.Vertex) : D.mean (fun M => indicator (decide (G.degree (factor M) v=0))) =
      (1/3)*indicator (decide (G.wholeDegree v=2)) := by
    by_cases two : G.wholeDegree v=2
    · obtain ⟨e,_,hit⟩ := incident_exists (G:=G) (fun _ => true) v (by change 0<G.wholeDegree v; omega)
      have eq (M : H.Mask) (hm : M ∈ D.outcomes) :
          indicator (decide (G.degree (factor M) v=0))=1+(-1)*indicator (factor M e) := by
        rw [degree_two_omission _ (good M hm).1 _ two _ hit]
        cases factor M e <;> simp [indicator] <;> grind
      rw [D.congr eq,Distribution.add,D.const,D.scale,marg']; simp [two,indicator]; grind
    · have eq (M : H.Mask) (hm : M ∈ D.outcomes) : indicator (decide (G.degree (factor M) v=0))=0 := by
        have h := (good M hm).2.2 v (by have := minTwo v; omega)
        simp [indicator,show G.degree (factor M) v≠0 by omega]
      rw [D.congr eq,D.const]; simp [two,indicator]
  refine ⟨H,D,factor,good,marg',?_,?_⟩
  · simp only [rat_size,Distribution.sum,marg',total_const,List.length_finRange]; grind
  · simp only [← total_indicator,Distribution.sum,omitted,total_scale]; grind

end Graph
end ShortestCycleCover
