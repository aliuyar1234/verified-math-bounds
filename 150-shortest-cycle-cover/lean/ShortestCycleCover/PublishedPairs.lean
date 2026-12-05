import ShortestCycleCover.SmallCircuitAccounts
import ShortestCycleCover.PhysicalCounts
import ShortestCycleCover.ThreadClasses

namespace ShortestCycleCover.Graph

def pairedType {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (q : H.Flow) (v : Fin z.n) :=
  H.size (z.part v)=5 ∧ ¬H.IsolatedPentagon (z.part v) ∧ 0<zeros (z.part v) q

/-- The non-isolated pentagons containing a zero are the published type P₂.
    Their disjoint assigned blocks each have two pentagons and omit a color
    on the external matching boundary. These fields contain no cover costs. -/
structure PublishedPairs {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (q : H.Flow) where
  mate : (v : Fin z.n) → pairedType z q v → Fin z.n
  five : ∀ v h,H.size (z.part (mate v h))=5
  nonisolated : ∀ v h,¬H.IsolatedPentagon (z.part (mate v h))
  separate : ∀ v w hv hw, v≠w → ∀ i ∈ [v,mate v hv], i ∉ [w,mate w hw]
  missing : ∀ v h, ∃ a : Color, a≠(false,false) ∧ ∀ e,
    z.graph.cut (nodeSet (Q:=z.graph) [v,mate v h]) e=true → label q e≠a

structure LukotkaPairedFlow where
  good : ∀ (H : Graph) (F : H.Mask), H.Cubic → H.Bridgeless → (∀ v,H.degree F v=2) →
    H.OddFiveAfter F → ∀ z : FactorQuotient H F, ∃ data : GoodFlowData H F, Nonempty (PublishedPairs z data.q)

theorem FactorQuotient.distinct_parts {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (reg : ∀ v,H.degree F v=2)
    (i j : Fin z.n) (eq : z.part i=z.part j) : i=j := by
  obtain ⟨e,he⟩ := (H.size_positive_iff _).mp (z.circuit reg i).1
  have hj := (congrFun eq e).symm.trans he
  have a : z.atVertex (H.tail e)=i := of_decide_eq_true (((Bool.and_eq_true _ _).mp he).2)
  have b : z.atVertex (H.tail e)=j := of_decide_eq_true (((Bool.and_eq_true _ _).mp hj).2)
  exact a.symm.trans b

theorem FactorQuotient.selected_perm {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (reg : ∀ v,H.degree F v=2)
    (ns : List H.Mask) (nd : ns.Nodup) (valid : ∀ P,P ∈ ns ↔ H.IsFactorPentagon F P) :
    (((List.finRange z.n).filter (selectedNode z ns)).map z.part).Perm ns := by
  classical
  have unique : (((List.finRange z.n).filter (selectedNode z ns)).map z.part).Nodup := (List.filter_sublist.nodup (List.nodup_finRange z.n)).map z.part
    (fun i j ne eq => ne (z.distinct_parts reg i j eq))
  apply (List.perm_ext_iff_of_nodup unique nd).mpr; intro P; constructor
  · intro h; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h; exact (selected_node_iff z ns _).mp (List.mem_filter.mp hi).2
  · intro member; obtain ⟨iso,within⟩ := (valid P).mp member
    obtain ⟨i,eq⟩ := z.identify reg iso.1.1 within
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,(selected_node_iff z ns i).mpr (eq ▸ member)⟩,eq.symm⟩

theorem PublishedPairs.figure {H : Graph} {F : H.Mask} {z : FactorQuotient H F} {data : GoodFlowData H F}
    (pairs : PublishedPairs z data.q) (c : H.Cubic) (reg : ∀ v,H.degree F v=2) (odd : H.OddFiveAfter F)
    (ef : H.Even F) (ns : List H.Mask) (nd : ns.Nodup) (valid : ∀ P,P ∈ ns ↔ H.IsFactorPentagon F P) :
    ∃ gs : List (OriginalDiscount z data.q),
      gs.Pairwise (fun a b => ∀ v ∈ a.vertices,v ∉ b.vertices) ∧
      (∀ g ∈ gs,∀ v ∈ g.vertices,¬H.IsolatedPentagon (z.part v)) ∧
      let A := coverA F ef data.q data.exterior
      let Z := ns.filter (fun P => decide (zeros P data.q=0))
      3*(A.length+2*Z.length)+6*(H.m+nsum (List.finRange z.n) (fun v => H.size (z.part v)/2)+3*z.n)≤
        14*H.m+6*ns.length+6*nsum gs OriginalDiscount.value := by
  classical
  let ℓ := fun v => H.size (z.part v)
  let zero := fun v => zeros (z.part v) data.q
  let tiny := fun v => ℓ v ∈ [2,4,6]
  let dirty := pairedType z data.q
  let need := fun v => decide (tiny v ∨ dirty v)
  let ids := List.finRange z.n
  let idsNeeded := ids.filter need
  let group := fun v => if h : tiny v then Classical.choose (short_discount z c reg data v h)
    else if dirtyAt : dirty v then
      let color := Classical.choose (pairs.missing v dirtyAt)
      let missing := Classical.choose_spec (pairs.missing v dirtyAt)
      OriginalDiscount.missing [v,pairs.mate v dirtyAt] ⟨v,by simp⟩ [color] (by simp)
        (by
          intro a ha
          have eq : a=color := by simpa using ha
          exact eq ▸ missing.1) (show 1≤2 from by decide)
        (by
          intro a ha
          have eq : a=color := by simpa using ha
          exact eq ▸ missing.2)
    else OriginalDiscount.missing [v] ⟨v,by simp⟩ [] (by simp) (by simp) (by decide) (by simp)
  have tinyInfo (v) (small : tiny v) : (group v).vertices=[v] ∧ (if ℓ v=2 then 2 else 1)≤(group v).value := by
    unfold group; rw [dite_eq_left small]; exact Classical.choose_spec (short_discount z c reg data v small)
  have dirtyInfo (v) (d : dirty v) : (group v).vertices=[v,pairs.mate v d] ∧ (group v).value=1 := by
    have notSmall : ¬tiny v := by have five := d.1; simp [tiny,ℓ,five]
    simp [group,notSmall,d,OriginalDiscount.vertices,OriginalDiscount.value]
  have info (v : Fin z.n) (h : v ∈ idsNeeded) : tiny v ∨ dirty v := of_decide_eq_true (List.mem_filter.mp h).2
  have notFive (v : Fin z.n) (s : tiny v) : ℓ v≠5 := by
    have lits : ℓ v=2 ∨ ℓ v=4 ∨ ℓ v=6 := by simpa [tiny] using s
    omega
  have apart : (idsNeeded.map group).Pairwise (fun a b => ∀ u ∈ a.vertices,u ∉ b.vertices) := by
    apply List.pairwise_map.mpr; apply List.Pairwise.imp_of_mem _ (List.filter_sublist.nodup (List.nodup_finRange _))
    intro v w hv hw ne
    rcases info v hv with vs|vd <;> rcases info w hw with ws|wd
    · simp [(tinyInfo _ vs).1,(tinyInfo _ ws).1,ne]
    · rw [(tinyInfo _ vs).1,(dirtyInfo _ wd).1] 
      intro u hu hin
      have uv : u=v := by simpa using hu
      subst u
      rcases (show v=w ∨ v=pairs.mate w wd by simpa using hin) with eq|eq
      · exact ne eq
      · exact notFive _ vs (eq ▸ pairs.five w wd)
    · rw [(dirtyInfo _ vd).1,(tinyInfo _ ws).1]
      intro u hu eq; have same : u=w := by simpa using eq
      rcases (show u=v ∨ u=pairs.mate v vd by simpa using hu) with a|a
      · exact ne (a.symm.trans same)
      · exact notFive w ws ((same.symm.trans a) ▸ pairs.five v vd)
    · rw [(dirtyInfo _ vd).1,(dirtyInfo _ wd).1]; exact pairs.separate v w vd wd ne
  have excl (g : OriginalDiscount z data.q) (h : g ∈ idsNeeded.map group) (u) (mem : u ∈ g.vertices) :
      ¬H.IsolatedPentagon (z.part u) := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    rcases info v hv with small|d
    · rw [(tinyInfo _ small).1] at mem; have eq : u=v := by simpa using mem
      subst u; exact fun iso => notFive _ small iso.1.2
    · rw [(dirtyInfo _ d).1] at mem
      rcases (show u=v ∨ u=pairs.mate v d by simpa using mem) with rfl|rfl
      · exact d.2.1
      · exact pairs.nonisolated v d
  let sel := selectedNode z ns
  have nodeType (v : Fin z.n) : sel v=true ↔ H.IsolatedPentagon (z.part v) := by
    rw [show sel v=selectedNode z ns v from rfl,selected_node_iff,valid]
    exact ⟨And.left,fun is => ⟨is,fun _ h => ((Bool.and_eq_true _ _).mp h).1⟩⟩
  let free := fun v => sel v && decide (zero v=0)
  have cost (v : Fin z.n) : zero v+(free v).toNat+ℓ v/2+3 ≤
      ℓ v+(sel v).toNat+(if need v then (group v).value else 0) := by
    have fac : H.FactorCircuit F (z.part v) := ⟨z.circuit reg v,fun _ h => ((Bool.and_eq_true _ _).mp h).1⟩
    have gen : 4*zero v≤ℓ v := data.generic _ fac
    have nz : 0<ℓ v := fac.1.1
    have oddSizes := z.no_short_odd c reg odd v
    change ℓ v≠1 ∧ ℓ v≠3 at oddSizes
    have strict (h : ℓ v=4 ∨ ℓ v=8) : 4*zero v<ℓ v := data.small _ fac (by change ℓ v ∈ [4,8,12,16]; rcases h with h|h <;> simp [h])
    cases selected : sel v with
    | true =>
      have five : ℓ v=5 := ((nodeType v).mp selected).1.2
      simp only [free,selected,Bool.true_and,Bool.toNat_true]
      by_cases good : zero v=0 <;> simp [good] <;> omega
    | false =>
      simp only [free,selected,Bool.false_and,Bool.toNat_false,Nat.add_zero]
      by_cases isTiny : tiny v
      · have take : need v=true := decide_eq_true (Or.inl isTiny)
        simp only [take,↓reduceIte]; have paid := (tinyInfo v isTiny).2
        rcases (show ℓ v=2 ∨ ℓ v=4 ∨ ℓ v=6 by simpa [tiny] using isTiny) with h|h|h
        · simp only [h,↓reduceIte] at paid; omega
        · have := strict (Or.inl h); simp [h] at paid; omega
        · simp [h] at paid; omega
      · by_cases isFive : ℓ v=5
        · by_cases good : zero v=0
          · omega
          · have d : dirty v := ⟨isFive,fun p => Bool.noConfusion (selected.symm.trans ((nodeType v).mpr p)),show 0<zero v from by omega⟩
            have take : need v=true := decide_eq_true (Or.inr d)
            simp only [take,↓reduceIte]; have := (dirtyInfo _ d).2; omega
        · have nots : ℓ v≠2 ∧ ℓ v≠4 ∧ ℓ v≠6 := by simpa [tiny] using isTiny
          by_cases eight : ℓ v=8
          · have := strict (Or.inr eight); omega
          · omega
  let gs := idsNeeded.map group
  have sum := nsum_mono (xs:=ids) (fun v _ => cost v)
  simp only [nsum_add,nsum_const,← sum_filter] at sum
  have credits : nsum idsNeeded (fun v => (group v).value)=nsum gs OriginalDiscount.value := (nsum_map_values ..).symm
  have counts := z.selected_perm reg ns nd valid
  have selected : nsum ids (fun v => (sel v).toNat)=ns.length := by simpa [nsum_bool] using counts.length_eq
  have frees : nsum ids (fun v => (free v).toNat)=(ns.filter (fun P => decide (zeros P data.q=0))).length := by
    have eq := nsum_perm counts (fun P => (decide (zeros P data.q=0)).toNat)
    rw [nsum_map_values,sum_filter,nsum_bool ns] at eq
    rw [← eq]; apply nsum_congr; intro v _
    cases h : sel v <;> simp [free,zero,h,sel] at *
  have zeros : nsum ids zero=zeros F data.q := z.part_costs (fun e => !data.q.support e)
  have lengths : nsum ids ℓ=H.size F := by
    have h := z.part_costs (fun _ => true)
    simpa [usedOn,ids,ℓ] using h
  have ord := H.total_degree F
  have fn : H.degree F=(fun _ => 2) := funext reg
  rw [fn,nsum_const,List.length_finRange] at ord
  have cards := cubic_order c
  have len := coverA_length F ef data.q data.exterior
  have idn : ids.length=z.n := List.length_finRange
  change nsum ids zero+nsum ids (fun v => (free v).toNat)+nsum ids (fun v => ℓ v/2)+3*ids.length ≤
    nsum ids ℓ+nsum ids (fun v => (sel v).toNat)+nsum idsNeeded (fun v => (group v).value) at sum
  rw [credits,selected,frees,zeros,lengths,idn] at sum
  refine ⟨gs,apart,excl,?_⟩
  change 3*((coverA F ef data.q data.exterior).length+2*(ns.filter _).length)+6*(H.m+nsum ids (fun v => ℓ v/2)+3*z.n)≤_
  omega

theorem LukotkaPairedFlow.figure (lk : LukotkaPairedFlow) : LukotkaFigure where
  table H F ef c br reg odd z ns nd valid := by
    obtain ⟨data,⟨pairs⟩⟩ := lk.good H F c br reg odd z
    obtain ⟨gs,apart,exc,cost⟩ := pairs.figure c reg odd ef ns nd valid
    exact ⟨data,gs,apart,exc,cost⟩

end ShortestCycleCover.Graph
