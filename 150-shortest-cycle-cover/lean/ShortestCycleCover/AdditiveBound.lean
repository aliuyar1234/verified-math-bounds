import ShortestCycleCover.ProjectedB
import ShortestCycleCover.IsolatedPentagons

namespace ShortestCycleCover.Graph

theorem graph_empty_forest (G : Graph) : G.Forest (fun _ => false) := by
  intro f sub _ i; cases h : f i with
  | false => rfl
  | true => exact False.elim (Bool.noConfusion (sub i h))

theorem empty_rep (G : Graph) (v : G.Vertex) : G.activeRep (fun _ => false) v=true := by
  have zero : G.degree (fun _ => false) v=0 := nsum_zero _ _ (by simp)
  exact decide_eq_true ((untouched_rep (fun _ => false) v zero v).mpr rfl)

theorem from_empty_core (H : Graph) (A : (H.core (fun _ => false)).Cover) : ∃ C : H.Cover,C.length=A.length := by
  obtain ⟨C,equal,_⟩ := core_cover_on_original (G:=H) (H:=H) id (fun _ _ h => h) (fun _ h => h) (fun _ => false) (fun _ => rfl) (fun e _ => ⟨e,rfl⟩) A
  exact ⟨C,equal⟩

theorem original_factor_event (fig : LukotkaFigure) (H : Graph) (c : H.Cubic) (br : H.Bridgeless)
    (F : H.Mask) (reg : ∀ v,H.degree F v=2) (odd : H.OddFiveAfter F)
    (ns : List H.Mask) (nd : ns.Nodup) (valid : ∀ P,P ∈ ns ↔ H.IsFactorPentagon F P)
    (L : Nat) (minimal : ∀ C : H.Cover,L≤C.length) :
    9*L+18*(decide (0<ns.length)).toNat≤14*H.m+6*ns.length := by
  let E : H.Mask := fun _ => false
  let bonus := decide (0<ns.length)
  have ef := (H.even_iff_degree F).mpr (by simp [reg])
  obtain ⟨z⟩ := factor_quotient H F
  obtain ⟨data,gs,apart,excluded,figure⟩ := fig.table H F ef c br reg odd z ns nd valid
  have free (on : bonus=true) : ∃ v, z.graph.activeRep E v=true ∧ ∀ g ∈ gs,v ∉ g.vertices := by
    have pos : 0<ns.length := of_decide_eq_true on
    have some : ∃ P,P ∈ ns := by cases h : ns with
                                 | nil => simp [h] at pos
                                 | cons P ps => exact ⟨P,by simp⟩
    obtain ⟨P,mem⟩ := some; obtain ⟨is,within⟩ := (valid P).mp mem
    obtain ⟨v,eq⟩ := z.identify reg is.1.1 within
    exact ⟨v,z.graph.empty_rep _,fun g hg hv => excluded g hg v hv (eq ▸ is)⟩
  let cap := nsum (List.finRange z.n) (fun i => H.size (z.part i)/2)
  have allClean (g : OriginalDiscount z data.q) : z.graph.untouchedGroup E g.vertices=true := by
    apply List.all_eq_true.mpr; intro v _
    have zero : z.graph.degree E v=0 := nsum_zero _ _ (by simp [E])
    simp [touched,zero]
  have groupsEq : gs.filter (fun g => z.graph.untouchedGroup E g.vertices)=gs := List.filter_eq_self.mpr (fun g _ => allClean g)
  have representatives : (z.graph.representatives E).length=z.n := by
    have all : z.graph.vertices.filter (z.graph.activeRep E)=z.graph.vertices := List.filter_eq_self.mpr (fun v _ => z.graph.empty_rep _)
    change (z.graph.vertices.filter _).length=z.n; rw [all]; exact List.length_finRange
  have realSize : (H.core E).m=H.m := by
    have zero : H.size E=0 := by unfold size; simp [E]
    have s := core_size_partition H E; omega
  have cost (j : Fin 6) : L+nsum gs (OriginalDiscount.credit j)+3*bonus.toNat≤H.m+cap+3*z.n := by
    obtain ⟨A,_,bound⟩ := projected_palette_bonus z reg E E (fun _ h => h) data.q data.exterior gs apart j bonus free
    obtain ⟨C,eq⟩ := from_empty_core H A
    rw [realSize,groupsEq,representatives] at bound
    have low := Nat.le_trans (minimal C) (Nat.le_of_eq eq); omega
  have combined := nsum_mono (xs:=List.finRange 6) (fun j _ => cost j)
  simp only [nsum_add,nsum_const,nsum_swap (List.finRange 6) gs,OriginalDiscount.mean_credit,nsum_scale,List.length_finRange] at combined
  have low := minimal (coverA F ef data.q data.exterior)
  change 3*((coverA F ef data.q data.exterior).length+2*_)+6*(H.m+cap+3*z.n)≤14*H.m+6*ns.length+6*nsum gs _ at figure
  change 9*L+18*bonus.toNat≤_; omega

theorem cubic_additive_bound (ed : Edmonds) (fig : LukotkaFigure) (G : Graph) (c : G.Cubic) (br : G.Bridgeless) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat)≤max (14*(G.m:Rat)/9) (212*(G.m:Rat)/135-1/3) := by
  obtain ⟨ps,nd,family⟩ := G.isolated_family
  obtain ⟨dist,valid,marg⟩ := uniform_factors ed G c br
  let selected := fun M : G.Mask => ps.filter (fun P => selects P M)
  have list (M : G.Mask) (P : G.Mask) : P ∈ selected M ↔ G.IsFactorPentagon (complement M) P := by
    simp only [selected,List.mem_filter,family,selects_iff,IsFactorPentagon,complement,Bool.not_eq_true']
  have deg (M : G.Mask) (hm : M ∈ dist.outcomes) (v : G.Vertex) : G.degree (complement M) v=2 := by
    have := complement_degree M v; have := c v; have := (valid M hm).1 v; omega
  obtain ⟨M,hm⟩ := dist.nonempty
  have ev := (G.even_iff_degree (complement M)).mpr (by simp [deg M hm])
  obtain ⟨z⟩ := factor_quotient G (complement M)
  obtain ⟨q,_,_,_,_⟩ := fig.table G _ ev c br (deg M hm) (valid M hm).2 z _ (List.filter_sublist.nodup nd) (list M)
  obtain ⟨C,shortest⟩ := shortest_exists (coverA _ ev q.q q.exterior)
  let μ := total ps (fun P => dist.mean (fun M => indicator (selects P M)))
  let prob := dist.mean (fun M => indicator (decide (0<(selected M).length)))
  have pos : 0≤prob := by
    have b := dist.mono (f:=fun _ => 0) (g:=fun M => indicator (decide (0<(selected M).length))) (by
      intro M _; cases decide (0<(selected M).length) <;> simp [indicator] <;> grind)
    simpa [prob,dist.const] using b
  have event (M : G.Mask) (hm : M ∈ dist.outcomes) :
      9*(C.length:Rat)+18*indicator (decide (0<(selected M).length))≤14*(G.m:Rat)+6*total ps (fun P => indicator (selects P M)) := by
    have h := original_factor_event fig G c br _ (deg M hm) (valid M hm).2 _ (List.filter_sublist.nodup nd) (list M) C.length shortest
    rw [total_indicator]; change _ ≤ 14*(G.m:Rat)+6*((selected M).length:Rat)
    cases b : decide (0<(selected M).length) <;> rw [b] at h <;> simp only [indicator,Bool.false_eq_true,↓reduceIte] <;> exact_mod_cast h
  have sizes (M : G.Mask) (_ : M ∈ dist.outcomes) :
      total ps (fun P => indicator (selects P M))≤(ps.length:Rat)*indicator (decide (0<(selected M).length)) := by
    rw [total_indicator]; change ((selected M).length:Rat)≤_
    by_cases active : 0<(selected M).length
    · have h : ((selected M).length:Rat)≤(ps.length:Rat) := by exact_mod_cast List.length_filter_le (fun P => selects P M) ps
      simp only [active,decide_true,indicator,↓reduceIte,Rat.mul_one]; exact h
    · have eq : (selected M).length=0 := by omega
      simp [eq,indicator]
  have cost := dist.mono event; have probBound := dist.mono sizes
  simp only [Distribution.add,Distribution.scale,Distribution.const,Distribution.sum] at cost probBound
  have cap := total_mono (xs:=ps) (fun P hp => uniform_selection c br ((family P).mp hp).1 dist valid marg)
  rw [total_const] at cap
  have packing := pentagon_packing c ps nd (fun P hp => (family P).mp hp)
  have pack : 5*(ps.length:Rat)≤(G.n:Rat) := by exact_mod_cast packing
  have order : 3*(G.n:Rat)=2*(G.m:Rat) := by exact_mod_cast cubic_order c
  change 9*(C.length:Rat)+18*prob≤14*(G.m:Rat)+6*μ at cost
  change μ ≤ (ps.length:Rat)*prob at probBound; change μ ≤ _ at cap
  exact ⟨C,shortest,Cubic.connected_additive _ _ μ prob (ps.length:Rat) pos (by grind) (by grind) probBound (by grind)⟩

end ShortestCycleCover.Graph
