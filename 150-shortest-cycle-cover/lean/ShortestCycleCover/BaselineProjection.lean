import ShortestCycleCover.GeneralEars
import ShortestCycleCover.GoodFlow

namespace ShortestCycleCover.Graph

noncomputable def outsideImage {G H : Graph} (embed : G.Edge → H.Edge) : H.Mask := by
  classical
  exact fun e => decide (¬∃ i, embed i=e)

theorem embedding_sum {G H : Graph} (embed : G.Edge → H.Edge) (inj : ∀ i j, embed i=embed j → i=j)
    (w : H.Edge → Nat) :
    nsum G.edges (fun i => w (embed i))+nsum (H.edges.filter (outsideImage embed)) w=nsum H.edges w := by
  classical
  have pick (i : G.Edge) : nsum H.edges (fun e => if embed i=e then w e else 0)=w (embed i) := by
    rw [nsum_pick _ (List.nodup_finRange _) (embed i) w,ite_eq_left (List.mem_finRange _)]
  have split (e : H.Edge) : nsum G.edges (fun i => if embed i=e then w e else 0)+
      (if outsideImage embed e then w e else 0)=w e := by
    by_cases hit : ∃ i, embed i=e
    · obtain ⟨i,hi⟩ := hit
      have off : outsideImage embed e=false := by simp [outsideImage,show ∃ i,embed i=e from ⟨i,hi⟩]
      have eq (j : G.Edge) : embed j=e ↔ i=j := ⟨fun h => inj _ _ (hi.trans h.symm),fun h => h ▸ hi⟩
      simp only [eq,nsum_pick _ (List.nodup_finRange _) i (fun _ => w e),List.mem_finRange,
        off,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
    · have none : nsum G.edges (fun i => if embed i=e then w e else 0)=0 :=
        nsum_zero _ _ (fun i _ => by simp [show embed i≠e from fun h => hit ⟨i,h⟩])
      simp [none,outsideImage,hit]
  have first := nsum_congr G.edges (f:=fun i => nsum H.edges (fun e => if embed i=e then w e else 0))
    (g:=fun i => w (embed i)) (fun i _ => pick i)
  rw [← first,nsum_swap,sum_filter,← nsum_add]
  exact nsum_congr _ (fun e _ => split e)

def restrictCover {G H : Graph} (embed : G.Edge → H.Edge)
    (ev : ∀ f, H.Even f → G.Even (fun i => f (embed i))) (A : H.Cover) : G.Cover :=
  ⟨fun i => A.red (embed i),fun i => A.green (embed i),fun i => A.blue (embed i),
    ev _ A.red_even,ev _ A.green_even,ev _ A.blue_even,fun i => A.covers (embed i)⟩

theorem dummy_baseline {G H : Graph} (embed : G.Edge → H.Edge) (inj : ∀ i j, embed i=embed j → i=j)
    (ev : ∀ f, H.Even f → G.Even (fun i => f (embed i))) (C : G.Cover) (short : IsShortest C)
    (lk : LukotkaGood) (c : H.Cubic) (br : H.Bridgeless) (M : H.Mask)
    (matching : H.Matching M) (odd : H.OddFiveAfter (complement M))
    (ps : List H.Mask) (nd : ps.Nodup) (complete : ∀ P, P ∈ ps ↔ H.IsFactorPentagon (complement M) P) :
    let D := outsideImage embed
    9*C.length+9*H.size D+3*H.size (fun e => D e && M e) ≤ 14*H.m+6*ps.length := by
  have reg (v : H.Vertex) : H.degree (complement M) v=2 := by
    have := complement_degree M v; have := c v; have := matching v; omega
  obtain ⟨data,ef,B,cost⟩ := lk.mixture H _ c br reg odd ps nd complete
  let A := coverA (complement M) ef data.q data.exterior
  let D := outsideImage embed
  have split (X : H.Cover) : (restrictCover embed ev X).length+nsum (H.edges.filter D) X.multiplicity=X.length :=
    embedding_sum embed inj X.multiplicity
  have saveA : H.size D+H.size (fun e => D e && M e) ≤ nsum (H.edges.filter D) A.multiplicity := by
    unfold size; simp only [← nsum_bool,← nsum_add,sum_filter]
    apply nsum_mono; intro e _
    change _ ≤ (if D e then (coverA _ ef data.q data.exterior).multiplicity e else 0)
    rw [coverA_multiplicity]; unfold complement
    cases D e <;> cases M e <;> cases data.q.support e <;> decide
  have saveB : H.size D ≤ nsum (H.edges.filter D) B.multiplicity := by
    have h := nsum_mono (xs:=H.edges.filter D) (f:=fun _ => 1) (g:=B.multiplicity) (by
      intro e _
      have cover := B.covers e
      unfold Cover.multiplicity
      by_cases a : B.red e <;> by_cases b : B.green e <;> by_cases c : B.blue e <;> simp_all)
    simpa [size,nsum_const] using h
  have eqA := split A; have eqB := split B
  have a := short (restrictCover embed ev A); have b := short (restrictCover embed ev B)
  change 3*A.length+6*B.length ≤ _ at cost
  change 9*C.length+9*H.size D+3*H.size (fun e => D e && M e) ≤ _
  omega

theorem minimum_degree_pentagon_alternative (ed : Edmonds) (lk : LukotkaGood) (ja : Jaeger) (sz : SongZhuUnit)
    (G : Graph) (br : G.Bridgeless) (pos : 1 ≤ G.m) (minDeg : ∀ v, 3 ≤ G.wholeDegree v) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (2434/1521)*(G.m:Rat)-62/169 ∧
      ((C.length:Rat) ≤ (2347/1467)*(G.m:Rat)-59/163 ∨
       ∃ (H : Graph) (_ : Expansion G H (2*G.m-3*G.n)) (ps : List H.Mask),
         H.Cubic ∧ H.Bridgeless ∧ ps.Nodup ∧ (∀ P, P ∈ ps ↔ H.IsolatedPentagon P) ∧
         H.n < 5*ps.length+(2*G.m-3*G.n)) := by
  obtain ⟨C,shortest,ear⟩ := minimum_degree_ear_bound ed ja sz G br pos minDeg
  let s := 2*G.m-3*G.n
  obtain ⟨H,expand,c,bri⟩ := cubic_expansion G br minDeg
  obtain ⟨embed,inj,ev,_,_⟩ := expand.real_edges
  let D := outsideImage embed
  have sizeD : H.size D=s := by
    have h := embedding_sum embed inj (fun _ => 1)
    simp only [nsum_const,Nat.one_mul,List.length_finRange] at h
    change G.m+H.size D=H.m at h
    have hh := expand.counts.1; change H.m=G.m+s at hh; omega
  obtain ⟨ps,nd,all⟩ := H.isolated_family
  obtain ⟨dist,valid,marg⟩ := uniform_factors ed H c bri
  let selected := fun M : H.Mask => ps.filter (fun P => selects P M)
  let dummies := H.edges.filter D
  have row (M : H.Mask) (hm : M ∈ dist.outcomes) :
      9*(C.length:Rat)+9*(s:Rat)+3*total dummies (fun e => indicator (M e)) ≤
      14*(H.m:Rat)+6*total ps (fun P => indicator (selects P M)) := by
    have h := dummy_baseline embed inj ev C shortest lk c bri M (valid M hm).1 (valid M hm).2
      (selected M) (List.filter_sublist.nodup nd) (by
        intro P; simp only [selected,List.mem_filter,all,selects_iff,IsFactorPentagon,complement,Bool.not_eq_true'])
    have eq : H.size (fun e => D e && M e)=(dummies.filter M).length := by simp [size,dummies,List.filter_filter,Bool.and_comm]
    change 9*C.length+9*H.size D+3*H.size (fun e => D e && M e) ≤ 14*H.m+6*(selected M).length at h
    rw [sizeD,eq] at h; rw [total_indicator,total_indicator]; exact_mod_cast h
  have mix := dist.mono row
  simp only [Distribution.add,Distribution.scale,Distribution.const,Distribution.sum,marg,total_const] at mix
  have cap := total_mono (xs:=ps) (fun P hp => uniform_selection c bri ((all P).mp hp).1 dist valid marg)
  rw [total_const] at cap
  have packed : 5*(ps.length:Rat) ≤ (H.n:Rat) := by exact_mod_cast pentagon_packing c ps nd (fun P hp => (all P).mp hp)
  have ch : 3*(H.n:Rat)=2*(H.m:Rat) := by exact_mod_cast cubic_order c
  have hd : (dummies.length:Rat)=(s:Rat) := by exact_mod_cast sizeD
  have he : (H.m:Rat)=(G.m:Rat)+(s:Rat) := by exact_mod_cast expand.counts.1
  have minCount := nsum_mono (xs:=G.vertices) (f:=fun _ => 3) (g:=G.wholeDegree) (fun v _ => minDeg v)
  rw [nsum_const,List.length_finRange,G.whole_handshake] at minCount
  have eq : s+3*G.n=2*G.m := by dsimp [s]; omega
  have hs : (s:Rat)+3*(G.n:Rat)=2*(G.m:Rat) := by exact_mod_cast eq
  refine ⟨C,shortest,by grind,?_⟩
  by_cases space : 5*ps.length+s≤H.n
  · have spare : 5*(ps.length:Rat)+(s:Rat) ≤ (H.n:Rat) := by exact_mod_cast space
    exact Or.inl (by grind)
  · exact Or.inr ⟨H,expand,ps,c,bri,nd,all,by omega⟩

theorem minimum_degree_baseline (ed : Edmonds) (lk : LukotkaGood) (ja : Jaeger) (sz : SongZhuUnit)
    (G : Graph) (br : G.Bridgeless) (pos : 1 ≤ G.m) (minDeg : ∀ v, 3 ≤ G.wholeDegree v) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (2434/1521)*(G.m:Rat)-62/169 := by
  obtain ⟨C,shortest,base,_⟩ := minimum_degree_pentagon_alternative ed lk ja sz G br pos minDeg
  exact ⟨C,shortest,base⟩

end ShortestCycleCover.Graph
