import ShortestCycleCover.SplitChoice

namespace ShortestCycleCover.Graph

abbrev wholeDegree (G : Graph) := G.degree (fun _ => true)

theorem whole_handshake (G : Graph) : nsum G.vertices G.wholeDegree=2*G.m := by
  have h := G.handshake (fun _ => true) (fun _ => true)
  have noCut : G.crossing (fun _ => true) (fun _ => true)=0 := by
    unfold crossing size; rw [List.filter_eq_nil_iff.mpr (by simp [cut])]; rfl
  have all : G.internal (fun _ => true) (fun _ => true)=G.m := by
    unfold internal size
    rw [List.filter_eq_self.mpr (by simp),List.length_finRange]
  simpa only [Bool.toNat_true,Nat.one_mul,all,noCut,Nat.add_zero] using h

theorem Split.old_degrees {G : Graph} (s : G.Split) (v : G.Vertex) :
    s.graph.wholeDegree v.castSucc + (if v=s.vertex then s.moved (fun _ => true) else 0) =
      G.wholeDegree v + (if v=s.vertex then 1 else 0) := by
  let old := fun e => G.incidences v e
  let new := fun e : G.Edge => s.graph.incidences v.castSucc e.castSucc
  let moved := fun e : G.Edge => (s.moveTail e).toNat+(s.moveHead e).toNat
  have ll (x y : G.Vertex) : x.castSucc=y.castSucc ↔ x=y :=
    ⟨fun h => Fin.ext (congrArg (fun z : Fin (G.n+1) => z.val) h),fun h => h ▸ rfl⟩
  have ne (v : G.Vertex) : Fin.last G.n ≠ v.castSucc := by
    intro h; have := congrArg Fin.val h; change G.n=v.val at this; omega
  have incidence (e : G.Edge) : old e = new e + (if v=s.vertex then moved e else 0) := by
    cases t : s.moveTail e <;> cases h : s.moveHead e <;> by_cases self : v=s.vertex <;>
      simp_all [old,new,moved,incidences,graph,s.tailAt,s.headAt] <;> grind
  have fresh : s.graph.incidences v.castSucc (Fin.last G.m)=(if v=s.vertex then 1 else 0) := by
    by_cases eq : v=s.vertex
    · subst v; simp [incidences,graph,ne]
    · simp [incidences,graph,ne,ll,eq,Ne.symm eq]
  change nsum (List.finRange (G.m+1)) (s.graph.incidences v.castSucc)+_ = nsum G.edges old+_
  rw [nsum_last,fresh,nsum_congr G.edges (fun e _ => incidence e),nsum_add]
  change nsum G.edges new+_+_ = nsum G.edges new+_+_
  cases self : decide (v=s.vertex) with
  | true =>
    have eq := of_decide_eq_true self
    simp only [eq,↓reduceIte]
    change (nsum G.edges new+1)+nsum G.edges moved=(nsum G.edges new+nsum G.edges moved)+1
    omega
  | false =>
    have diff := of_decide_eq_false self
    simp only [diff,↓reduceIte,nsum_const,Nat.zero_mul,Nat.add_zero]

theorem Split.project_even {G : Graph} (s : G.Split) (g : s.graph.Mask) (even : s.graph.Even g) :
    G.Even (fun i => g i.castSucc) := by
  apply G.balanced_even; intro S
  let S' : s.graph.Vertex → Bool := Fin.lastCases (S s.vertex) S
  have link : s.graph.cut S' (Fin.last G.m)=false := by simp [cut,S',Fin.lastCases_last]
  have eq := s.crossing_old S' link (fun e => g e.castSucc) (g (Fin.last G.m))
  have recon : splitLabels s (fun e => g e.castSucc) (g (Fin.last G.m))=g :=
    funext (Fin.lastCases (by simp [splitLabels]) (fun i => by simp [splitLabels]))
  rw [recon] at eq
  have h := s.graph.even_balanced g even S'
  rw [eq] at h; simpa [S'] using h

theorem Split.extend_forest {G : Graph} (s : G.Split) (D : G.Mask) (forest : G.Forest D) :
    s.graph.Forest (splitLabels s D true) := by
  intro f sub even
  have old := forest (fun e => f e.castSucc) (fun e h => by simpa [splitLabels] using sub e.castSucc h) (s.project_even f even)
  have moved : s.moved (fun e => f e.castSucc)=0 :=
    nsum_zero _ _ (by intro e _; simp [old])
  have deg := s.new_degree f; rw [moved,Nat.zero_add] at deg
  have par := (even_iff_degree ..).mp even (Fin.last G.n)
  have off : f (Fin.last G.m)=false := by cases h : f (Fin.last G.m) <;> simp_all <;> omega
  exact Fin.lastCases off old

inductive Expansion : Graph → Graph → Nat → Prop
  | refl (G : Graph) : Expansion G G 0
  | step {G H k} (s : G.Split) (two : s.moved (fun _ => true)=2)
      (rest : Expansion s.graph H k) : Expansion G H (k+1)

theorem Expansion.counts {G H : Graph} {k} (x : Expansion G H k) :
    H.m=G.m+k ∧ H.n=G.n+k := by
  induction x with
  | refl => simp
  | @step G H k s _ _ ih =>
    change H.m=(G.m+1)+k ∧ H.n=(G.n+1)+k at ih; omega

theorem Expansion.dummy_forest {G H : Graph} {k} (x : Expansion G H k) (start : G.Mask) (forest : G.Forest start) :
    ∃ D : H.Mask, H.Forest D ∧ H.size D=G.size start+k := by
  induction x with
  | refl => exact ⟨start,forest,rfl⟩
  | @step G H k s _ _ ih =>
    obtain ⟨D,f,he⟩ := ih _ (s.extend_forest _ forest)
    have one : s.graph.size (splitLabels s start true)=G.size start+1 := by
      unfold size; simp only [← nsum_bool]
      change nsum (List.finRange (G.m+1)) _=_
      rw [nsum_last]; simp [splitLabels]
    rw [one] at he
    exact ⟨D,f,by omega⟩

theorem cubic_expansion (G : Graph) (br : G.Bridgeless) (minDeg : ∀ v, 3 ≤ G.wholeDegree v) :
    ∃ H : Graph, Expansion G H (2*G.m-3*G.n) ∧ H.Cubic ∧ H.Bridgeless := by
  classical
  by_cases high : ∃ v, 4 ≤ G.wholeDegree v
  · obtain ⟨v,hv⟩ := high
    obtain ⟨s,vertex,two,bri⟩ := split_choice G br v hv
    have minimum : ∀ w, 3 ≤ s.graph.wholeDegree w := by
      refine Fin.lastCases ?_ (fun u => ?_)
      · have d := s.new_degree (fun _ => true)
        change s.graph.wholeDegree _=s.moved (fun _ => true)+1 at d; omega
      · have d := s.old_degrees u; by_cases eq : u=s.vertex
        · rw [ite_eq_left eq,ite_eq_left eq,two] at d
          have high' : 4 ≤ G.wholeDegree u := (eq.trans vertex).symm ▸ hv
          omega
        · rw [ite_eq_right eq,ite_eq_right eq] at d; have := minDeg u; omega
    have lower : 3*G.n+1 ≤ 2*G.m := by
      have count := nsum_mono (xs:=G.vertices) (f:=fun u => 3+(if v=u then 1 else 0)) (g:=G.wholeDegree) (by
        intro u _
        by_cases eq : v=u
        · subst u; simpa using hv
        · simpa [eq] using minDeg u)
      rw [nsum_add,nsum_const,nsum_pick _ (List.nodup_finRange _) v,ite_eq_left (List.mem_finRange _),
        List.length_finRange,G.whole_handshake] at count
      exact count
    have shrink : (2*s.graph.m-3*s.graph.n)+1=2*G.m-3*G.n := by
      change (2*(G.m+1)-3*(G.n+1))+1=_; omega
    obtain ⟨H,tail,c,b⟩ := cubic_expansion s.graph bri minimum
    exact ⟨H,shrink ▸ Expansion.step s two tail,c,b⟩
  · have c : G.Cubic := by intro v; change G.wholeDegree v=3; have := minDeg v; have h : ¬4 ≤ G.wholeDegree v := fun hv => high ⟨v,hv⟩; omega
    have h := cubic_order c
    rw [show 2*G.m-3*G.n=0 by omega]
    exact ⟨G,Expansion.refl _,c,br⟩
termination_by 2*G.m-3*G.n
decreasing_by exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) shrink

end ShortestCycleCover.Graph
