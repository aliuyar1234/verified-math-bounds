import ShortestCycleCover.GoodFlow
import ShortestCycleCover.ForestReserves

namespace ShortestCycleCover.Graph

theorem degree_hits_end (G : Graph) {P : G.Mask} {e : G.Edge} (he : P e=true) :
    0<G.degree P (G.tail e) ∧ 0<G.degree P (G.head e) := by
  have one (v : G.Vertex) (ends : G.tail e=v ∨ G.head e=v) : 0<G.degree P v := by
    have h := nsum_member (List.mem_finRange e) (fun i => if P i then
      (decide (G.tail i=v)).toNat+(decide (G.head i=v)).toNat else 0)
    change 0<nsum G.edges _
    rcases ends with ht|hh <;> simp only [he,↓reduceIte] at h <;> grind
  exact ⟨one _ (Or.inl rfl),one _ (Or.inr rfl)⟩

theorem internal_edges (G : Graph) (P : G.Mask) (e : G.Edge) (he : P e=true) :
    G.verticesOf P (G.tail e)=true ∧ G.verticesOf P (G.head e)=true :=
  ⟨decide_eq_true (G.degree_hits_end he).1,decide_eq_true (G.degree_hits_end he).2⟩

theorem circuit_order (G : Graph) (P : G.Mask) (circ : G.Circuit P) :
    (G.vertices.filter (G.verticesOf P)).length=G.size P := by
  have deg (v : G.Vertex) : G.degree P v=2*(G.verticesOf P v).toNat := by
    rcases circ.2.1 v with h|h <;> simp [verticesOf,h]
  have h := G.handshake P (fun _ => true)
  have noCut : G.crossing P (fun _ => true)=0 := by
    unfold crossing size; rw [List.filter_eq_nil_iff.mpr (by simp [cut])]; rfl
  rw [noCut] at h
  simp only [Bool.toNat_true,Nat.one_mul,deg,nsum_scale,nsum_bool,Nat.add_zero,
    internal,Bool.and_true] at h
  change 2*(G.vertices.filter (G.verticesOf P)).length=2*G.size P at h
  omega

theorem span_degree (G : Graph) (P M : G.Mask) (disjoint : ∀ i, P i=true → M i=false) (v : G.Vertex) :
    G.degree (fun _ => true) v = G.degree P v + G.degree M v +
    G.degree (fun e => !(P e || M e)) v := by
  unfold degree
  change nsum G.edges _=nsum G.edges _+nsum G.edges _+nsum G.edges _
  rw [← nsum_add,← nsum_add]; apply nsum_congr; intro e _
  have := disjoint e
  cases a : P e <;> cases b : M e <;> simp_all

theorem isolated_vertices {G : Graph} (c : G.Cubic) {P Q : G.Mask} (p : G.IsolatedPentagon P)
    (q : G.IsolatedPentagon Q) (ne : P≠Q) (v : G.Vertex) :
    G.verticesOf P v=true → G.verticesOf Q v=false := by
  intro pv; have span := G.span_degree P Q (p.2 _ q.1 ne) v; have := c v
  have hp := p.1.1.2.1 v; have hq := q.1.1.2.1 v
  simp only [verticesOf,decide_eq_true_eq] at pv
  unfold verticesOf; apply decide_eq_false; omega

theorem pentagon_packing {G : Graph} (c : G.Cubic) (ps : List G.Mask) (nd : ps.Nodup)
    (isolated : ∀ P ∈ ps, G.IsolatedPentagon P) : 5*ps.length ≤ G.n := by
  have atMost (v : G.Vertex) : nsum ps (fun P => (G.verticesOf P v).toNat) ≤ 1 := by
    induction ps with
    | nil => simp
    | cons P ps ih =>
      have ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      have isp := isolated P (by simp)
      have rest (Q : G.Mask) (hq : Q ∈ ps) := isolated Q (by simp [hq])
      have h := ih tail rest
      rw [nsum_cons]
      cases he : G.verticesOf P v with
      | false => simpa using h
      | true =>
        have zero := nsum_zero ps (fun Q => (G.verticesOf Q v).toNat) (by
          intro Q hQ
          have distinct : P≠Q := fun eq => fresh (eq ▸ hQ)
          rw [isolated_vertices c isp (rest Q hQ) distinct v he]; rfl)
        simp [zero]
  have h := nsum_mono (xs:=G.vertices) (g:=fun _ => 1) (fun v _ => atMost v)
  rw [nsum_swap,nsum_const,Nat.one_mul,List.length_finRange] at h
  have five (P : G.Mask) (hp : P ∈ ps) :
      nsum G.vertices (fun v => (G.verticesOf P v).toNat)=5 := by
    rw [nsum_bool,G.circuit_order P (isolated P hp).1.1,(isolated P hp).1.2]
  rw [nsum_congr ps five,nsum_const] at h; exact h

theorem selected_cut {G : Graph} {M P : G.Mask} (c : G.Cubic) (matching : G.Matching M)
    (circ : G.Circuit P) (selected : selects P M=true) (e : G.Edge)
    (cut : G.cut (G.verticesOf P) e=true) : M e=true := by
  have pc : P e=false := by
    cases he : P e with
    | false => rfl
    | true => have ends := G.internal_edges P e he; simp [Graph.cut,ends] at cut
  have crosses : G.verticesOf P (G.tail e)=true ∨ G.verticesOf P (G.head e)=true := by
    unfold Graph.cut at cut
    cases a : G.verticesOf P (G.tail e) <;> cases b : G.verticesOf P (G.head e) <;> simp_all
  cases he : M e with
  | true => rfl
  | false =>
    let missing := fun i => !(P i || M i)
    have hit := G.degree_hits_end (P:=missing) (e:=e) (by simp [missing,pc,he])
    have zero (v : G.Vertex) (hv : G.verticesOf P v=true) : G.degree missing v=0 := by
      have d := G.span_degree P M ((selects_iff ..).mp selected) v
      have := c v; have := matching v; have := circ.2.1 v
      have positive : 0<G.degree P v := of_decide_eq_true hv
      change G.degree (fun e => !(P e || M e)) v=0; omega
    rcases crosses with hp|hp <;> have := zero _ hp <;> omega

theorem uniform_selection {G : Graph} (c : G.Cubic) (br : G.Bridgeless) {P : G.Mask}
    (pent : G.Pentagon P) (D : Distribution G.Mask)
    (factors : ∀ M ∈ D.outcomes, G.Matching M ∧ G.OddFiveAfter (complement M))
    (marginal : ∀ e, D.mean (fun M => indicator (M e))=1/3) :
    D.mean (fun M => indicator (selects P M)) ≤ 1/6 := by
  let S := G.verticesOf P
  have order : (G.vertices.filter S).length=5 := (G.circuit_order _ pent.1).trans pent.2
  have inner : 5 ≤ G.internal (fun _ => true) S := by
    rw [← pent.2]; unfold Graph.size internal Graph.size; simp only [← nsum_bool]
    apply nsum_mono; intro e _; cases he : P e with
    | false => exact Nat.zero_le _
    | true => have ends := G.internal_edges _ _ he; simp [S,ends]
  have cut := cubic_cut c S; have br' := br S
  have sizes : G.size (G.cut S)=3 ∨ G.size (G.cut S)=5 := by omega
  have target (M : G.Mask) (hm : M ∈ D.outcomes) (sel : selects P M=true) (e : G.Edge)
      (cross : G.cut S e=true) := selected_cut c (factors M hm).1 pent.1 sel e cross
  rcases sizes with three|five
  · have row (M : G.Mask) (hm : M ∈ D.outcomes) : indicator (selects P M) ≤ 0 := by
      cases he : selects P M with
      | false => exact Rat.le_refl
      | true =>
        have noCut := (factors M hm).2 S (by
          intro e h; cases hc : G.cut S e with
          | false => rfl
          | true => simp [complement,target M hm he e hc] at h)
        exact False.elim (noCut.2 three)
    have h := D.mono row; rw [D.const] at h; grind
  · have row (M : G.Mask) (hm : M ∈ D.outcomes) :
        1+4*indicator (selects P M) ≤ (G.crossing M S:Rat) := by
      cases he : selects P M with
      | false =>
        have p := regular_cut (factors M hm).1 S
        have r : (1:Rat) ≤ (G.crossing M S:Rat) := by exact_mod_cast (show 1 ≤ G.crossing M S by omega)
        rw [show indicator false=0 from rfl]; grind
      | true =>
        have eq : G.crossing M S=G.size (G.cut S) := by
          apply congrArg List.length
          apply List.filter_congr; intro e _
          cases hc : G.cut S e with
          | false => simp
          | true => simp [target M hm he e hc]
        rw [eq,five,show indicator true=1 from rfl]; grind
    have h := D.mono row
    have mean := crossing_mean D (fun _ => 1/3) marginal S
    have mul (e : G.Edge) : indicator (G.cut S e)*(1/3)=(1/3)*indicator (G.cut S e) := by grind
    simp only [mul,total_scale,← rat_size,five] at mean
    simp only [Distribution.add,Distribution.scale,Distribution.const,mean] at h; grind

def allMasks : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n+1 => (allMasks n).map (fun f => Fin.cases false f) ++ (allMasks n).map (fun f => Fin.cases true f)

theorem allMasks_complete {n : Nat} (f : Fin n → Bool) : f ∈ allMasks n := by
  induction n with
  | zero => have eq : f=Fin.elim0 := funext (fun x => x.elim0); simp [allMasks,eq]
  | succ n ih =>
    let tail := fun i : Fin n => f i.succ
    have mem := ih tail
    have reconstruct : Fin.cases (f 0) tail=f := funext (Fin.cases rfl (fun _ => rfl))
    simp only [allMasks,List.mem_append,List.mem_map]
    cases h : f 0 with
    | false => exact Or.inl ⟨tail,mem,h ▸ reconstruct⟩
    | true => exact Or.inr ⟨tail,mem,h ▸ reconstruct⟩

theorem distinct_list [DecidableEq α] (xs : List α) : ∃ ys : List α, ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a xs ih =>
    obtain ⟨ys,nd,h⟩ := ih
    by_cases mem : a ∈ ys
    · exact ⟨ys,nd,fun x => by simp [← h]; grind⟩
    · exact ⟨a::ys,List.nodup_cons.mpr ⟨mem,nd⟩,by simp [h]⟩

theorem isolated_family (G : Graph) : ∃ ps : List G.Mask, ps.Nodup ∧ ∀ P, P ∈ ps ↔ G.IsolatedPentagon P := by
  classical
  obtain ⟨xs,nd,mem⟩ := distinct_list (allMasks G.m)
  exact ⟨xs.filter (fun P => decide (G.IsolatedPentagon P)),List.filter_sublist.nodup nd,
    fun P => by simp [mem,allMasks_complete P]⟩

/-- Recover the published leading coefficient directly on all bridgeless cubic
    multigraphs with only Edmonds and Lukoťka's Lemma 19 supplied. -/
theorem unrestricted_cubic (ed : Edmonds) (lk : Lukotka19) (G : Graph) (c : G.Cubic) (br : G.Bridgeless) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (212/135)*(G.m:Rat) := by
  obtain ⟨ps,nd,all⟩ := G.isolated_family
  obtain ⟨D,support,hy⟩ := uniform_factors ed G c br
  obtain ⟨C,shortest,bound⟩ := lukotka_mean lk G c br ps nd all D support
  have mean := total_mono (xs:=ps) (fun P hp => uniform_selection c br ((all P).mp hp).1 D support hy)
  rw [total_const] at mean
  have pack : 5*(ps.length:Rat) ≤ (G.n:Rat) := by exact_mod_cast pentagon_packing c ps nd (fun P hp => (all P).mp hp)
  have h : 3*(G.n:Rat)=2*(G.m:Rat) := by exact_mod_cast cubic_order c
  exact ⟨C,shortest,by grind⟩

/-- The new coefficient already follows from the uniform matching whenever
    the graph has at most 27m/275 isolated pentagons. This graph subclass
    needs no tilted layout or assumption on a cycle-cover length. -/
theorem sparse_pentagon_cubic (ed : Edmonds) (lk : Lukotka19) (G : Graph) (c : G.Cubic) (br : G.Bridgeless)
    (ps : List G.Mask) (nd : ps.Nodup) (all : ∀ P, P ∈ ps ↔ G.IsolatedPentagon P)
    (sparse : 275*ps.length ≤ 27*G.m) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (3877/2475)*(G.m:Rat) := by
  obtain ⟨D,support,hy⟩ := uniform_factors ed G c br
  obtain ⟨C,shortest,bound⟩ := lukotka_mean lk G c br ps nd all D support
  have mean := total_mono (xs:=ps) (fun P hp => uniform_selection c br ((all P).mp hp).1 D support hy)
  rw [total_const] at mean
  have density : 275*(ps.length:Rat) ≤ 27*(G.m:Rat) := by exact_mod_cast sparse
  exact ⟨C,shortest,by grind⟩

end ShortestCycleCover.Graph
