import ShortestCycleCover.CircuitContraction

namespace ShortestCycleCover.Graph

def Across (G : Graph) (e : G.Edge) (a b : G.Vertex) :=
  (G.tail e=a ∧ G.head e=b) ∨ (G.tail e=b ∧ G.head e=a)

inductive EdgeWalk (G : Graph) : G.Vertex → G.Vertex → List G.Edge → Prop
  | nil (v : G.Vertex) : EdgeWalk G v v []
  | cons {a b c : G.Vertex} {e : G.Edge} {es : List G.Edge} :
    G.Across e a b → EdgeWalk G b c es → EdgeWalk G a c (e::es)

def edgeListMask {G : Graph} (es : List G.Edge) : G.Mask := fun e => decide (e ∈ es)

theorem edge_list_size {G : Graph} (es : List G.Edge) (nd : es.Nodup) : G.size (edgeListMask es)=es.length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _)) nd).mpr
  intro e; simp [edgeListMask]

theorem EdgeWalk.boundary {G : Graph} {a b : G.Vertex} {es : List G.Edge} (walk : G.EdgeWalk a b es)
    (nd : es.Nodup) (v : G.Vertex) :
    G.boundary (edgeListMask es) v=(decide (a=v) ^^ decide (b=v)) := by
  induction walk with
  | nil =>
    rw [Bool.xor_self]; change G.boundary (fun _ => false) v=false; exact G.even_empty v
  | @cons a w b e es step _ ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have split : edgeListMask (e::es)=fun i => (decide (e=i) ^^ edgeListMask es i) := by
      funext i; by_cases eq : e=i
      · subst i; simp [edgeListMask,fresh]
      · simp [edgeListMask,eq,Ne.symm eq]
    rw [split,G.boundary_xor,G.boundary_single,ih tail]
    rcases step with ⟨ta,hd⟩|⟨ta,hd⟩ <;> simp only [endParity,cut,ta,hd] <;>
      cases decide (a=v) <;> cases decide (w=v) <;> cases decide (b=v) <;> rfl

theorem grow_circuit_walk {G : Graph} (C : G.Mask) (circ : G.Circuit C) (a b : G.Vertex) (es : List G.Edge)
    (walk : G.EdgeWalk a b es) (nd : es.Nodup) (sub : Submask (edgeListMask es) C) (non : es≠[]) :
    ∃ qs : List G.Edge, G.EdgeWalk b b qs ∧ qs.Nodup ∧ edgeListMask qs=C := by
  by_cases closed : a=b
  · subst a
    have even : G.Even (edgeListMask es) := fun v => by
      change G.boundary _ v=false; rw [walk.boundary nd]; simp
    have pos : 0<G.size (edgeListMask es) := by rw [edge_list_size _ nd]; exact List.length_pos_iff.mpr non
    exact ⟨es,walk,nd,circuit_minimal circ sub even pos⟩
  · let rem := surviving C (edgeListMask es)
    have xor : rem=fun e => C e ^^ edgeListMask es e := by
      funext e; have h := sub e; cases ce : C e <;> cases used : edgeListMask es e <;> simp_all [rem,surviving]
    have odd : G.boundary rem a=true := by
      rw [xor,G.boundary_xor,walk.boundary nd]
      have zero : G.boundary C a=false := circuit_even circ a
      simp [zero,Ne.symm closed]
    have pos : 0<G.degree rem a := by
      have even := G.degree_parity rem a; change _=(G.boundary rem a).toNat at even; rw [odd] at even; change G.degree rem a%2=1 at even; omega
    obtain ⟨e,avail,incident⟩ := incident_exists rem a pos
    obtain ⟨on,unused⟩ := (Bool.and_eq_true _ _).mp avail
    have fresh : e ∉ es := by simpa [edgeListMask] using unused
    let w := G.otherEnd a e
    have step : G.Across e w a := by
      by_cases h : G.tail e=a
      · exact Or.inr ⟨h,by simp [w,otherEnd,h]⟩
      · have hh : G.head e=a := by simpa [Graph.incident,h] using incident
        exact Or.inl ⟨by simp [w,otherEnd,h],hh⟩
    have inside : Submask (edgeListMask (e::es)) C := by
      intro i hi; rcases List.mem_cons.mp (of_decide_eq_true hi) with rfl|mem
      · exact on
      · exact sub i (decide_eq_true mem)
    have fewer : G.size (surviving C (edgeListMask (e::es)))<G.size rem := by
      unfold size; simp only [← nsum_bool]; apply count_strict
      · intro i _; by_cases eq : i=e
        · subst i; simp [surviving,edgeListMask]
        · simp [rem,surviving,edgeListMask,eq]
      · exact ⟨e,List.mem_finRange _,by simp [surviving,edgeListMask,avail]⟩
    exact grow_circuit_walk C circ w b (e::es) (.cons step walk) (List.nodup_cons.mpr ⟨fresh,nd⟩) inside (by simp)
termination_by G.size (surviving C (edgeListMask es))
decreasing_by exact fewer

theorem circuit_walk {G : Graph} (C : G.Mask) (circ : G.Circuit C) :
    ∃ a es, G.EdgeWalk a a es ∧ es.Nodup ∧ edgeListMask es=C ∧ es.length=G.size C := by
  obtain ⟨e,he⟩ := (G.size_positive_iff C).mp circ.1
  let a := G.tail e
  let b := G.head e
  have one : G.EdgeWalk a b [e] := .cons (Or.inl ⟨rfl,rfl⟩) (.nil b)
  have incl : Submask (edgeListMask [e]) C := by
    intro i hi
    have eq : i=e := by simpa [edgeListMask] using hi
    rw [eq]; exact he
  obtain ⟨es,walk,nd,eq⟩ := grow_circuit_walk C circ a b [e] one (by simp) incl (by simp)
  exact ⟨b,es,walk,nd,eq,(edge_list_size es nd).symm.trans (congrArg G.size eq)⟩

end ShortestCycleCover.Graph
