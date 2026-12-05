import ShortestCycleCover.Components

namespace ShortestCycleCover.Graph

def boundary (G : Graph) (F : G.Mask) (v : G.Vertex) : Bool :=
  parity G.edges (fun e => F e && G.endParity v e)

theorem boundary_xor (G : Graph) (F J : G.Mask) (v : G.Vertex) :
    G.boundary (fun e => F e ^^ J e) v = (G.boundary F v ^^ G.boundary J v) := by
  have distrib (a b c : Bool) : ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by
    cases a <;> cases b <;> cases c <;> rfl
  simp only [boundary,distrib,parity_xor]

theorem boundary_single (G : Graph) (e : G.Edge) (v : G.Vertex) :
    G.boundary (fun i => decide (e=i)) v = G.endParity v e := by
  have eq (i : G.Edge) : (decide (e=i) && G.endParity v i).toNat =
      if e=i then (G.endParity v i).toNat else 0 := by
    by_cases h : e=i <;> simp [h]
  have h := parity_count G.edges (fun i => decide (e=i) && G.endParity v i)
  simp only [eq, nsum_pick _ (List.nodup_finRange _) e, List.mem_finRange, ↓reduceIte] at h
  unfold boundary
  cases a : parity G.edges _ <;> cases b : G.endParity v e <;> simp_all

theorem boundary_cut (G : Graph) (f : G.Mask) (S : G.Vertex → Bool) :
    nsum G.vertices (fun v => (S v).toNat*(G.boundary f v).toNat)%2 = G.crossing f S%2 := by
  have degree := G.handshake f S
  have residue (vs : List G.Vertex) :
      nsum vs (fun v => (S v).toNat * G.degree f v)%2 =
      nsum vs (fun v => (S v).toNat * (G.boundary f v).toNat)%2 := by
    induction vs with
    | nil => rfl
    | cons a vs ih =>
      have h := G.degree_parity f a
      change G.degree f a%2=(G.boundary f a).toNat at h
      simp only [nsum_cons]
      cases S a <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.one_mul, Nat.zero_mul, Nat.zero_add] <;> omega
  rw [← residue,degree]; omega

/-- Two vertices can be joined using allowed edges if an allowed edge set
    has exactly their prescribed boundary (endpoints cancel when equal). -/
def Joined (G : Graph) (allowed : G.Mask) (a b : G.Vertex) :=
  ∃ path : G.Mask, (∀ e, path e=true → allowed e=true) ∧
    ∀ v, G.boundary path v=(decide (a=v) ^^ decide (b=v))

theorem joined_refl (G : Graph) (F : G.Mask) (a : G.Vertex) : G.Joined F a a := by
  exact ⟨fun _ => false, by simp, fun v => by simpa [boundary] using G.even_empty v⟩

theorem joined_trans {G : Graph} {F : G.Mask} {a b c : G.Vertex}
    (p : G.Joined F a b) (q : G.Joined F b c) : G.Joined F a c := by
  obtain ⟨P,hP,p⟩ := p; obtain ⟨Q,hQ,q⟩ := q
  refine ⟨fun e => P e ^^ Q e, ?_, ?_⟩
  · intro e h
    cases hp : P e <;> cases hq : Q e <;> simp_all
  · intro v
    rw [boundary_xor, p, q]
    cases decide (a=v) <;> cases decide (b=v) <;> cases decide (c=v) <;> rfl

theorem joined_symm {G : Graph} {F : G.Mask} {a b : G.Vertex}
    (p : G.Joined F a b) : G.Joined F b a := by
  obtain ⟨P,hP,p⟩ := p
  exact ⟨P,hP,fun v => by rw [p, Bool.xor_comm]⟩

theorem joined_edge (G : Graph) (F : G.Mask) (e : G.Edge) (h : F e=true) :
    G.Joined F (G.tail e) (G.head e) := by
  exact ⟨fun i => decide (e=i), fun i hi => by simp_all, fun v => G.boundary_single e v⟩

theorem closed_component (G : Graph) (F : G.Mask) (v : G.Vertex) :
    ∃ S : G.Vertex → Bool, (∀ w, S w=true ↔ G.Joined F v w) ∧
      ∀ e, F e=true → G.cut S e=false := by
  classical
  refine ⟨fun w => decide (G.Joined F v w), fun _ => by simp, ?_⟩
  intro e he
  have edge := G.joined_edge F e he
  have h : G.Joined F v (G.tail e) ↔ G.Joined F v (G.head e) :=
    ⟨fun p => joined_trans p edge, fun p => joined_trans p (joined_symm edge)⟩
  simp [cut,h]

theorem count_strict {xs : List α} {f g : α → Nat} (le : ∀ a ∈ xs, f a ≤ g a)
    (lt : ∃ a ∈ xs, f a < g a) : nsum xs f < nsum xs g := by
  induction xs with
  | nil => simp at lt
  | cons a xs ih =>
    have ha := le a (by simp)
    have ht (x : _) (hx : x ∈ xs) := le x (by simp [hx])
    obtain ⟨b,hb,hb'⟩ := lt
    rcases List.mem_cons.mp hb with rfl | hb
    · have := nsum_mono ht; simp only [nsum_cons]; omega
    · have := ih ht ⟨_,hb,hb'⟩; simp only [nsum_cons]; omega

/-- A binary flow on a contraction extends across the contracted edges.
    The hypothesis is conservation on cuts that survive contraction. -/
theorem binary_lift (G : Graph) (F f : G.Mask)
    (balanced : ∀ S, (∀ e, F e=true → G.cut S e=false) → G.crossing f S%2=0) :
    ∃ g : G.Mask, G.Even g ∧ ∀ e, F e=false → g e=f e := by
  let exterior (g : G.Mask) := ∀ e, F e=false → g e=f e
  let defects (g : G.Mask) := nsum G.vertices (fun v => (G.boundary g v).toNat)
  obtain ⟨_,⟨g,ext,rfl⟩,minimal⟩ := min_exists
    (fun k => ∃ g, exterior g ∧ defects g=k) ⟨f,fun _ _ => rfl,rfl⟩
  refine ⟨g,?_,ext⟩
  intro u
  change G.boundary g u=false
  cases hu : G.boundary g u with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨S,member,closed⟩ := G.closed_component F u
    have huS := (member u).mpr (G.joined_refl F u)
    have unique (w : G.Vertex) (hw : S w=true) (hne : w≠u) : G.boundary g w=false := by
      cases hw' : G.boundary g w with
      | false => rfl
      | true =>
        obtain ⟨P,used,hP⟩ := (member w).mp hw
        let changed := fun e => g e ^^ P e
        have ext' : exterior changed := by
          intro e he; have p := used e
          cases h : P e <;> simp_all [changed,exterior]
        have flip (v : G.Vertex) : G.boundary changed v =
            (G.boundary g v ^^ (decide (u=v) ^^ decide (w=v))) := by
          rw [show G.boundary changed v = _ from G.boundary_xor g P v, hP]
        have dec : defects changed < defects g := by
          apply count_strict
          · intro v _
            by_cases a : u=v
            · subst v; simp [flip, hu, hne]
            · by_cases b : w=v
              · subst v; simp [flip,hw',a]
              · simp [flip,a,b]
          · exact ⟨u,List.mem_finRange _,by simp [flip,hu,hne]⟩
        have := minimal _ ⟨changed,ext',rfl⟩
        omega
    have singleton (v : G.Vertex) : (S v).toNat*(G.boundary g v).toNat =
        if u=v then 1 else 0 := by
      by_cases h : u=v
      · subst v; simp [hu, huS]
      · cases hv : S v with
        | false => simp [h]
        | true => simp [h,unique v hv (Ne.symm h)]
    have par := G.boundary_cut g S
    simp only [singleton, nsum_pick _ (List.nodup_finRange _) u, List.mem_finRange, ↓reduceIte] at par
    have same : G.crossing g S=G.crossing f S := by
      apply congrArg List.length
      apply List.filter_congr; intro e _
      cases he : F e with
      | false => rw [ext e he]
      | true => simp [closed e he]
    rw [same,balanced S closed] at par
    contradiction

def fiberSetoid (G : Graph) (F : G.Mask) : Setoid G.Vertex where
  r u v := ∀ S, (∀ e, F e=true → G.cut S e=false) → S u=S v
  iseqv := ⟨fun _ _ _ => rfl, fun h S hs => (h S hs).symm,
    fun h j S hs => (h S hs).trans (j S hs)⟩

noncomputable def representative (G : Graph) (F : G.Mask) (v : G.Vertex) : G.Vertex :=
  Classical.choose (Quotient.exists_rep (Quotient.mk (G.fiberSetoid F) v))

theorem representative_closed (G : Graph) (F : G.Mask) (v : G.Vertex) :
    (G.fiberSetoid F).r (G.representative F v) v :=
  Quotient.exact (Classical.choose_spec (Quotient.exists_rep (Quotient.mk (G.fiberSetoid F) v)))

theorem representative_edge (G : Graph) (F : G.Mask) (e : G.Edge) (he : F e=true) :
    G.representative F (G.tail e) = G.representative F (G.head e) := by
  have eq : (G.fiberSetoid F).r (G.tail e) (G.head e) := by
    intro S h
    have := h e he
    unfold cut at this
    cases a : S (G.tail e) <;> cases b : S (G.head e) <;> simp_all
  exact congrArg (fun q : Quotient (G.fiberSetoid F) => Classical.choose (Quotient.exists_rep q)) (Quotient.sound eq)

/-- Contracted edges remain as loops at their representative. They are ignored
    when lifting and can never cross a cut. Unused vertex IDs are isolated. -/
@[reducible] noncomputable def collapse (G : Graph) (F : G.Mask) : Graph where
  n := G.n
  m := G.m
  tail e := G.representative F (G.tail e)
  head e := G.representative F (G.head e)

theorem even_balanced (G : Graph) (f : G.Mask) (hf : G.Even f) (S : G.Vertex → Bool) :
    G.crossing f S%2=0 := by
  have h := G.boundary_cut f S
  have b (v : G.Vertex) : G.boundary f v=false := hf v
  have eq : nsum G.vertices (fun v => (S v).toNat*(G.boundary f v).toNat)=0 :=
    nsum_zero _ _ (by simp [b])
  omega

theorem balanced_even (G : Graph) (f : G.Mask) (h : ∀ S, G.crossing f S%2=0) : G.Even f := by
  intro v
  have hb := h (fun u => decide (u=v))
  have p := parity_count G.edges (fun e => f e && G.endParity v e)
  rw [nsum_bool] at p
  change _ = G.crossing f (fun u => decide (u=v))%2 at p
  rw [hb] at p
  cases h : parity G.edges (fun e => f e && G.endParity v e) <;> simp_all

theorem project_even (G : Graph) (F f : G.Mask) (hf : G.Even f) : (G.collapse F).Even f :=
  (G.collapse F).balanced_even f (fun S => G.even_balanced f hf (fun v => S (G.representative F v)))

theorem collapse_odd_five (G : Graph) (F : G.Mask) (h : G.OddFiveAfter F) : (G.collapse F).OddFive := by
  have bound (S : G.Vertex → Bool) := h (fun v => S (G.representative F v)) (by
    intro e he; simp [cut,G.representative_edge F e he])
  exact ⟨fun S => (bound S).1,fun S => (bound S).2⟩

theorem lift_even (G : Graph) (F f : G.Mask) (hf : (G.collapse F).Even f) :
    ∃ g : G.Mask, G.Even g ∧ ∀ e, F e=false → g e=f e := by
  apply G.binary_lift
  intro S hs
  have eq : G.crossing f S=(G.collapse F).crossing f S := by
    apply congrArg List.length
    apply List.filter_congr; intro e _
    have ht := G.representative_closed F (G.tail e) S hs
    have hh := G.representative_closed F (G.head e) S hs
    simp [cut,ht,hh]
  rw [eq]; exact (G.collapse F).even_balanced f hf S

theorem lift_flow (G : Graph) (F : G.Mask) (q : (G.collapse F).Flow) :
    ∃ t : G.Flow, ∀ e, F e=false → t.fst e=q.fst e ∧ t.snd e=q.snd e := by
  obtain ⟨a,ae,agreeA⟩ := G.lift_even F q.fst q.fst_even
  obtain ⟨b,be,agreeB⟩ := G.lift_even F q.snd q.snd_even
  exact ⟨⟨a,b,ae,be⟩,fun e he => ⟨agreeA e he,agreeB e he⟩⟩

theorem exterior_flow (ja : Jaeger) (G : Graph) (F : G.Mask) (h : G.OddFiveAfter F) :
    ∃ q : G.Flow, ∀ e, F e=false → q.support e=true := by
  obtain ⟨q,nz⟩ := ja.flow _ (G.collapse_odd_five _ h)
  obtain ⟨g,agree⟩ := G.lift_flow F q
  exact ⟨g,fun e he => by simpa [Flow.support,(agree e he).1,(agree e he).2] using nz e⟩

end ShortestCycleCover.Graph
