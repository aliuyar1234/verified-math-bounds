import ShortestCycleCover.Published
import ShortestCycleCover.LogSaving

namespace ShortestCycleCover

theorem nsum_const (xs : List α) (c : Nat) : nsum xs (fun _ => c) = c*xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [nsum_cons,List.length_cons,ih,Nat.mul_succ]; omega

theorem nsum_mono {xs : List α} {f g : α → Nat} (h : ∀ a ∈ xs, f a ≤ g a) :
    nsum xs f ≤ nsum xs g := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := h a (by simp); have := ih (fun x hx => h x (by simp [hx])); simp only [nsum_cons]; omega

theorem min_exists (P : Nat → Prop) {n : Nat} (h : P n) : ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lower : ∃ j, j<n ∧ P j
    · obtain ⟨j,hj,hp⟩ := lower; exact ih j hj hp
    · refine ⟨n,h,?_⟩
      intro j hj
      by_cases lt : j<n
      · exact False.elim (lower ⟨_,lt,hj⟩)
      · omega

namespace Graph

theorem shortest_exists {G : Graph} (one : G.Cover) : ∃ C : G.Cover, IsShortest C := by
  obtain ⟨_,⟨C,rfl⟩,h⟩ := min_exists (fun k => ∃ C : G.Cover, C.length=k) ⟨one,rfl⟩
  exact ⟨C,fun other => h _ ⟨other,rfl⟩⟩

theorem cover_lower {G : Graph} (C : G.Cover) : G.m ≤ C.length := by
  have he (e : G.Edge) : 1 ≤ C.multiplicity e := by
    have := C.covers e
    unfold Cover.multiplicity
    by_cases a : C.red e <;> by_cases b : C.green e <;> by_cases c : C.blue e <;> simp_all
  have h := nsum_mono (xs:=G.edges) (f:=fun _ => 1) (g:=C.multiplicity) (fun e _ => he e)
  change G.m ≤ nsum G.edges C.multiplicity
  simpa [nsum_const, edges] using h

theorem parity_count (xs : List α) (f : α → Bool) :
    (parity xs f).toNat = nsum xs (fun a => (f a).toNat)%2 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a ^^ parity xs f).toNat = ((f a).toNat + nsum xs (fun x => (f x).toNat))%2
    cases hv : parity xs f <;> cases hf : f a <;> simp [hv] at ih ⊢ <;> omega

theorem degree_parity (G : Graph) (F : G.Mask) (v : G.Vertex) :
    G.degree F v%2 = (parity G.edges (fun e => F e && G.endParity v e)).toNat := by
  rw [parity_count]; unfold degree
  let loopAt := fun e => (F e && decide (G.tail e=v) && decide (G.head e=v)).toNat
  have one (e : G.Edge) :
      (if F e then (decide (G.tail e=v)).toNat+(decide (G.head e=v)).toNat else 0) =
      2*loopAt e+(F e && G.endParity v e).toNat := by
    unfold loopAt endParity cut
    cases F e <;> by_cases a : G.tail e=v <;> by_cases b : G.head e=v <;> simp [a,b]
  change nsum G.edges _ % 2 = _
  simp only [one,nsum_add,nsum_scale]
  omega

theorem even_iff_degree (G : Graph) (F : G.Mask) : G.Even F ↔ ∀ v, G.degree F v % 2=0 := by
  constructor
  · intro h v; rw [degree_parity,h v]; rfl
  · intro h v; have := (G.degree_parity F v).symm.trans (h v)
    cases he : parity G.edges (fun e => F e && G.endParity v e) <;> simp_all

theorem even_empty (G : Graph) : G.Even (fun _ => false) := by
  apply (even_iff_degree ..).mpr; intro v
  have h : G.degree (fun _ => false) v=0 := nsum_zero _ _ (by simp)
  omega

theorem even_graph_length (G : Graph) (even : G.Even (fun _ => true)) :
    ∃ C : G.Cover, C.length=G.m ∧ IsShortest C := by
  let C : G.Cover := ⟨fun _ => true,fun _ => false,fun _ => false,even,G.even_empty,G.even_empty,fun _ => rfl⟩
  have h : C.length=G.m := by
    change nsum G.edges (fun _ => 1) = _
    simp [nsum_const, edges]
  exact ⟨C,h,fun other => h ▸ cover_lower other⟩

theorem circuit_log_bound (G : Graph) (mpos : 1 ≤ G.m) (deg : ∀ v, G.degree (fun _ => true) v=2) :
    ∃ C : G.Cover, IsShortest C ∧ C.length=G.m ∧
      G.m^3 < 2^(13*(5*G.m-3*C.length)-18) := by
  obtain ⟨C,h,shortest⟩ := even_graph_length G ((even_iff_degree ..).mpr (by simp [deg]))
  refine ⟨C,shortest,h,?_⟩
  rw [h, show 5*G.m-3*G.m=2*G.m by omega]
  exact LogSaving.strict_power _ _ mpos (LogSaving.pure_circuit _)

@[reducible] def union (G H : Graph) : Graph where
  n := G.n+H.n
  m := G.m+H.m
  tail := Fin.addCases (fun e => (G.tail e).castAdd H.n) (fun e => (H.tail e).natAdd G.n)
  head := Fin.addCases (fun e => (G.head e).castAdd H.n) (fun e => (H.head e).natAdd G.n)

def join {G H : Graph} (F : G.Mask) (J : H.Mask) : (union G H).Mask :=
  Fin.addCases F J

theorem split_sum {m n : Nat} (f : Fin (m+n) → Nat) :
    nsum (List.finRange (m+n)) f =
    nsum (List.finRange m) (fun i => f (i.castAdd n)) +
    nsum (List.finRange n) (fun j => f (j.natAdd m)) := by
  unfold nsum List.finRange
  simp only [List.map_ofFn,Function.comp_def]
  rw [List.ofFn_add (f:=f),List.sum_append]; rfl

theorem union_degrees (G H : Graph) (F : (union G H).Mask) :
    (∀ v, (union G H).degree F (v.castAdd H.n) = G.degree (fun e => F (e.castAdd H.m)) v) ∧
    (∀ v, (union G H).degree F (v.natAdd G.n) = H.degree (fun e => F (e.natAdd G.m)) v) := by
  have ll (a b : G.Vertex) : a.castAdd H.n=b.castAdd H.n ↔ a=b := ⟨fun h => Fin.ext (congrArg (fun x : Fin (G.n+H.n) => x.val) h),fun h => h ▸ rfl⟩
  have rr (a b : H.Vertex) : a.natAdd G.n=b.natAdd G.n ↔ a=b := by
    constructor
    · intro h; apply Fin.ext; have eq := congrArg Fin.val h; change G.n+a.val=G.n+b.val at eq; omega
    · intro h; rw [h]
  have lr (a : G.Vertex) (b : H.Vertex) : a.castAdd H.n ≠ b.natAdd G.n := by
    intro h; have eq := congrArg Fin.val h; change a.val=G.n+b.val at eq
    have := a.isLt; omega
  have rl (a : H.Vertex) (b : G.Vertex) := Ne.symm (lr b a)
  constructor <;> intro v <;> unfold degree <;>
    change nsum (List.finRange (G.m+H.m)) _ = _ <;>
    rw [split_sum] <;> simp only [union,Fin.addCases_left,Fin.addCases_right,ll,rr,lr,rl,
        decide_false,Bool.toNat_false,Nat.add_zero,ite_self,nsum_zero _ _ (fun _ _ => rfl),Nat.zero_add] <;> rfl

theorem union_even (G H : Graph) (F : (union G H).Mask) :
    (union G H).Even F ↔ G.Even (fun e => F (e.castAdd H.m)) ∧ H.Even (fun e => F (e.natAdd G.m)) := by
  rw [even_iff_degree,even_iff_degree,even_iff_degree]
  obtain ⟨l,r⟩ := union_degrees G H F
  constructor
  · intro h; exact ⟨fun v => l v ▸ h _, fun v => r v ▸ h _⟩
  · intro ⟨hl,hr⟩; exact Fin.addCases (fun v => by rw [l]; exact hl _) (fun v => by rw [r]; exact hr _)

def unionCover {G H : Graph} (A : G.Cover) (B : H.Cover) : (union G H).Cover where
  red := join A.red B.red
  green := join A.green B.green
  blue := join A.blue B.blue
  red_even := (union_even ..).mpr (by simpa [join] using And.intro A.red_even B.red_even)
  green_even := (union_even ..).mpr (by simpa [join] using And.intro A.green_even B.green_even)
  blue_even := (union_even ..).mpr (by simpa [join] using And.intro A.blue_even B.blue_even)
  covers := Fin.addCases (fun e => by simpa [join] using A.covers e) (fun e => by simpa [join] using B.covers e)

def restrictLeft {G H : Graph} (C : (union G H).Cover) : G.Cover where
  red e := C.red (e.castAdd H.m)
  green e := C.green (e.castAdd H.m)
  blue e := C.blue (e.castAdd H.m)
  red_even := ((union_even ..).mp C.red_even).1
  green_even := ((union_even ..).mp C.green_even).1
  blue_even := ((union_even ..).mp C.blue_even).1
  covers _ := C.covers _

def restrictRight {G H : Graph} (C : (union G H).Cover) : H.Cover where
  red e := C.red (e.natAdd G.m)
  green e := C.green (e.natAdd G.m)
  blue e := C.blue (e.natAdd G.m)
  red_even := ((union_even ..).mp C.red_even).2
  green_even := ((union_even ..).mp C.green_even).2
  blue_even := ((union_even ..).mp C.blue_even).2
  covers _ := C.covers _

theorem restriction_lengths {G H : Graph} (C : (union G H).Cover) :
    C.length=(restrictLeft C).length+(restrictRight C).length := split_sum C.multiplicity

theorem union_length {G H : Graph} (A : G.Cover) (B : H.Cover) :
    (unionCover A B).length=A.length+B.length := by
  rw [restriction_lengths]; simp [Cover.length, restrictLeft, restrictRight, unionCover, join]

theorem union_shortest {G H : Graph} {A : G.Cover} {B : H.Cover}
    (sa : IsShortest A) (sb : IsShortest B) : IsShortest (unionCover A B) := by
  intro C; rw [union_length,restriction_lengths]
  exact Nat.add_le_add (sa _) (sb _)

end Graph
end ShortestCycleCover
