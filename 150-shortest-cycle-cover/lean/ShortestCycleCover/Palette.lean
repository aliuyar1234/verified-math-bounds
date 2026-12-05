import ShortestCycleCover.Forest
import ShortestCycleCover.EarFlows

namespace ShortestCycleCover.Graph

def blueColor : Color := (false,true)
def redColor : Color := (true,true)
def greenColor : Color := (true,false)
def colorEdges {G : Graph} (q : G.Flow) (a : Color) : G.Mask := fun e => decide (label q e=a)

theorem color_xor (a b : Color) : (a.1 ^^ (a.1 ^^ b.1),a.2 ^^ (a.2 ^^ b.2))=b := by
  obtain ⟨a,c⟩ := a; obtain ⟨b,d⟩ := b
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem recolor {G : Graph} (q : G.Flow) (f : G.Mask) (even : G.Even f) (a b : Color)
    (mono : Submask f (colorEdges q a)) :
    ∃ t : G.Flow, ∀ e, label t e = if f e then b else label q e := by
  let change := (a.1 ^^ b.1,a.2 ^^ b.2)
  refine ⟨translate q f even change,?_⟩
  intro e
  have bit (x : G.Mask) (b : Bool) : flipBit x f b e = (x e ^^ (b && f e)) := by
    cases b <;> simp [flipBit]
  cases he : f e with
  | false =>
    simp [label,translate,bit,he]
  | true =>
    have l := mono e he
    have eq : label q e=a := of_decide_eq_true l
    have h₁ := congrArg Prod.fst eq; have h₂ := congrArg Prod.snd eq
    change q.fst e=a.1 at h₁; change q.snd e=a.2 at h₂
    simp only [label,translate,bit,he,↓reduceIte,Bool.and_true,h₁,h₂,change]
    exact color_xor a b

def PrunedFrom {G : Graph} (q t : G.Flow) := ∀ e, label t e=label q e ∨ label t e=blueColor

theorem prune (G : Graph) (q : G.Flow) : ∃ t : G.Flow, PrunedFrom q t ∧
    ∀ a, a≠blueColor → G.Forest (colorEdges t a) := by
  let count := fun t : G.Flow => G.size (fun e => decide (label t e≠blueColor))
  obtain ⟨_,⟨t,pruned,rfl⟩,minimal⟩ := min_exists (fun k => ∃ t : G.Flow, PrunedFrom q t ∧ count t=k)
    ⟨q,fun _ => Or.inl rfl,rfl⟩
  refine ⟨t,pruned,?_⟩
  intro a ne f subset even e
  cases he : f e with
  | false => rfl
  | true =>
    obtain ⟨z,repair⟩ := recolor t f even a blueColor subset
    have admissible : PrunedFrom q z := by
      intro i; rw [repair]
      cases f i with
      | false => exact pruned i
      | true => exact Or.inr rfl
    have dec : count z < count t := by
      unfold count size; simp only [← nsum_bool]
      apply count_strict
      · intro i _; rw [repair]
        cases f i <;> simp
      · refine ⟨e,List.mem_finRange _,?_⟩
        have eq : label t e=a := of_decide_eq_true (subset e he)
        simp [repair,he,ne,eq]
    have := minimal _ ⟨z,admissible,rfl⟩
    omega

def palette {G : Graph} (q : G.Flow) (i : Fin 6) : G.Flow :=
  let mix := fun e => q.fst e ^^ q.snd e
  let emix := even_xor q.fst_even q.snd_even
  match i.val with
  | 0 => q
  | 1 => ⟨q.snd,q.fst,q.snd_even,q.fst_even⟩
  | 2 => ⟨q.fst,mix,q.fst_even,emix⟩
  | 3 => ⟨mix,q.fst,emix,q.fst_even⟩
  | 4 => ⟨q.snd,mix,q.snd_even,emix⟩
  | _ => ⟨mix,q.snd,emix,q.snd_even⟩

def shuffle (i : Fin 6) (p : Color) : Color :=
  match i.val with
  | 0 => p
  | 1 => (p.2,p.1)
  | 2 => (p.1,p.1 ^^ p.2)
  | 3 => (p.1 ^^ p.2,p.1)
  | 4 => (p.2,p.1 ^^ p.2)
  | _ => (p.1 ^^ p.2,p.2)

theorem palette_label {G : Graph} (q : G.Flow) (e : G.Edge) (i : Fin 6) :
    label (palette q i) e=shuffle i (label q e) := by
  obtain ⟨i,hi⟩ := i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i => cases i <;> rfl

theorem palette_counts {G : Graph} (q : G.Flow) (e : G.Edge) (nz : q.support e=true)
    (a : Color) (nonzero : a≠(false,false)) :
    ((List.finRange 6).filter (fun i => decide (label (palette q i) e=a))).length=2 := by
  have count : ∀ x y a b : Bool, (x || y)=true → (a,b)≠(false,false) →
      ((List.finRange 6).filter (fun i => decide (shuffle i (x,y)=(a,b)))).length=2 := by decide
  rcases a with ⟨a,b⟩; simp only [palette_label]
  exact count _ _ _ _ nz nonzero

theorem coverB_length {G : Graph} (F : G.Mask) (ef : G.Even F) (q : G.Flow)
    (W : G.Mask) (ew : G.Even W) (same : ∀ e, F e=false → W e=q.snd e)
    (full : ∀ e, F e=false → q.support e=true) :
    ∃ C : G.Cover, C.length=G.m + 2*G.size (fun e => !F e && colorEdges q redColor e) +
      G.size (fun e => !F e && colorEdges q greenColor e) + usedOn F W := by
  have external (e : G.Edge) (he : F e=false) : (q.fst e || W e)=true := by
    rw [same e he]; exact full e he
  refine ⟨coverB F q.fst W ef q.fst_even ew external,?_⟩
  have hm : G.m=nsum G.edges (fun _ => 1) := by simp [nsum_const,edges]
  change nsum G.edges _ = _
  conv => rhs; lhs; lhs; lhs; rw [hm]
  unfold usedOn size
  simp only [← nsum_bool, ← nsum_scale, ← nsum_add]
  apply nsum_congr; intro e _
  rw [coverB_multiplicity]
  have h := full e; have s := same e
  unfold Flow.support at h
  by_cases f : F e <;> by_cases x : q.fst e <;> by_cases y : q.snd e <;> by_cases w : W e <;>
    simp_all [colorEdges,label,redColor,greenColor,Bool.toNat]

theorem EarSchedule.second_cover {G : Graph} {ears : List G.Mask} (s : EarSchedule G ears)
    (ef : G.Even (earUnion ears)) (q : (G.collapse (earUnion ears)).Flow)
    (full : ∀ e, earUnion ears e=false → q.support e=true) :
    ∃ C : G.Cover, C.length ≤ G.m+2*G.size (fun e => !(earUnion ears e) && colorEdges q redColor e)+
      G.size (fun e => !(earUnion ears e) && colorEdges q greenColor e)+(ears.map (fun C => G.size C/2)).sum := by
  let F := earUnion ears
  obtain ⟨g,agree⟩ := G.lift_flow F q
  obtain ⟨W,ew,same,cheap⟩ := s.short_lift g.snd g.snd_even
  have nz (e : G.Edge) (he : F e=false) : g.support e=true := by
    simpa [Flow.support,(agree e he).1,(agree e he).2] using full e he
  obtain ⟨C,cost⟩ := coverB_length F ef g W ew same nz
  have colors (a : Color) : (fun e => !F e && colorEdges g a e) = (fun e => !F e && colorEdges q a e) := by
    funext e
    cases he : F e with
    | true => rfl
    | false =>
      change colorEdges g a e=colorEdges q a e
      have l : label g e=label q e := Prod.ext (agree e he).1 (agree e he).2
      unfold colorEdges; rw [l]
  rw [colors,colors] at cost
  refine ⟨C,?_⟩
  change C.length ≤ G.m+2*G.size (fun e => !F e && colorEdges q redColor e)+
    G.size (fun e => !F e && colorEdges q greenColor e)+_
  change usedOn F W ≤ _ at cheap
  omega

end ShortestCycleCover.Graph
