import ShortestCycleCover.FactorQuotient
import ShortestCycleCover.ColorLosses

namespace ShortestCycleCover.Graph

theorem FactorQuotient.each_edge {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (e : H.Edge) :
    nsum (List.finRange z.n) (fun i => (z.part i e).toNat)=(F e).toNat := by
  cases h : F e with
  | false => simp [part,h,nsum_const]
  | true =>
    have eq (i : Fin z.n) : (z.part i e).toNat=if z.atVertex (H.tail e)=i then 1 else 0 := by
      by_cases j : z.atVertex (H.tail e)=i <;> simp [part,h,j]
    simp only [eq,nsum_pick _ (List.nodup_finRange _) _,List.mem_finRange,↓reduceIte]; rfl

theorem FactorQuotient.part_costs {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (W : H.Mask) :
    nsum (List.finRange z.n) (fun i => usedOn (z.part i) W)=usedOn F W := by
  unfold usedOn size; simp only [← nsum_bool]; rw [nsum_swap]
  apply nsum_congr; intro e _
  cases W e <;> simp [nsum_const,z.each_edge]

def FactorQuotient.unionParts {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (selected : Fin z.n → Bool) : H.Mask :=
  fun e => F e && selected (z.atVertex (H.tail e))

theorem FactorQuotient.union_even {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (ef : H.Even F)
    (pick : Fin z.n → Bool) : H.Even (z.unionParts pick) := by
  apply (H.even_iff_degree _).mpr; intro v
  have eq : H.degree (z.unionParts pick) v=(pick (z.atVertex v)).toNat*H.degree F v := by
    unfold degree; change nsum H.edges _=_*nsum H.edges _
    rw [← nsum_scale]; apply nsum_congr; intro e _
    cases use : F e with
    | false => simp [unionParts,use]
    | true =>
      by_cases incident : H.tail e=v ∨ H.head e=v
      · have idx : z.atVertex (H.tail e)=z.atVertex v := by have := z.same e use; rcases incident with h|h <;> grind
        cases p : pick (z.atVertex v) <;> simp [unionParts,use,idx,p]
      · simp at incident; simp [incident]
  rw [eq]; cases pick (z.atVertex v) <;> simp [(H.even_iff_degree _).mp ef v]

theorem FactorQuotient.short_bits {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (ef : H.Even F)
    (g : H.Mask) (eg : H.Even g) :
    ∃ W : H.Mask, H.Even W ∧ (∀ e, F e=false → W e=g e) ∧
      ∀ i, 2*usedOn (z.part i) W≤H.size (z.part i) ∧
        (usedOn (z.part i) W=usedOn (z.part i) g ∨ usedOn (z.part i) W+usedOn (z.part i) g=H.size (z.part i)) := by
  let pick := fun i => decide (H.size (z.part i)<2*usedOn (z.part i) g)
  let W := fun e => g e ^^ z.unionParts pick e
  refine ⟨W,even_xor eg (z.union_even ef pick),fun e h => by simp [W,unionParts,h],?_⟩
  intro i
  have bit (e : H.Edge) (he : z.part i e=true) : W e=(g e ^^ pick i) := by
    have h := (Bool.and_eq_true _ _).mp he
    have j : z.atVertex (H.tail e)=i := of_decide_eq_true h.2
    simp [W,unionParts,h.1,j]
  by_cases flip : H.size (z.part i)<2*usedOn (z.part i) g
  · have eq : usedOn (z.part i) W+usedOn (z.part i) g=H.size (z.part i) := by
      unfold usedOn size; simp only [← nsum_bool,← nsum_add]; apply nsum_congr; intro e _
      cases h : z.part i e with
      | false => simp
      | true => rw [bit e h]; cases g e <;> simp [pick,flip]
    exact ⟨by omega,Or.inr eq⟩
  · have eq : usedOn (z.part i) W=usedOn (z.part i) g := by
      unfold usedOn; apply congrArg H.size; funext e
      cases h : z.part i e with
      | false => rfl
      | true => simp [bit e h,pick,flip]
    exact ⟨by omega,Or.inl eq⟩

structure MergedLift {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (D T : H.Mask)
    (q : (z.graph.collapse T).Flow) where
  cover : (H.core D).Cover
  initial : H.Flow
  agreement : ∀ e, F e=false → T e=false → label initial e=label q e
  bit : H.Mask
  short : ∀ i, 2*usedOn (z.part i) bit≤H.size (z.part i)
  complement : ∀ i, usedOn (z.part i) bit=usedOn (z.part i) initial.snd ∨
    usedOn (z.part i) bit+usedOn (z.part i) initial.snd=H.size (z.part i)
  multiplicities : ∀ i, let e := (H.realEdges D).get i
    cover.multiplicity i ≤ if F e then 2 else 2*(q.fst e).toNat+(q.snd e).toNat
  account : cover.length≤(H.core D).m+2*(z.graph.collapse T).size (colorEdges q redColor)+
    (z.graph.collapse T).size (colorEdges q greenColor)+nsum (List.finRange z.n) (fun i => usedOn (z.part i) bit)

theorem FactorQuotient.merged_lift {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (ef : H.Even F)
    (D T : H.Mask) (marked : Submask T D) (q : (z.graph.collapse T).Flow) (full : ∀ e,q.support e=true) :
    Nonempty (MergedLift z D T q) := by
  obtain ⟨mid,hm⟩ := z.graph.lift_flow T q
  obtain ⟨a,ea,ha⟩ := z.lift _ mid.fst_even
  obtain ⟨b,eb,hb⟩ := z.lift _ mid.snd_even
  let g : H.Flow := ⟨a,b,ea,eb⟩
  have agree (e : H.Edge) (hf : F e=false) (ht : T e=false) : label g e=label q e :=
    Prod.ext ((ha e hf).trans (hm e ht).1) ((hb e hf).trans (hm e ht).2)
  obtain ⟨W,ew,hw,bounds⟩ := z.short_bits ef b eb
  have real (e : H.Edge) (hd : D e=false) (hf : F e=false) : a e=q.fst e ∧ W e=q.snd e := by
    have ht : T e=false := by have := marked e; cases h : T e <;> simp_all
    have ok := agree e hf ht
    exact ⟨congrArg Prod.fst ok,(hw e hf).trans (congrArg Prod.snd ok)⟩
  let B : H.RealCover D := {
    a := a, b := fun e => a e ^^ F e, c := W
    evenA := ea, evenB := even_xor ea ef, evenC := ew
    real := by
      intro e hd; cases ff : F e with
      | true => cases a e <;> rfl
      | false =>
        obtain ⟨u,v⟩ := real e hd ff
        simpa [u,v,Flow.support] using full e }
  refine ⟨⟨B.project,g,agree,W,fun i => (bounds i).1,fun i => (bounds i).2,?_,?_⟩⟩
  · intro i
    let e := (H.realEdges D).get i
    change (a e).toNat+(a e ^^ F e).toNat+(W e).toNat ≤ if F e then 2 else 2*(q.fst e).toNat+(q.snd e).toNat
    cases ff : F e with
    | true => cases a e <;> cases W e <;> simp
    | false =>
      have hd : D e=false := by
        have h := List.mem_filter.mp (List.getElem_mem (l:=H.realEdges D) (n:=i.val) i.isLt)
        simpa [e] using h.2
      obtain ⟨u,v⟩ := real e hd ff
      simp only [u,v,Bool.xor_false,↓reduceIte,Bool.false_eq_true]; omega
  rw [z.part_costs]
  have m : (H.core D).m=nsum H.edges (fun e => (!D e).toNat) := (nsum_bool ..).symm
  rw [RealCover.project_length,sum_filter,m]
  unfold usedOn size; simp only [← nsum_bool,← nsum_scale,← nsum_add]
  apply nsum_mono; intro e _
  change (if !D e then (a e).toNat+(a e ^^ F e).toNat+(W e).toNat else 0)≤_
  cases hd : D e with
  | true => simp
  | false =>
    cases ff : F e with
    | true => cases a e <;> cases W e <;> simp <;> omega
    | false =>
      obtain ⟨u,v⟩ := real e hd ff
      have nz := full e; unfold Flow.support at nz
      cases p : q.fst e <;> cases t : q.snd e <;> simp_all [colorEdges,label,redColor,greenColor]

end ShortestCycleCover.Graph
