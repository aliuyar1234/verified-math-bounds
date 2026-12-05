import MinimumOverlap.LargeResidual

namespace MinimumOverlap.Certificate.Forms.CutPacking
open MinimumOverlap.Certificate.Dual

private theorem append_stats (n a : ℕ) (p q : Form) :
    projectStats n a (p++q)=(projectStats n a p).add (projectStats n a q) := by
  induction p with
  | nil => simp [projectStats,Stats.add]
  | cons t ts ih => simp only [List.cons_append,projectStats,ih]; split <;> simp [Stats.add,add_assoc,Bool.and_assoc]

private theorem off_stats (n a : ℕ) (p : Form) (h : ∀ t∈p, t.left.coeff a=0) : projectStats n a p=Stats.zero := by
  induction p with
  | nil => rfl
  | cons t ts ih => simp only [projectStats,h t List.mem_cons_self,mul_zero,ite_true]; exact ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))

private theorem zeros (xs : List Terms) (a : ℕ) (hx : ∀ t ∈ xs, t.coeff a=0) :
    ∀ p ∈ pairs xs, p.left.coeff a=0 ∧ p.right.coeff a=0 := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    intro p hp; rcases List.mem_append.mp hp with h|h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h; exact ⟨hx x List.mem_cons_self,hx y (List.mem_cons_of_mem _ hy)⟩
    · exact ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) p h

def siblings (n : ℕ) (rest : List (SpinRef × SpinRef)) : List Terms :=
  (rest.flatMap (fun p => [p.1,p.2])).map (SpinRef.linear n)

def starStats (dim : ℕ) (w : ℤ) (xs : List Terms) : Stats :=
  if w=0 then Stats.zero else total (xs.map (fun x => (inspect dim x).smul w))

private theorem star_stats (dim a : ℕ) (w : ℤ) (s : Terms) (xs : List Terms) :
    projectStats dim a (xs.map (fun x => (⟨w,s,x⟩ : Product)))=starStats dim (w*s.coeff a) xs := by
  induction xs with
  | nil => simp [projectStats,starStats,Stats.zero,total]
  | cons x xs ih => simp only [List.map_cons,projectStats,ih,starStats,total,List.foldr_cons,Stats.smul]; split <;> rfl

private theorem clique_sparse (n a w : ℕ) (s : SpinRef) (rest : List (SpinRef × SpinRef)) (ha : 1<a)
    (h : ∀ v ∈ siblings n rest, v.coeff a=0) :
    projectStats (n+3) a (symForm ((Cut.clique w s rest).form n)) =
      starStats (n+3) ((w:ℤ)*(s.linear n).coeff a) (siblings n rest) := by
  let xs := siblings n rest
  let c : Product := ⟨(w:ℤ)*rest.length,unitTerm,unitTerm⟩
  let ps := xs.map fun v => (⟨(w:ℤ),s.linear n,v⟩ : Product)
  let tail := scaleForm (w:ℤ) (pairs xs)
  have he : (Cut.clique w s rest).form n = [c]++ps++tail := by
    simp [Cut.form,List.map_cons,pairs,scaleForm,ps,c,tail,xs,siblings,List.map_map,Function.comp_def]
  have noUnit : unitTerm.coeff a=0 := by simp [unitTerm,coord,Terms.coeff,show 0≠a by omega]
  have pc : projectStats (n+3) a [c]=Stats.zero := off_stats (n+3) a [c] (fun z hz => by rw [List.mem_singleton.mp hz]; exact noUnit)
  have PT : ∀ z∈tail, z.left.coeff a=0 ∧ z.right.coeff a=0 := by
    intro z hz; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz; exact zeros xs a h t ht
  have pm : projectStats (n+3) a (mirror ps)=Stats.zero := by
    apply off_stats; intro z hz; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht; exact h v hv
  have pmt : projectStats (n+3) a (mirror tail)=Stats.zero := by
    apply off_stats; intro z hz; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz; exact (PT _ ht).2
  have pt := off_stats (n+3) a tail (fun z hz => (PT z hz).1)
  have mir (p q : Form) : mirror (p++q) = mirror p ++ mirror q := List.map_append ..
  have mc : mirror [c]=[c] := rfl
  rw [he,symForm,append_stats,mir,mir,mc,append_stats,append_stats,append_stats,append_stats,pc,pm,pmt,pt]
  have psE : projectStats (n+3) a ps = starStats (n+3) ((w:ℤ)*(s.linear n).coeff a) xs := star_stats ..
  rw [psE]; simp [Stats.add,Stats.zero,xs]

def Tree.boundaryStats (n a : ℕ) : Tree → Stats
  | .leaf mask c =>
    if !mask.testBit a then Stats.zero else
    match c with
    | .clique w s rest =>
      let xs:=siblings n rest
      if xs.all (fun v => v.coeff a == 0) then starStats (n+3) ((w:ℤ)*(s.linear n).coeff a) xs
      else projectStats (n+3) a (symForm (c.form n))
    | .mass .. => projectStats (n+3) a (symForm (c.form n))
  | .node mask l r => if mask.testBit a then (l.boundaryStats n a).add (r.boundaryStats n a) else Stats.zero

theorem boundary_stats (t : Tree) (n a : ℕ) (ha : 1<a) : t.stats n (n+3) a=t.boundaryStats n a := by
  induction t with
  | node mask l r il ir => simp [Tree.stats,Tree.boundaryStats,il,ir,Stats.zero]
  | leaf mask c =>
    cases c with
    | mass w i j l r => cases e : mask.testBit a <;> simp [Tree.stats,Tree.boundaryStats,e,Stats.zero]
    | clique w s rest =>
      cases e : mask.testBit a <;> simp only [Tree.stats,Tree.boundaryStats,e,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false]
      · rfl
      · split
        · rename_i h; apply clique_sparse _ _ _ _ _ ha; simpa only [List.all_eq_true,beq_iff_eq] using h
        · rfl

def boundaryRow (m : Model) (t : Tree) (C : Bool → ℕ → Stats) (i : ℕ) : Stats :=
  ((((gridOuter m i false C).add (gridOuter m i true C)).add
    (projectQuick (m.n+3) i (symForm (body m)))).add ((t.boundaryStats m.n i).smul (-1)))

theorem boundary_row (m : Model) (t : Tree) (C : Bool → ℕ → Stats) (i : ℕ) (hi : 1 < i) :
    rowStats m t C i=boundaryRow m t C i := by
  unfold rowStats boundaryRow; rw [boundary_stats t m.n i hi]

theorem boundary_checked (m : Model) (t : Tree) (C : Bool → ℕ → Stats) (i : ℕ) (hi : 1 < i)
    (test : Stats → Bool) (h : test (boundaryRow m t C i)=true) : test (rowStats m t C i)=true :=
  (congrArg test (boundary_row m t C i hi)).trans h

end MinimumOverlap.Certificate.Forms.CutPacking
