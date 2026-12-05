import MinimumOverlap.LargeResidual

namespace MinimumOverlap.Certificate.Forms.CutPacking
open MinimumOverlap.Certificate.Dual

private theorem spin_zero (r : SpinRef) (n a : ℕ) (ha : a<2) : (r.linear n).coeff a=0 := by
  cases r with
  | single i s => simp [SpinRef.linear,coord,Terms.coeff,show i+2 ≠ a by omega]
  | wrapped l r => simp [SpinRef.linear,coord,Terms.coeff,show 2 ≠ a by omega,show n+2 ≠ a by omega]

private theorem pairs_zero (xs : List Terms) (a : ℕ) (hx : ∀ t ∈ xs, t.coeff a=0) :
    ∀ p ∈ pairs xs, p.left.coeff a=0 ∧ p.right.coeff a=0 := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact ⟨hx x List.mem_cons_self,hx y (List.mem_cons_of_mem _ hy)⟩
    · exact ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) p h

private theorem project_append (n a : ℕ) (p q : Form) :
    projectStats n a (p++q)=(projectStats n a p).add (projectStats n a q) := by
  induction p with
  | nil => simp [projectStats,Stats.add]
  | cons t ts ih =>
    simp only [List.cons_append,projectStats,ih]
    split <;> simp [Stats.add,add_assoc,Bool.and_assoc]

private theorem project_off (n a : ℕ) (p : Form) (h : ∀ t∈p, t.left.coeff a=0) : projectStats n a p=Stats.zero := by
  induction p with
  | nil => rfl
  | cons t ts ih => simp only [projectStats,h t List.mem_cons_self,mul_zero,ite_true]; exact ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))

private theorem zero_pair_stats (n a : ℕ) (w : ℤ) (p : Form) (h : ∀ t∈p, t.left.coeff a=0 ∧ t.right.coeff a=0) :
    projectStats n a (scaleForm w p)=Stats.zero ∧ projectStats n a (mirror (scaleForm w p))=Stats.zero := by
  constructor <;> apply project_off <;> intro t ht
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht; exact (h _ hz).1
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz; exact (h _ hy).2

def cliquePhase (a w k : ℕ) : Stats :=
  if a=0 then ⟨2*(w:ℤ)*k,2*w*k,true⟩ else Stats.zero

private theorem clique_phase (n a w : ℕ) (first : SpinRef) (rest : List (SpinRef × SpinRef)) (ha : a<2) :
    projectStats (n+3) a (symForm ((Cut.clique w first rest).form n))=cliquePhase a w rest.length := by
  let xs := (first :: rest.flatMap (fun p => [p.1,p.2])).map (SpinRef.linear n)
  have cut := zero_pair_stats (n+3) a w (pairs xs) (pairs_zero xs a (by
    intro t ht; obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht; exact spin_zero r n a ha))
  let p : Product := ⟨(w:ℤ)*rest.length,unitTerm,unitTerm⟩
  let tailp := scaleForm (w:ℤ) (pairs xs)
  change projectStats (n+3) a (symForm (p::tailp))=_
  rw [symForm,project_append]
  change ((projectStats (n+3) a (p::tailp)).add (projectStats (n+3) a (p::mirror tailp)))=_
  change (projectStats (n+3) a ([p]++tailp)).add (projectStats (n+3) a ([p]++mirror tailp)) = _
  rw [project_append,project_append,cut.1,cut.2]
  have z : 0<n+3 := by omega
  by_cases h : a=0
  · subst a
    by_cases q : w=0 ∨ rest.length=0
    · rcases q with q|q <;> simp [p,q,projectStats,Stats.zero,Stats.add,cliquePhase,unitTerm,coord,Terms.coeff]
    · have w0 : w≠0 := by tauto
      have k0 : rest.length≠0 := by tauto
      simp [p,projectStats,Stats.zero,Stats.add,cliquePhase,unitTerm,coord,Terms.coeff,inspect,Terms.eval,Terms.budget,w0,k0,z,show Packed.place 0=1 by rfl,Int.natAbs_mul,two_mul,add_mul]
  · simp [p,projectStats,Stats.zero,Stats.add,cliquePhase,unitTerm,coord,Terms.coeff,h,Ne.symm h]

def Tree.phaseStats (n a : ℕ) : Tree → Stats
  | .leaf b c => if b.testBit a then match c with
    | .clique w _ rest => cliquePhase a w rest.length
    | .mass .. => projectStats (n+3) a (symForm (c.form n))
    else Stats.zero
  | .node b l r => if b.testBit a then (l.phaseStats n a).add (r.phaseStats n a) else Stats.zero

theorem phase_stats (t : Tree) (n a : ℕ) (ha : a<2) : t.stats n (n+3) a = t.phaseStats n a := by
  induction t with
  | leaf b c => cases c <;> simp [Tree.stats,Tree.phaseStats,clique_phase,ha,Stats.zero]
  | node b l r il ir => simp [Tree.stats,Tree.phaseStats,il,ir,Stats.zero]

private theorem cap_one (n i : ℕ) (b : Bool) : (cellForm n i b).coeff 1 = (if i=0 then -2 else if i=n then 2 else 0) := by
  by_cases z : i=0
  · subst i; simp [cellForm,twiceCap,coord,Terms.coeff]
  · by_cases q : i=n
    · subst i; simp [cellForm,twiceCap,coord,Terms.coeff,z,show n+2 ≠ 1 by omega]
    · simp [cellForm,twiceCap,coord,Terms.coeff,z,q,show i+2 ≠ 1 by omega]

private theorem total_fields (xs : List Stats) :
    (total xs).code = (xs.map Stats.code).sum ∧ (total xs).budget = (xs.map Stats.budget).sum ∧
    (total xs).fits = xs.all Stats.fits := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a xs ih =>
    change (a.add (total xs)).code = _ ∧ (a.add (total xs)).budget = _ ∧ (a.add (total xs)).fits = _
    simp [Stats.add,ih.1,ih.2.1,ih.2.2]

private theorem extract_ends {R : Type*} [AddCommMonoid R] (n : ℕ) (hn : 0<n) (x y : R) :
    (∑ i : Fin (n+1), (if i.val=0 then x else if i.val=n then y else 0))=x+y := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i=0 then x else if i=n then y else 0)]
  have split (i : ℕ) : (if i=0 then x else if i=n then y else 0) = (if i=0 then x else 0)+(if i=n then y else 0) := by
    by_cases z : i=0 <;> by_cases q : i=n <;> simp_all
  simp [split,Finset.sum_add_distrib]

def firstPhase (m : Model) (b : Bool) (C : Bool → ℕ → Stats) := ((C b 0).smul (-2)).add ((C b m.n).smul 2)

private theorem grid_firstPhase (m : Model) (hn : 0<m.n) (b : Bool) (C : Bool → ℕ → Stats)
    (ok : ∀ b k, (C b k).fits=true) : gridOuter m 1 b C=firstPhase m b C := by
  unfold gridOuter visit
  simp only [show 1<2 by decide,ite_true,List.map_ofFn,cap_one]
  let F (i : Fin (m.n+1)) := (C b i.val).smul (if i.val=0 then -2 else if i.val=m.n then 2 else 0)
  change total (List.ofFn F) = _
  have parts := total_fields (List.ofFn F)
  have byEnd (i : Fin (m.n+1)) : F i = if i.val=0 then (C b 0).smul (-2) else if i.val=m.n then (C b m.n).smul 2 else Stats.zero := by
    dsimp only [F]; split_ifs with z q <;> simp_all [Stats.smul,Stats.zero]
    cases b <;> first | exact ok.1 _ | exact ok.2 _
  have code (i : Fin (m.n+1)) : (F i).code = if i.val=0 then ((C b 0).smul (-2)).code else if i.val=m.n then ((C b m.n).smul 2).code else 0 := by rw [byEnd]; split_ifs <;> rfl
  have bud (i : Fin (m.n+1)) : (F i).budget = if i.val=0 then ((C b 0).smul (-2)).budget else if i.val=m.n then ((C b m.n).smul 2).budget else 0 := by rw [byEnd]; split_ifs <;> rfl
  have sane : (List.ofFn F).all Stats.fits = true := by
    apply List.all_eq_true.mpr; intro v hv; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv; exact ok b i
  have ext {s t : Stats} (hc : s.code=t.code) (hb : s.budget=t.budget) (hf : s.fits=t.fits) : s=t := by cases s; cases t; simp_all
  apply ext
  · rw [parts.1]; simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,code,extract_ends m.n hn]; rfl
  · rw [parts.2.1]; simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,bud,extract_ends m.n hn]; rfl
  · rw [parts.2.2,sane]; simp [firstPhase,Stats.add,Stats.smul,ok]

def phaseRow (m : Model) (t : Tree) (C : Bool → ℕ → Stats) (i : ℕ) : Stats :=
  let g b := if i=1 then firstPhase m b C else gridOuter m i b C
  (((g false).add (g true)).add (projectQuick (m.n+3) i (symForm (body m)))).add ((t.phaseStats m.n i).smul (-1))

theorem phase_row (m : Model) (t : Tree) (C : Bool → ℕ → Stats) (i : ℕ) (hi : i<2) (hn : 0<m.n)
    (ok : ∀ b k, (C b k).fits=true) : rowStats m t C i=phaseRow m t C i := by
  unfold rowStats phaseRow; rw [phase_stats t m.n i hi]
  by_cases e : i=1
  · subst i; simp only [ite_true,grid_firstPhase m hn _ C ok]
  · simp [e]

end MinimumOverlap.Certificate.Forms.CutPacking
