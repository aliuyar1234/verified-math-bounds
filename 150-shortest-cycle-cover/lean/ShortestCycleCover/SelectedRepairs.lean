import ShortestCycleCover.CircuitContraction
import ShortestCycleCover.PentagonIncidence

namespace ShortestCycleCover.Graph

/-- Savings relative to the original Figure 3 ceiling of one zero on an
    isolated pentagon. This theorem repairs the actual flow on the marked
    selected pentagons and produces a cover of the core. -/
theorem selected_projection_A (sz : SongZhuUnit) (G : Graph) (D F : G.Mask)
    (forest : G.Forest D) (even : G.Even F) (data : GoodFlowData G F)
    (ps : List G.Mask) (nd : ps.Nodup)
    (marked : ∀ P ∈ ps, G.IsolatedPentagon P ∧ Submask P F ∧ ∃ e, P e=true ∧ D e=true) :
    let A := coverA F even data.q data.exterior
    ∃ B : (G.core D).Cover, (∀ i, B.multiplicity i ≤ 2+(F ((G.realEdges D).get i)).toNat) ∧
      B.length+G.size D+G.size (fun e => D e && !F e)+2*ps.length ≤
        A.length+2*(ps.filter (fun P => decide (zeros P data.q=0))).length := by
  classical
  let used := fun (e : G.Edge) => ps.any (fun P => P e)
  let rest := surviving F used
  let r : ZeroBudget G := ⟨rest,zeros rest data.q,false⟩
  let term : G.Mask → ZeroBudget G := fun P => ⟨P,1,true⟩
  let ls := r::ps.map term
  have apart (p : G.Mask) (hp : p ∈ ps) (q : G.Mask) (hq : q ∈ ps) (ne : p≠q)
      (e : G.Edge) : p e=true → q e=false := (marked p hp).1.2 q (marked q hq).1.1 ne e
  have disjoint : ps.Pairwise (fun p q => ∀ e, p e=true → q e=false) := by
    have reduce (xs : List G.Mask) (d : xs.Nodup) (sub : xs ⊆ ps) :
        xs.Pairwise (fun p q => ∀ e, p e=true → q e=false) := by
      induction xs with
      | nil => exact .nil
      | cons p xs ih =>
        obtain ⟨fresh,tail⟩ := List.nodup_cons.mp d
        have sp := sub (List.mem_cons_self (a:=p) (l:=xs))
        have sx : xs ⊆ ps := fun _ h => sub (List.mem_cons_of_mem _ h)
        exact .cons (fun q h => apart p sp q (sx h) (fun eq => fresh (eq ▸ h))) (ih tail sx)
    exact reduce ps nd (fun _ h => h)
  have tail : (ps.map term).Pairwise (fun a b => ∀ e, a.mask e=true → b.mask e=false) :=
    List.pairwise_map.mpr disjoint
  have sep : ls.Pairwise (fun a b => ∀ e, a.mask e=true → b.mask e=false) := by
    refine .cons ?_ tail
    intro b hb e on
    obtain ⟨P,hp,rfl⟩ := List.mem_map.mp hb
    have off := ((Bool.and_eq_true _ _).mp on).2
    have no : used e=false := by simpa using off
    cases he : P e with
    | false => exact he
    | true =>
      have yes : used e=true := List.any_eq_true.mpr ⟨P,hp,he⟩
      simp_all
  have count (e : G.Edge) : (used e).toNat=nsum ps (fun P => (P e).toNat) :=
    disjoint_any ps nd _ (fun P hp Q hq ne => apart _ hp _ hq ne e)
  have incl (e : G.Edge) (he : used e=true) : F e=true := by
    obtain ⟨p,hp,h⟩ := List.any_eq_true.mp he; exact (marked p hp).2.1 e h
  have parts (e : G.Edge) : (rest e).toNat+(used e).toNat=(F e).toNat := by
    have h := incl e; cases a : F e <;> cases b : used e <;> simp_all [rest,surviving]
  have part (e : G.Edge) : nsum ls (fun p => (p.mask e).toNat)=(F e).toNat := by
    change (rest e).toNat+((ps.map term).map (fun p => (p.mask e).toNat)).sum=_
    simp only [List.map_map]; change _+nsum ps (fun P => (P e).toNat)=_; rw [← count,parts]
  have good (p : ZeroBudget G) (hp : p ∈ ls) (hm : p.marked=true) : G.Repairable D p := by
    rcases List.mem_cons.mp hp with eq|ht
    · subst p; contradiction
    · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp ht
      exact repairable_of_internal D forest (term P) (marked P hP).1.1 (Nat.le_refl 1) (marked P hP).2.2
  have caps (p : ZeroBudget G) (hp : p ∈ ls) : zeros p.mask data.q ≤ p.ceiling := by
    rcases List.mem_cons.mp hp with eq|ht
    · subst p; exact Nat.le_refl _
    · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp ht
      have g := data.generic P ⟨(marked P hP).1.1.1,(marked P hP).2.1⟩
      rw [(marked P hP).1.1.2] at g; change zeros P data.q≤1; omega
  obtain ⟨B,edgeBound,hB⟩ := projectedA_budget sz D F even ls part sep good data.q data.exterior caps
  have ceils : nsum ls ZeroBudget.ceiling=zeros rest data.q+ps.length := by
    change zeros rest data.q+((ps.map term).map ZeroBudget.ceiling).sum=_
    simp [term,List.map_map,Function.comp_def]; exact (nsum_const ps 1).trans (Nat.one_mul _)
  have marks : (ls.filter ZeroBudget.marked).length=ps.length := by
    change ((r::ps.map term).filter _).length=_
    simp [r,term,List.filter_map,Function.comp_def]
  have split : zeros rest data.q+nsum ps (fun P => zeros P data.q)=zeros F data.q := by
    unfold zeros size; simp only [← nsum_bool]
    rw [nsum_swap ps G.edges,← nsum_add]; apply nsum_congr; intro e _
    cases h : data.q.support e with
    | false => simpa [h,← count] using parts e
    | true => simp [nsum_const]
  have min (P : G.Mask) : 1 ≤ zeros P data.q+(decide (zeros P data.q=0)).toNat := by
    by_cases h : zeros P data.q=0 <;> simp [h] <;> omega
  have total := nsum_mono (xs:=ps) (fun p _ => min p)
  rw [nsum_const,nsum_add,nsum_bool] at total
  have old := coverA_length F even data.q data.exterior
  rw [ceils,marks] at hB
  exact ⟨B,edgeBound,by omega⟩

end ShortestCycleCover.Graph
