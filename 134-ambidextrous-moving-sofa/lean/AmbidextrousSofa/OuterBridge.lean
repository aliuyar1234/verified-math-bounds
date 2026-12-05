import AmbidextrousSofa.QuarterEnergy
import AmbidextrousSofa.ActiveWitness

namespace AmbidextrousSofa.Ordered
open Set MeasureTheory

private theorem join_paths {α : Type*} (s v : α → ℝ) (a b : α) (as bs : List α) :
    dirichletPath s v ((a::as)++b::bs)=dirichletPath s v (a::as)+
      (v b-v ((a::as).getLast (by simp)))^2/(2*(s b-s ((a::as).getLast (by simp))))+
      dirichletPath s v (b::bs) := by
  induction as generalizing a with
  | nil => simp [dirichletPath]
  | cons c cs ih =>
    change _+dirichletPath s v ((c::cs)++b::bs)=_
    rw [ih c]
    simp only [dirichletPath,List.getLast_cons_cons]
    ring

private theorem join_nonempty {α : Type*} (s v : α → ℝ) (ls : List α) (hne : ls≠[]) (b : α) (bs : List α) :
    dirichletPath s v (ls++b::bs)=dirichletPath s v ls+
      (v b-v (ls.getLast hne))^2/(2*(s b-s (ls.getLast hne)))+dirichletPath s v (b::bs) := by
  cases ls with
  | nil => contradiction
  | cons a xs => exact join_paths s v a b xs bs

private theorem map_paths {α β : Type*} (s v : β → ℝ) (f : α → β) (ls : List α) :
    dirichletPath s v (ls.map f)=dirichletPath (fun i => s (f i)) (fun i => v (f i)) ls := by
  induction ls using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b bs _ ih =>
    change _+dirichletPath s v ((b::bs).map f)=_
    rw [ih b]
    rfl

private theorem reverse_paths {α : Type*} (s v : α → ℝ) (ls : List α) :
    dirichletPath s v ls.reverse=dirichletPath (fun i => -(s i)) v ls := by
  induction ls using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b bs _ ih =>
    have hne : (b::bs).reverse ≠ [] := by simp
    have hh := join_nonempty s v (b::bs).reverse hne a []
    simp only [List.getLast_reverse,List.head_cons,dirichletPath,add_zero] at hh
    rw [List.reverse_cons,hh,ih b,dirichletPath]
    rw [show -(s b)- -(s a)=s a-s b by ring,show (v b-v a)^2=(v a-v b)^2 by ring]
    ring

theorem D_bridge {N : ℕ} (T n B C : Fin (N+1) → ℝ) (h : n (Fin.last N)=T 0) :
    D T n B C= dirichletPath T B (List.finRange (N+1))+
      dirichletPath n C (List.finRange (N+1)).reverse+(B 0-C (Fin.last N))^2/(4*T 0) := by
  let seq := List.finRange (N+1)
  have he : seq=0::(List.finRange N).map Fin.succ := List.finRange_succ
  let neg := seq.map (Sum.inl : Fin (N+1) → Fin (N+1) ⊕ Fin (N+1))
  let pos := seq.map (Sum.inr : Fin (N+1) → Fin (N+1) ⊕ Fin (N+1))
  have hl : neg ≠ [] := by simp [neg,he]
  have hp : pos=Sum.inr 0::((List.finRange N).map Fin.succ).map Sum.inr := by simp [pos,he]
  have hh := join_nonempty (Sum.elim (fun i => -n i) T) (Sum.elim C B) neg hl (Sum.inr 0) (((List.finRange N).map Fin.succ).map Sum.inr)
  rw [← hp] at hh
  have ht : neg.getLast hl = Sum.inl (Fin.last N) := by
    unfold neg seq
    rw [List.getLast_map,List.getLast_eq_getElem]
    simp
    rfl
  rw [ht] at hh
  change dirichletPath _ _ (neg++pos)=_
  rw [hh]
  dsimp only [neg,pos,seq]
  rw [map_paths,map_paths,reverse_paths]
  simp only [Sum.elim_inl,Sum.elim_inr,h]
  ring

end AmbidextrousSofa.Ordered
