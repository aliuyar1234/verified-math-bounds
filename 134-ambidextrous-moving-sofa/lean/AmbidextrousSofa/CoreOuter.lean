import AmbidextrousSofa.OuterBridge
import AmbidextrousSofa.LossDecomposition

namespace AmbidextrousSofa.Ordered
open Set MeasureTheory

private theorem dir_map {α β : Type*} (s v : β → ℝ) (f : α → β) (ls : List α) :
    dirichletPath s v (ls.map f)=dirichletPath (fun i => s (f i)) (fun i => v (f i)) ls := by
  induction ls using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b bs _ ih =>
    change _+dirichletPath s v ((b::bs).map f)=_
    rw [ih b]
    rfl

private theorem graph_quarter {α : Type*} (ps : List PoseSupport) (right : Bool) (ts : α → ℝ)
    (xs : List α) (a : α) (positive : ∀ i, 0<ts i)
    (ord : (a::xs).Pairwise (fun i j => ts i<ts j)) :
    prefixLoss (1/4) (ts a) (support (quarterGraph ps right) (ts a))+
      dirichletPath ts (fun i => support (quarterGraph ps right) (ts i)) (a::xs) ≤
      ∫ x in (0:ℝ)..1/4, quarterProfile ps right x := by
  have hh : ((0:ℝ)::(a::xs).map ts).Pairwise (· < ·) := by
    refine List.pairwise_cons.mpr ⟨?_,List.pairwise_map.mpr ord⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact positive j
  have he := Outer.physical_quarter_lower ps right (ts a) (xs.map ts) hh
  have hmap := dir_map id (support (quarterGraph ps right)) ts (a::xs)
  simp only [List.map_cons,id_eq] at hmap
  simpa only [hmap] using he

theorem outer_bound {N : ℕ} (T n : Fin (N+1) → ℝ) (ok : ScheduleOK T n) (symm : n (Fin.last N)=T 0)
    (ps : List PoseSupport) :
    let B := fun i => support (quarterGraph ps false) (T i)
    let C := fun i => support (quarterGraph ps true) (n i)
    D T n B C+prefixLoss (1/4) (T 0) (B 0)+prefixLoss (1/4) (T 0) (C (Fin.last N))-
      (B 0-C (Fin.last N))^2/(4*T 0) ≤ outerIntegral ps := by
  dsimp only
  let B := fun i => support (quarterGraph ps false) (T i)
  let C := fun i => support (quarterGraph ps true) (n i)
  have he : List.finRange (N+1)=0::(List.finRange N).map Fin.succ := List.finRange_succ
  have left := graph_quarter ps false T _ 0 ok.positiveLeft (by
    rw [← he]
    exact (List.pairwise_lt_finRange _).imp (fun h => ok.leftOrder h))
  have hr : (List.finRange (N+1)).reverse ≠ [] := by simp
  obtain ⟨a,xs,ha⟩ := List.exists_cons_of_ne_nil hr
  have hlast : a=Fin.last N := by
    have hh : ((List.finRange (N+1)).reverse).head hr=a := by simp [ha]
    rw [List.head_reverse,List.getLast_eq_getElem] at hh
    simpa [Fin.last] using hh.symm
  have right := graph_quarter ps true n xs a ok.positiveRight (by
    rw [← ha,List.pairwise_reverse]
    exact (List.pairwise_lt_finRange _).imp (fun h => ok.rightOrder h))
  rw [← he] at left
  rw [← ha,hlast,symm] at right
  change _+dirichletPath T B _ ≤ _ at left
  change _+dirichletPath n C _ ≤ _ at right
  change D T n B C+_+_-_ ≤ outerIntegral ps
  rw [D_bridge T n B C symm,outerIntegral]
  dsimp only [B,C] at *
  rw [symm]
  linarith only [left,right]

end AmbidextrousSofa.Ordered
