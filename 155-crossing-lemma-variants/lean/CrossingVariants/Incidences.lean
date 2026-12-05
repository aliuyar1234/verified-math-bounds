import CrossingVariants.LatticeArithmetic
import CrossingVariants.Sum
namespace CrossingVariants

def coordinate : (n : Nat) → Mask n → Fin n → Bool
  | _+1, (b,w), i => Fin.cases b (coordinate _ w) i

def makeMask : (n : Nat) → (Fin n → Bool) → Mask n
  | 0, _ => ()
  | n+1, f => (f 0,makeMask n fun i => f i.succ)

theorem coordinate_makeMask (n) (f : Fin n → Bool) (i : Fin n) : coordinate n (makeMask n f) i = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih => refine Fin.cases ?_ (fun i => ?_) i <;> simp [makeMask,coordinate,ih]

theorem size_count (n) (w : Mask n) : size n w = (List.finRange n).countP (coordinate n w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    rw [List.finRange_succ,List.countP_cons,List.countP_map]
    cases b <;> simp [size,coordinate,Function.comp_def,ih]

theorem indic_count (ls : List α) (f : α → Bool) :
    total ls (fun i => oneIf (f i)) = (ls.countP f : Q) := by
  induction ls with
  | nil => simp
  | cons i ls ih => rw [total_cons,ih,List.countP_cons]; cases f i <;> simp [oneIf] <;> grind

def selectEligible (mask : Mask n) (select : Fin n → Bool) :=
  makeMask n fun i => select i && coordinate n mask i

theorem selected_size_le (w : Mask n) (chooseV : Fin n → Bool) :
    size n (selectEligible w chooseV) ≤ size n w := by
  rw [size_count,size_count]
  apply List.countP_mono_left
  intro i _ hi; simp [selectEligible,coordinate_makeMask] at hi; exact hi.2

def incidence (ws : List (Mask n)) (i : Fin n) := ws.countP fun w => coordinate n w i

theorem degree_sum (ws : List (Mask n)) : total (List.finRange n) (fun i => (incidence ws i : Q)) =
    total ws (fun w => (size n w : Q)) := by
  have E (i : Fin n) : (incidence ws i : Q) = total ws (fun w => oneIf (coordinate n w i)) := (indic_count ..).symm
  simp only [E]; rw [total_swap]; apply total_congr
  intro w _; rw [indic_count,size_count]

theorem eligible_sum (ws : List (Mask n)) (pick : Fin n → Bool) :
    total (List.finRange n) (fun i => oneIf (pick i)*(incidence ws i : Q)) =
      total (ws.map fun w => selectEligible w pick) (fun w => (size n w : Q)) := by
  have localEq (i : Fin n) : oneIf (pick i)*(incidence ws i : Q) =
      total ws (fun w => oneIf (pick i && coordinate n w i)) := by
    cases h : pick i
    · simp [oneIf,total_const,Rat.zero_mul]
    · change 1*(incidence ws i : Q) = _; simp only [Bool.true_and,Rat.one_mul]; exact (indic_count ..).symm
  simp only [localEq]; rw [total_swap]
  have e (w : Mask n) : total (List.finRange n) (fun i => oneIf (pick i && coordinate n w i)) =
      (size n (selectEligible w pick) : Q) := by
    rw [indic_count,size_count]; congr 2; funext i; simp [selectEligible,coordinate_makeMask]
  rw [total_congr ws (fun w _ => e w)]; simp only [total,List.map_map,Function.comp_def]

private theorem count_one (xs : List (Fin n)) (nd : xs.Nodup) {i : Fin n} (mem : i ∈ xs) :
    xs.countP (fun j => decide (i=j)) = 1 := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨outside,nodup⟩ := List.nodup_cons.mp nd
    by_cases h : i=x
    · subst x
      have zero : xs.countP (fun j => decide (i=j)) = 0 := List.countP_eq_zero.mpr (by grind)
      simp [zero]
    · have h' := ih nodup (by grind)
      simp [h,h']

theorem one_mask_size (n : Nat) (i : Fin n) : size n (makeMask n fun j => decide (i=j)) = 1 := by
  rw [size_count]
  have e : coordinate n (makeMask n fun j => decide (i=j)) = (fun j => decide (i=j)) := funext (coordinate_makeMask n _)
  rw [e]; exact count_one _ (List.nodup_finRange _) (List.mem_finRange _)

def singletonMasks (n : Nat) := (List.finRange n).map fun i => makeMask n fun j => decide (i=j)

theorem eligible_singletons (n : Nat) (pick : Fin n → Bool) :
    total ((singletonMasks n).map fun w => selectEligible w pick) (fun w => (size n w : Q)) =
      total (List.finRange n) (fun i => oneIf (pick i)) := by
  rw [← eligible_sum]; apply total_congr; intro i _
  have one : incidence (singletonMasks n) i = 1 := by
    simp only [incidence,singletonMasks,List.countP_map,Function.comp_def,coordinate_makeMask];
    simpa [eq_comm] using count_one _ (List.nodup_finRange n) (List.mem_finRange i)
  rw [one]; grind

/-- Construct the entire lattice ledger from two- and four-element endpoint sets. -/
def latticeLedger (a b : Q) (q : Nat) (hq : 0 < q) (u : Int) (hu : (q : Q)*a = u) (edges crossings : List (Mask n))
    (two : ∀ w ∈ edges, size n w = 2) (four : ∀ w ∈ crossings, size n w = 4) :
    LatticeIncidences n a b (1/(q : Q)) (offset b q) := by
  let V := List.finRange n
  let pair := fun i : Fin n => (incidence edges i,incidence crossings i)
  let gainAt := fun i : Fin n => ((pair i).2 : Q)-a*(pair i).1+b
  let pick := fun i => decide (0 < gainAt i)
  let reduce := fun w : Mask n => selectEligible w pick
  refine ⟨(singletonMasks n).map reduce,edges.map reduce,crossings.map reduce,V.map pair,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [V,singletonMasks]
  · intro s _; exact gain_on_lattice a b q s.1 s.2 hq u hu
  · have H := degree_sum edges
    rw [total_congr edges (g := fun _ => 2) (by intro w hw; rw [two w hw]; rfl),total_const] at H
    simpa [V,pair,total,List.map_map,Function.comp_def,Rat.mul_comm] using H
  · have H := degree_sum crossings
    rw [total_congr crossings (g := fun _ => 4) (by intro w hw; rw [four w hw]; rfl),total_const] at H
    simpa [V,pair,total,List.map_map,Function.comp_def,Rat.mul_comm] using H
  · have account (l : List (Fin n)) :
        total (l.map pair) (fun s => max 0 ((s.2 : Q)-a*s.1+b)) =
        total l (fun i => oneIf (pick i)*(incidence crossings i : Q))-
        a*total l (fun i => oneIf (pick i)*(incidence edges i : Q))+
        (b)*total l (fun i => oneIf (pick i)) := by
      induction l with
      | nil => simp; grind
      | cons i is ih =>
        simp only [List.map_cons,total_cons]; rw [ih]
        by_cases h : 0 < gainAt i <;> simp [pick,h,oneIf,pair] <;> dsimp only [gainAt,pair] at h <;> grind
    rw [account,eligible_sum,eligible_sum,eligible_singletons]
  · intro w hw; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact Nat.le_trans (selected_size_le _ _) (Nat.le_of_eq (one_mask_size n i))
  · intro w hw; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact Nat.le_trans (selected_size_le _ _) (Nat.le_of_eq (four v hv))
end CrossingVariants
