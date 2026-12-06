import CoveringSystems.CensusSuffixSchedule

namespace CoveringSystems.Census.Summary
open HeightAtoms

def cumul (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => cumul f i+f i

theorem cumul_eq (f : Nat → Nat) (i : Nat) : cumul f i=((List.range i).map f).sum := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [cumul,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,ih]

private theorem segment (k : Nat) (f g : Nat → Nat) (x y : Nat) (le : x≤y) (limit : y≤k)
    (points : ∀ i,x≤i → i<k → f i≤g i) : cumul f y+cumul g x≤cumul g y+cumul f x := by
  induction le with
  | refl => omega
  | @step i li ih =>
    have I := ih (by omega); have H := points i li (by omega); simp only [cumul]; omega

private theorem distribute (a : Nat) (f : Nat → Nat) (n : Nat) : cumul (fun i => a*f i) n=a*cumul f n := by
  induction n with
  | zero => simp [cumul]
  | succ n ih => simp [cumul,Nat.mul_add,ih]

private theorem total_add (f g : Nat → Nat) (n : Nat) : cumul (fun i => f i+g i) n=cumul f n+cumul g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cumul,ih]; omega

theorem cumul_mono (f : Nat → Nat) {i j : Nat} (le : i≤j) : cumul f i≤cumul f j := by
  induction le with
  | refl => omega
  | step _ ih => simp only [cumul]; omega

/-- Three contiguous segments suffice for the sum of a clipped affine function. -/
theorem clipped_sum {n x y E B C : Nat} {h wt loss : Nat → Nat} (xy : x≤y) (yn : y≤n)
    (left : ∀ i,i<x → loss i≤E)
    (middle : ∀ i,x≤i → i<y → loss i+C*h i≤B)
    (right : ∀ i,y≤i → i<n → loss i=0) :
    cumul (fun i => wt i*loss i) n ≤ E*cumul wt x+B*(cumul wt y-cumul wt x)-C*(cumul (fun i => wt i*h i) y-cumul (fun i => wt i*h i) x) := by
  let f := fun i => wt i*loss i
  let g := fun i => wt i*h i
  have L := segment x f (fun i => E*wt i) 0 x (by omega) (by omega) (by
    intro i _ hi; dsimp only [f]; rw [Nat.mul_comm E]; exact Nat.mul_le_mul_left _ (left i hi))
  simp only [cumul,Nat.add_zero,distribute] at L
  have M := segment y (fun i => f i+C*g i) (fun i => B*wt i) x y xy (by omega) (by
    intro i hx hy; dsimp only [f,g]; have z := Nat.mul_le_mul_left (wt i) (middle i hx hy)
    rw [Nat.mul_add] at z; grind only)
  simp only [total_add,distribute] at M
  have R := segment n f (fun _ => 0) y n yn (by omega) (by
    intro i hy hi; dsimp only [f]; rw [right i hy hi,Nat.mul_zero]; omega)
  have nilsum (j : Nat) : cumul (fun _ => 0) j=0 := by induction j with | zero => rfl | succ j ih => simp [cumul,ih]
  simp only [nilsum,Nat.add_zero,Nat.zero_add] at R
  have mg := cumul_mono g xy; have mw := cumul_mono wt xy
  have cw := Nat.mul_le_mul_left B mw; have cg := Nat.mul_le_mul_left C mg
  change cumul f n≤E*cumul wt x+B*(cumul wt y-cumul wt x)-C*(cumul g y-cumul g x)
  rw [Nat.mul_sub,Nat.mul_sub]; omega

structure PrefixMass where
  ordinary : Nat → Nat
  weighted : Nat → Nat

def PrefixMass.check (t : PrefixMass) (g : Geometry) (wt : Nat → Nat) :=
  decide (t.ordinary 0=0 ∧ t.weighted 0=0) && rangeOK (fun i =>
    let a:=wt i/g.height i
    decide (0<g.height i ∧ (i+1≥g.size ∨ g.height i≤g.height (i+1)) ∧
      t.ordinary (i+1)=t.ordinary i+a ∧ t.weighted (i+1)=t.weighted i+a*g.height i)) 0 g.size

structure PrefixMass.Valid (t : PrefixMass) (g : Geometry) (w : Nat → Nat) : Prop where
  positive : ∀ i,i<g.size → 0<g.height i
  order : ∀ i j,i≤j → j<g.size → g.height i≤g.height j
  ordinary : ∀ i,i≤g.size → t.ordinary i=cumul (fun j => w j/g.height j) i
  weighted : ∀ i,i≤g.size → t.weighted i=cumul (fun j => (w j/g.height j)*g.height j) i

theorem PrefixMass.sound {t : PrefixMass} {g : Geometry} {wt : Nat → Nat} (test : t.check g wt=true) : t.Valid g wt := by
  obtain ⟨init,test⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨zero,base⟩ := of_decide_eq_true init
  have step (i : Nat) (hi : i<g.size) := of_decide_eq_true (each test i hi)
  refine ⟨(fun i hi => (step i hi).1),?_,?_,?_⟩
  · intro i j le hj
    induction le with
    | refl => omega
    | @step j h ih =>
      have a := (step j (by omega)).2.1.resolve_left (by omega); exact Nat.le_trans (ih (by omega)) a
  · intro i hi; induction i with
    | zero => exact zero
    | succ i ih => rw [(step i (by omega)).2.2.1,ih (by omega),cumul]
  · intro i hi; induction i with
    | zero => exact base
    | succ i ih => rw [(step i (by omega)).2.2.2,ih (by omega),cumul]

end CoveringSystems.Census.Summary
