import CoveringSystems.BandWeights

namespace CoveringSystems.BandSieve
open PrimeIndex

structure Weights where
  z : Rat
  two : Rat
  three : Rat

def lawWeights (m : Law) : Weights :=
  ⟨event m (·==1),event m (·==2),event m (·==3)⟩

def twos (xs : List Weights) (k : Nat) := coeff (xs.map (fun x => (x.z,x.two))) k

def oneThree : List Weights → Nat → Rat
  | [],_ => 0
  | x::xs,0 => x.z*oneThree xs 0+x.three*twos xs 0
  | x::xs,k+1 => x.z*oneThree xs (k+1)+x.two*oneThree xs k+x.three*twos xs (k+1)

def selectTwo : List Nat → Nat → Rat
  | [],0 => 1
  | [],_+1 => 0
  | d::ds,0 => flag (d==1)*selectTwo ds 0
  | d::ds,k+1 => flag (d==1)*selectTwo ds (k+1)+flag (d==2)*selectTwo ds k

def selectThree : List Nat → Nat → Rat
  | [],_ => 0
  | d::ds,0 => flag (d==1)*selectThree ds 0+flag (d==3)*selectTwo ds 0
  | d::ds,k+1 => flag (d==1)*selectThree ds (k+1)+flag (d==2)*selectThree ds k+
       flag (d==3)*selectTwo ds (k+1)

private theorem separate (m : Law) (ms : List Law) (test : Nat → Bool) (f : List Nat → Rat) :
    average (m::ms) (fun ds => flag (test ds.head!)*f ds.tail) = event m test*average ms f := by
  rw [average]
  change mass m (fun d => average ms (fun ds => flag (test d)*f ds))=_
  have eq (d : Nat) : average ms (fun ds => flag (test d)*f ds) = flag (test d)*average ms f := by
    simpa only [Rat.mul_comm (flag (test d))] using avg_scale ms f (flag (test d))
  rw [funext eq,mass_mul_right]; rfl

theorem two_exact (ms : List Law) (k : Nat) :
    average ms (fun ds => selectTwo ds k)=twos (ms.map lawWeights) k := by
  induction ms generalizing k with
  | nil => cases k <;> rfl
  | cons m ms ih =>
    cases k with
    | zero =>
      change mass m (fun d => average ms (fun ds => flag (d==1)*selectTwo ds 0))=_
      have eq := separate m ms (·==1) (fun ds => selectTwo ds 0)
      rw [average] at eq
      exact eq.trans (by rw [ih]; rfl)
    | succ k =>
      change mass m (fun d => average ms (fun ds => flag (d==1)*selectTwo ds (k+1)+flag (d==2)*selectTwo ds k))=_
      simp only [avg_add,mass_add]
      have x := separate m ms (·==1) (fun ds => selectTwo ds (k+1))
      have y := separate m ms (·==2) (fun ds => selectTwo ds k)
      rw [average] at x y
      change mass m (fun d => average ms (fun ds => flag (d==1)*selectTwo ds (k+1)))=_ at x
      change mass m (fun d => average ms (fun ds => flag (d==2)*selectTwo ds k))=_ at y
      rw [x,y,ih,ih]; rfl

theorem three_exact (ms : List Law) (k : Nat) :
    average ms (fun ds => selectThree ds k)=oneThree (ms.map lawWeights) k := by
  induction ms generalizing k with
  | nil => rfl
  | cons m ms ih =>
    have sep (d : Nat) (f : List Nat → Rat) :
        mass m (fun n => average ms (fun ds => flag (n==d)*f ds))=event m (·==d)*average ms f :=
      separate m ms (·==d) f
    cases k with
    | zero =>
      rw [average]; simp only [selectThree,avg_add,mass_add,sep,ih,two_exact]
      rfl
    | succ k =>
      rw [average]; simp only [selectThree,avg_add,mass_add,sep,ih,two_exact]
      rfl

def permissible (x : Weights) := 0<x.z ∧ 0≤x.two ∧ 0≤x.three

private theorem two_nonneg (xs : List Weights) (pos : ∀ x∈xs, permissible x) (k : Nat) :
    0≤twos xs k := by
  induction xs generalizing k with
  | nil => cases k <;> simp only [twos,coeff,List.map_nil] <;> decide +kernel
  | cons x xs ih =>
    have ⟨hz,ht,_⟩ := pos x (by simp)
    have h := ih (fun q hq => pos q (by simp [hq]))
    cases k with
    | zero => exact Rat.mul_nonneg (Rat.le_of_lt hz) (h 0)
    | succ k => exact Rat.add_nonneg (Rat.mul_nonneg (Rat.le_of_lt hz) (h _)) (Rat.mul_nonneg ht (h _))

theorem oneThree_le (xs : List Weights) (pos : ∀ x∈xs, permissible x) (k : Nat) :
    oneThree xs k ≤ twos xs k*(xs.map (fun x => x.three/x.z)).sum := by
  induction xs generalizing k with
  | nil => simp only [oneThree,List.map_nil,List.sum_nil,Rat.mul_zero]; exact Rat.le_refl
  | cons x xs ih =>
    have ⟨hz,ht,hs⟩ := pos x (by simp)
    have tail := fun q hq => pos q (List.mem_cons_of_mem x hq)
    have hz' := Rat.le_of_lt hz
    have can := Rat.div_mul_cancel (a:=x.three) (Rat.ne_of_gt hz)
    let r := (xs.map (fun x => x.three/x.z)).sum
    have h (j : Nat) := Rat.mul_le_mul_of_nonneg_left (ih tail j) hz'
    cases k with
    | zero =>
      change x.z*oneThree xs 0+x.three*twos xs 0≤(x.z*twos xs 0)*(x.three/x.z+r)
      have id : x.z*twos xs 0*(x.three/x.z)=x.three*twos xs 0 := by
        calc
          _ = (x.three/x.z*x.z)*twos xs 0 := by grind only
          _ = _ := by rw [can]
      have h0 : x.z*oneThree xs 0≤x.z*(twos xs 0*r) := h 0
      grind only
    | succ k =>
      change x.z*oneThree xs (k+1)+x.two*oneThree xs k+x.three*twos xs (k+1) ≤
        (x.z*twos xs (k+1)+x.two*twos xs k)*(x.three/x.z+r)
      have h1 : x.z*oneThree xs (k+1)≤x.z*(twos xs (k+1)*r) := h (k+1)
      have h2 := Rat.mul_le_mul_of_nonneg_left (ih tail k) ht
      change x.two*oneThree xs k ≤ x.two*(twos xs k*r) at h2
      have h3 := Rat.mul_nonneg (Rat.mul_nonneg ht (two_nonneg xs tail k))
        (Rat.mul_nonneg hs (Rat.le_of_lt (Rat.inv_pos.mpr hz)))
      have id : x.z*twos xs (k+1)*(x.three/x.z)=x.three*twos xs (k+1) := by
        calc
          _ = (x.three/x.z*x.z)*twos xs (k+1) := by grind only
          _ = _ := by rw [can]
      grind only

end CoveringSystems.BandSieve
