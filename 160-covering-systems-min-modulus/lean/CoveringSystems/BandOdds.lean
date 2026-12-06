import CoveringSystems.BandHinge

namespace CoveringSystems.BandSieve
open DivisorModel PrimeStage PrimeIndex

def atPrime (b : PrimeStage) := lawWeights (sizeLaw b)

private theorem eq_atom (b : PrimeStage) {e : Nat} (he : e≤b.depth) :
    event (sizeLaw b) (·==e+1)=((e+1 : Nat):Rat)*Exponent.atom b.u (Fibre.cap b.δ) e := by
  have eq (d : Nat) : (d==e+1)=decide (d=e+1) := by
    by_cases h : d=e+1 <;> simp [h]
  rw [funext eq]; exact size_atom b he

theorem atPrime_facts (b : PrimeStage) (dep : 2≤b.depth) (bound : Fibre.cap b.δ < (b.prime:Rat)) :
    let x := atPrime b
    let c := Fibre.cap b.δ
    let p := (b.prime:Rat)
    permissible x ∧ x.z=1-c*b.u ∧ x.two≤2*c*b.u ∧ x.three≤3*c*b.u^2 ∧
      x.two/x.z≤2*c/(p-c) ∧ x.three/x.z≤3*c/(p*(p-c)) := by
  let c := Fibre.cap b.δ
  let p := (b.prime:Rat)
  let x := atPrime b
  have up : p*b.u=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (by have := b.oneLt; omega)))
  have hp : 0<p := Rat.natCast_pos.mpr (by have := b.oneLt; omega)
  have hc : 0<c := Fibre.cap_pos b.delta_lt
  have hu := Rat.le_of_lt b.u_pos
  have h1 := b.u_le_one
  have z : x.z=1-c*b.u := by
    change event (sizeLaw b) (·==1)=_; rw [eq_atom (e:=0) b (Nat.zero_le _)]
    simp [Exponent.atom,c]
  have two : x.two=2*c*(1-b.u)*b.u := by
    change event (sizeLaw b) (·==2)=_; rw [eq_atom (e:=1) b (by omega)]
    simp only [Exponent.atom,Nat.reduceEqDiff,ite_false,Rat.pow_one ]; dsimp [c]; grind only
  have three : x.three=3*c*(1-b.u)*b.u^2 := by
    change event (sizeLaw b) (·==3)=_; rw [eq_atom (e:=2) b dep]
    simp only [Exponent.atom,Nat.reduceEqDiff,ite_false ]; dsimp [c]; grind only
  have pz : p*x.z=p-c := by rw [z]; have H := congrArg (·*c) up; grind only
  have xz : 0<x.z := by
    have H := Rat.mul_lt_mul_of_pos_right bound b.u_pos
    change c*b.u < p*b.u at H; rw [up] at H; rw [z]; grind only
  have q0 : 0≤1-b.u := by grind only
  have A : 0≤2*c*b.u := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt hc)) hu
  have B : 0≤3*c*b.u^2 := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt hc)) (Rat.pow_nonneg hu)
  have two0 := Rat.mul_nonneg A q0
  have three0 := Rat.mul_nonneg B q0
  have tl := Rat.mul_le_mul_of_nonneg_left (show 1-b.u≤1 by grind only) A
  have th := Rat.mul_le_mul_of_nonneg_left (show 1-b.u≤1 by grind only) B
  have h2 : x.two≤2*c*b.u := by rw [two]; grind only
  have h3 : x.three≤3*c*b.u^2 := by rw [three]; grind only
  refine ⟨⟨xz,by rw [two]; grind only,by rw [three]; grind only⟩,z,h2,h3,?_,?_⟩
  · have den : 0<p-c := by grind only
    apply Rat.le_of_mul_le_mul_right _ den
    rw [Rat.div_mul_cancel (Rat.ne_of_gt den),← pz]
    have eq : x.two/x.z*(p*x.z)=x.two*p := by
      calc
        _ = (x.two/x.z*x.z)*p := by grind only
        _ = _ := by rw [Rat.div_mul_cancel (Rat.ne_of_gt xz)]
    rw [eq]
    have h := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt hp)
    rw [Rat.mul_assoc (2*c),Rat.mul_comm b.u p,up,Rat.mul_one] at h; exact h
  · have den : 0<p*(p-c) := Rat.mul_pos hp (by grind only)
    apply Rat.le_of_mul_le_mul_right _ den
    rw [Rat.div_mul_cancel (Rat.ne_of_gt den),← pz]
    have eq : x.three/x.z*(p*(p*x.z))=x.three*(p*p) := by
      calc
        _ = (x.three/x.z*x.z)*(p*p) := by grind only
        _ = _ := by rw [Rat.div_mul_cancel (Rat.ne_of_gt xz)]
    rw [eq]
    have h := Rat.mul_le_mul_of_nonneg_right h3 (Rat.mul_nonneg (Rat.le_of_lt hp) (Rat.le_of_lt hp))
    have unit : b.u^2*(p*p)=1 := by calc
      _ = (p*b.u)*(p*b.u) := by grind only
      _ = _ := by rw [up,Rat.one_mul]
    rw [Rat.mul_assoc (3*c),unit,Rat.mul_one] at h; exact h

theorem outside_weight (b : PrimeStage) (dep : 2≤b.depth) :
    event (sizeLaw b) outside ≤ Fibre.cap b.δ*b.u^3*(4+inverseGap b) := by
  have L := size_tail b (k:=2) dep
  have eq : event (sizeLaw b) outside=event (sizeLaw b) (fun d => decide (4≤d)) := by
    unfold event; rw [sizeLaw_mean,sizeLaw_mean]; apply mass_congr
    intro e; congr 2; unfold outside; simp
  rw [eq]; rw [show ((2:Nat):Rat)+2=4 by decide +kernel] at L; exact L

/-- The probability of exactly j doubles is bounded by the all-zero weight
times the jth power of the odds sum divided by j factorial. -/
theorem doubles_bound (xs : List Weights) (positive : ∀ x∈xs, permissible x) (j : Nat) :
    (factorial j:Rat)*twos xs j ≤ (xs.map Weights.z).prod*((xs.map (fun x => x.two/x.z)).sum)^j := by
  let ps := xs.map (fun x => (x.z,x.two))
  have hz (x : Rat × Rat) (h : x∈ps) : 0<x.1 := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h; exact (positive y hy).1
  have ratio : ∀ r∈xs.map (fun x => x.two/x.z), 0≤r := by
    intro r mem; obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    exact Rat.mul_nonneg (positive x h).2.1 (Rat.le_of_lt (Rat.inv_pos.mpr (positive x h).1))
  have zeroPos (ys : List Weights) (h : ∀ x∈ys,permissible x) : 0≤(ys.map Weights.z).prod := by
    induction ys with
    | nil => decide
    | cons x ys ih => exact Rat.mul_nonneg (Rat.le_of_lt (h x (by simp)).1) (ih (fun q hq => h q (by simp [hq])))
  have H := Rat.mul_le_mul_of_nonneg_left (factorial_bound _ ratio j) (zeroPos xs positive)
  unfold twos; rw [coeff_exact _ hz]
  have e1 : (ps.map Prod.fst).prod=(xs.map Weights.z).prod := by simp [ps,List.map_map,Function.comp_def]
  have e2 : ps.map (fun x => x.2/x.1)=xs.map (fun x => x.two/x.z) := by simp [ps,List.map_map,Function.comp_def]
  rw [e1,e2]; grind only

end CoveringSystems.BandSieve
