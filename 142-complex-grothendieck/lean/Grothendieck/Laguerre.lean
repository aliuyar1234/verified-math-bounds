import Grothendieck.CellProjection
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open Polynomial Finset
open scoped Polynomial

namespace Grothendieck.Radial

/-- Coefficients of the signed associated Laguerre polynomial, including
the normalization by the order factorial. -/
def lagCoeff (u m j : ℕ) : ℚ := (-1:ℚ)^(u+j)*(u+m).choose (j+m)/j.factorial

noncomputable def lag (u m : ℕ) : ℚ[X] :=
  ∑ j∈range (u+1), monomial j (lagCoeff u m j)

theorem lag_coeff (u m j : ℕ) : (lag u m).coeff j=lagCoeff u m j := by
  simp only [lag,finsetSum_coeff,coeff_monomial]
  by_cases h : j≤u
  · rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp
    · intro k _ hk; simp [hk]
  · have hh : u+m<j+m := by omega
    rw [show lagCoeff u m j=0 by simp [lagCoeff,Nat.choose_eq_zero_of_lt hh]]
    apply sum_eq_zero
    intro k hk
    have := mem_range.mp hk
    simp [show k≠j by omega]

private theorem choose_edge (n r : ℕ) :
    (n.choose r:ℚ)*(n+1)=((n+1).choose r:ℚ)*(n+1-r) := by
  by_cases h : r≤n+1
  · exact_mod_cast Nat.choose_mul_succ_eq n r
  · rw [Nat.choose_eq_zero_of_lt (by omega : n<r),Nat.choose_eq_zero_of_lt (by omega : n+1<r)]
    simp

private theorem next (u m j : ℕ) :
    (u+1)*lagCoeff (u+1) m (j+1) =
      lagCoeff u m j-(u+m+1+(j+1))*lagCoeff u m (j+1) := by
  let n := u+m
  let r := j+m
  have hh : (n.choose r:ℚ)*(n+1)=((n+1).choose (r+1):ℚ)*(r+1) := by
    exact_mod_cast (Nat.mul_comm (n.choose r) (n+1)).trans (Nat.add_one_mul_choose_eq n r)
  have hv : ((n+1).choose (r+1):ℚ)=(n.choose r:ℚ)+n.choose (r+1) := by exact_mod_cast Nat.choose_succ_succ n r
  dsimp [n,r] at hh hv
  push_cast at hh
  have key : ((u:ℚ)+1)*((u+m+1).choose (j+m+1):ℚ)=
      (j+1)*(↑((u+m).choose (j+m)):ℚ)+(u+m+1+(j+1))*((u+m).choose (j+m+1):ℚ) := by
    linear_combination hh+((u:ℚ)+m+1+(j+1))*hv
  unfold lagCoeff
  rw [show u+1+m=(u+m)+1 by omega,show j+1+m=(j+m)+1 by omega,Nat.factorial_succ]
  rw [show u+1+(j+1)=(u+j)+2 by omega,show u+(j+1)=u+j+1 by omega,pow_succ (-1:ℚ) (u+j+1),pow_succ (-1:ℚ) (u+j)]
  push_cast
  have hj : (j.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hn : (j:ℚ)+1≠0 := by positivity
  field_simp [hj,hn]
  linear_combination key

private theorem next_zero (u m : ℕ) :
    (u+1)*lagCoeff (u+1) m 0= -(u+m+1)*lagCoeff u m 0 := by
  have hh := choose_edge (u+m) m
  unfold lagCoeff
  rw [show (u+1+m)=(u+m)+1 by omega]
  simp only [Nat.add_zero,zero_add,Nat.factorial_zero,Nat.cast_one,div_one,pow_succ,Nat.cast_add] at *
  linear_combination ((-1:ℚ)^u)*hh

private theorem derivative_coeff (u m j : ℕ) :
    (j:ℚ)*lagCoeff (u+1) m j=(u+1)*lagCoeff (u+1) m j+(u+1+m)*lagCoeff u m j := by
  have hh := choose_edge (u+m) (j+m)
  unfold lagCoeff
  rw [show u+1+m=(u+m)+1 by omega,show u+1+j=(u+j)+1 by omega,pow_succ]
  push_cast at hh
  have hj : (j.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp [hj]
  linear_combination -hh

/-- The first-order identity used to differentiate the endpoint antiderivative. -/
theorem lag_raise (u m : ℕ) :
    C ((u:ℚ)+1)*lag (u+1) m =
      X*lag u m-C ((u:ℚ)+m+1)*lag u m-X*(lag u m).derivative := by
  ext j
  cases j with
  | zero =>
    simp [lag_coeff]
    linear_combination next_zero u m
  | succ j =>
    simp only [coeff_C_mul,coeff_sub,coeff_X_mul,coeff_derivative,lag_coeff]
    linear_combination next u m j

theorem lag_derivative (u m : ℕ) :
    X*(lag (u+1) m).derivative=C ((u:ℚ)+1)*lag (u+1) m+C ((u:ℚ)+1+m)*lag u m := by
  ext j
  cases j with
  | zero => simpa [coeff_C_mul,lag_coeff] using derivative_coeff u m 0
  | succ j =>
    simp only [coeff_C_mul,coeff_add,coeff_X_mul,coeff_derivative,lag_coeff]
    simpa [mul_comm] using derivative_coeff u m (j+1)

theorem lag_three_term (u m : ℕ) :
    C ((u:ℚ)+2)*lag (u+2) m=
      (X-C (2*(u+1:ℚ)+m+1))*lag (u+1) m-C ((u:ℚ)+1+m)*lag u m := by
  have hh := lag_raise (u+1) m
  rw [lag_derivative] at hh
  push_cast at hh ⊢
  simp only [map_add,map_mul,map_one,map_ofNat] at hh ⊢
  linear_combination hh

noncomputable def realLag (u m : ℕ) : ℝ[X] := (lag u m).map (Rat.castHom ℝ)

private theorem realLag_raise (u m : ℕ) (s : ℝ) :
    (u+1)*(realLag (u+1) m).eval s =
    (s-(u+m+1))*(realLag u m).eval s-s*(realLag u m).derivative.eval s := by
  have hh := congrArg (fun p : ℚ[X] => (p.map (Rat.castHom ℝ)).eval s) (lag_raise u m)
  simp only [Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,eval_mul,eval_C,eval_X,eval_sub,
    ← Polynomial.derivative_map,Rat.coe_castHom,Rat.cast_add,Rat.cast_natCast,Rat.cast_one] at hh
  dsimp only [realLag]
  linear_combination hh

noncomputable def value (r : ℝ) (u m : ℕ) : ℝ := r^m*Real.exp (-(r^2))*(realLag u m).eval (r^2)
noncomputable def cell (a b : ℝ) (u m : ℕ) : ℝ := ∫ r in a..b, 2*r*value r u m

private theorem value_derivative (u m : ℕ) (r : ℝ) :
    HasDerivAt (fun x => x^2*value x u m)
      (-((u+1)*(2*r*value r (u+1) m)+(u+m/2)*(2*r*value r u m))) r := by
  let L := realLag u m
  have hp := (L.hasDerivAt (r^2)).comp r (hasDerivAt_pow 2 r)
  have he := ((hasDerivAt_pow 2 r).neg).exp
  have hh := ((hasDerivAt_pow (m+2) r).mul he).mul hp
  have h₀ (x : ℝ) : x^2*value x u m =
      (x^(m+2)*Real.exp (-(x^2)))*L.eval (x^2) := by dsimp [value,L]; rw [pow_add]; ring
  simp_rw [h₀]
  convert! hh using 1
  have hraise := realLag_raise u m (r^2)
  dsimp [value,L]
  simp only [Nat.reduceSubDiff,Nat.cast_add,Nat.cast_ofNat,Function.comp_apply] at *
  simp only [pow_add,pow_one] at *
  linear_combination (norm := ring_nf) -(2*r*r^m*Real.exp (-(r^2)))*hraise

theorem cell_raise (a b : ℝ) (u m : ℕ) :
    (u+1)*cell a b (u+1) m =
      a^2*value a u m-b^2*value b u m-(u+m/2)*cell a b u m := by
  have hv (k : ℕ) : Continuous (fun x : ℝ => value x k m) := by unfold value; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (fun x _ => value_derivative u m x)
    ((show Continuous (fun r : ℝ => -((u+1)*(2*r*value r (u+1) m)+(u+m/2)*(2*r*value r u m))) by fun_prop).intervalIntegrable a b)
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  unfold cell
  linarith

theorem value_step (r : ℝ) (u m : ℕ) :
    (u+2)*value r (u+2) m=(r^2-(2*(u+1)+m+1))*value r (u+1) m-(u+1+m)*value r u m := by
  have hh := congrArg (fun p : ℚ[X] => (p.map (Rat.castHom ℝ)).eval (r^2)) (lag_three_term u m)
  simp [Polynomial.map_sub,Polynomial.map_mul] at hh
  dsimp [value,realLag]
  linear_combination (norm := ring_nf) r^m*Real.exp (-(r^2))*hh

private theorem lag_zero (m : ℕ) : lag 0 m=1 := by
  simp [lag,lagCoeff]

theorem value_zero (r : ℝ) (m : ℕ) : value r 0 m=r^m*Real.exp (-(r^2)) := by
  simp [value,realLag,lag_zero]

theorem value_one (r : ℝ) (m : ℕ) :
    value r 1 m=(r^2-(m+1))*value r 0 m := by
  have hh := realLag_raise 0 m (r^2)
  simp [realLag,lag_zero] at hh
  simp only [value,realLag,lag_zero,Polynomial.map_one,eval_one,mul_one]
  rw [hh]; ring

theorem cell_zero (a b : ℝ) (m : ℕ) : cell a b 0 m=2*moment a b (m+1) := by
  simp only [cell,value_zero,moment,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [pow_succ]; ring

private theorem lag_weight (u m k : ℕ) (hk : k≤u) :
    (wickWeight u (u+m) k:ℚ)=u.factorial*lagCoeff u m (u-k) := by
  have hc : (u.choose k:ℚ)*k.factorial*(u-k).factorial=u.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hs : (u+m).choose (u-k+m)=(u+m).choose k := Nat.choose_symm_of_eq_add (by omega)
  have he : (-1:ℚ)^(u+(u-k))=(-1:ℚ)^k := by
    rw [show u+(u-k)=k+2*(u-k) by omega,pow_add,pow_mul]; norm_num
  rw [lagCoeff,hs,he,← hc]
  simp only [wickWeight,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_neg,Int.cast_one]
  field_simp

private theorem cell_sum (a b : ℝ) (u m : ℕ) :
    cell a b u m=∑ j∈range (u+1), (2*(lagCoeff u m j:ℝ))*moment a b (m+2*j+1) := by
  have he (r : ℝ) : 2*r*value r u m = ∑ j∈range (u+1), (2*(lagCoeff u m j:ℝ))*
      (r^(m+2*j+1)*Real.exp (-r^2)) := by
    simp only [value,realLag,lag,Polynomial.map_sum,Polynomial.map_monomial,eval_finsetSum,eval_monomial,
      Rat.coe_castHom,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_add,pow_add,pow_mul]; ring
  unfold cell moment
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun j _ => (show Continuous (fun r : ℝ =>
    (2*(lagCoeff u m j:ℝ))*(r^(m+2*j+1)*Real.exp (-r^2))) by fun_prop).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]

theorem wickCell_eq_cell (a b : ℝ) (u m : ℕ) :
    Harmonic.wickCell a b u (u+m) = u.factorial*cell a b u m := by
  unfold Harmonic.wickCell
  rw [min_eq_left (by omega),cell_sum,Finset.mul_sum,← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j≤u := by simpa using hj
  have hk : u-j≤u := Nat.sub_le .. 
  have hh : (wickWeight u (u+m) (u-j):ℝ)=u.factorial*(lagCoeff u m j:ℝ) := by
    have hw := lag_weight u m (u-j) hk
    rw [show u-(u-j)=j by omega] at hw
    exact_mod_cast hw
  change _=_
  rw [show u+1-1-j=u-j by omega,hh,
    show (u-(u-j))+(u+m-(u-j))+1=m+2*j+1 by omega]
  ring

theorem wickCell_swap (a b : ℝ) (i j : ℕ) : Harmonic.wickCell a b i j=Harmonic.wickCell a b j i := by
  unfold Harmonic.wickCell
  rw [min_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [wickWeight,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_neg,Int.cast_one]
  rw [Nat.add_comm (i-k) (j-k)]; ring

end Grothendieck.Radial
