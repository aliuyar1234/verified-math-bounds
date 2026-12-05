import Grothendieck.SpectralWitness
import Mathlib.Algebra.Polynomial.Expand

open Finset Polynomial
open scoped Polynomial
namespace Grothendieck.Harmonic

theorem triangle_reindex {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → ℕ → R) :
    (∑ d∈range (N+1),∑ e∈range (N+1),if d+e≤N then f d e else 0)=
    ∑ t∈range (N+1),∑ d∈range (t+1),f d (t-d) := by
  have cut (t : ℕ) (ht : t≤N) :
      (∑ d∈range (N+1),if d≤t then f d (t-d) else 0)=∑ d∈range (t+1),f d (t-d) := by
    symm
    apply sum_subset_zero_on_sdiff (range_mono (by omega : t+1≤N+1))
    · intro d hd
      have hh := (mem_sdiff.mp hd).2
      simp only [mem_range] at hh
      simp [show ¬d≤t by omega]
    · intro d hd
      simp [show d≤t from Nat.le_of_lt_succ (mem_range.mp hd)]
  rw [← sum_congr rfl (fun t ht => cut t (Nat.le_of_lt_succ (mem_range.mp ht)))]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have hd' := mem_range.mp hd
  let L := N+1-d
  have hL : d+L=N+1 := by dsimp [L]; omega
  have lhs : (∑ e∈range (N+1),if d+e≤N then f d e else 0)=∑ e∈range L,f d e := by
    symm
    apply sum_subset_zero_on_sdiff (range_mono (by dsimp [L]; omega : L≤N+1))
    · intro e he
      have hh := (mem_sdiff.mp he).2
      simp only [mem_range,L] at hh
      simp [show ¬d+e≤N by omega]
    · intro e he
      have hh := mem_range.mp he
      simp only [L] at hh
      simp [show d+e≤N by omega]
  rw [lhs]
  change _=∑ x∈range (N+1),if d≤x then f d (x-d) else 0
  rw [← hL,sum_range_add]
  have z : (∑ t∈range d,if d≤t then f d (t-d) else 0)=0 :=
    sum_eq_zero fun t ht => ite_eq_right (Nat.not_le_of_lt (mem_range.mp ht))
  simp [z]

noncomputable def linearCov (den a : ℕ) (neg : Bool) : ℤ[X] :=
  if neg then C ((a:ℤ)-den)+C (a:ℤ)*X else C ((den:ℤ)-a)-C (a:ℤ)*X

theorem covTerms_layer (den a : ℕ) (neg : Bool) :
    sparsePolynomial (covTerms den a neg)=X*expand ℤ 2 (linearCov den a neg) := by
  cases neg <;> simp [covTerms,sparsePolynomial,linearCov,Polynomial.expand_X] <;> ring

noncomputable def homogeneous (A B : ℤ[X]) (e : ℕ → ℕ → ℕ) (t : ℕ) : ℤ[X] :=
  ∑ d∈range (t+1),C (e d (t-d):ℤ)*(A^d*B^(t-d))

theorem angularPolynomial_layers (A B : ℤ[X]) (den N : ℕ) (e : ℕ → ℕ → ℕ) :
    angularPolynomial (X*expand ℤ 2 A) (X*expand ℤ 2 B) den N e =
    ∑ t∈range (N+1), C ((den:ℤ)^(N-t))*(X^t*expand ℤ 2 (homogeneous A B e t)) := by
  unfold angularPolynomial
  rw [triangle_reindex]
  apply sum_congr rfl
  intro t _
  simp only [homogeneous,map_sum,map_mul,map_pow,expand_C,mul_sum]
  apply sum_congr rfl
  intro d hd
  have ht := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hd))
  have hx : (X:ℤ[X])^d*X^(t-d)=X^t := by rw [← pow_add,show d+(t-d)=t by omega]
  rw [ht,mul_pow,mul_pow]
  linear_combination C ((e d (t-d):ℤ))*((C (den:ℤ))^(N-t))*
    ((expand ℤ 2 A)^d*(expand ℤ 2 B)^(t-d))*hx

theorem columnTicks_even (w : ℤ) (d e : ℕ) (h : (d+e)%2=0) :
    columnTicks w d e=0 := by simp [columnTicks,h]

def columnEnergy (cols : Array ℤ) (d e : ℕ) : ℕ := columnTicks (cols[e]?.getD 0) d e

theorem homogeneous_even (A B : ℤ[X]) (cols : Array ℤ) (j : ℕ) :
    homogeneous A B (columnEnergy cols) (2*j)=0 := by
  apply sum_eq_zero
  intro d hd
  have hh := mem_range.mp hd
  simp [columnEnergy,columnTicks,show d+(2*j-d)=2*j by omega]

theorem sum_pairs {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ i∈range (2*n),f i=∑ j∈range n,(f (2*j)+f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ,add_assoc]

noncomputable def layer (c : CovNumbers) (cols : Array ℤ) (j : ℕ) : ℤ[X] :=
  homogeneous (linearCov c.den c.p false) (linearCov c.den c.q c.neg) (columnEnergy cols) (2*j+1)

theorem angularPolynomial_odd (c : CovNumbers) (cols : Array ℤ) {cut : ℕ} (hcut : 0<cut) (k : ℕ) :
    (angularPolynomial (sparsePolynomial (covTerms c.den c.p false)) (sparsePolynomial (covTerms c.den c.q c.neg))
      c.den (2*cut-1) (columnEnergy cols)).coeff (2*k+1)=
    ∑ j∈range cut, if j≤k then (c.den:ℤ)^(2*cut-1-(2*j+1))*(layer c cols j).coeff (k-j) else 0 := by
  rw [covTerms_layer,covTerms_layer,angularPolynomial_layers,show 2*cut-1+1=2*cut by omega,sum_pairs,finsetSum_coeff]
  apply sum_congr rfl
  intro j _
  simp only [homogeneous_even,map_zero,mul_zero,zero_add,coeff_C_mul,coeff_X_pow_mul']
  by_cases h : j≤k
  · rw [ite_eq_left h,ite_eq_left (by omega : 2*j+1≤2*k+1),show 2*k+1-(2*j+1)=2*(k-j) by omega,coeff_expand_mul' (by decide : 0<2)]
    rfl
  · simp [h]

end Grothendieck.Harmonic
