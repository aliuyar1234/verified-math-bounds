import Grothendieck.AngularError
import Grothendieck.PolynomialPacking

open Polynomial Finset
open scoped Polynomial
namespace Grothendieck.Harmonic

noncomputable def angularPolynomial (P Q : ℤ[X]) (den N : ℕ) (e : ℕ → ℕ → ℕ) : ℤ[X] :=
  ∑ D∈range (N+1), ∑ E∈range (N+1), if D+E≤N then
    C ((e D E:ℤ)*(den:ℤ)^(N-(D+E)))*(P^D*Q^E) else 0

private theorem truncate_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) {n N : ℕ} (h : n≤N)
    (hz : ∀ k, n<k → f k=0) :
    ∑ k∈range (N+1),f k=∑ k∈range (n+1),f k := by
  symm
  apply sum_subset_zero_on_sdiff (range_mono (Nat.succ_le_succ h))
  · intro k hk
    have hh := (mem_sdiff.mp hk).2
    exact hz k (by simp at hh; omega)
  · intro _ _; rfl

theorem angularPolynomial_coeff (t : RadialInput) (s : Array ℤ) (p q : ℚ) (neg : Bool)
    (P Q : ℤ[X]) {den N n : ℕ} (hn : n≤N)
    (hP : P.map (Int.castRingHom ℚ)=C (den:ℚ)*rationalPre p false)
    (hQ : Q.map (Int.castRingHom ℚ)=C (den:ℚ)*rationalPre q neg) :
    ((angularPolynomial P Q den N (tickSum t s)).coeff n:ℚ)=
      (den:ℚ)^N*energyGrid*angularCenter t s p q neg n := by
  let c (D E : ℕ) := preCoefficient p q neg n D E
  let f (D E : ℕ) : ℚ := (den:ℚ)^N*(tickSum t s D E:ℚ)*c D E
  have hz (D E : ℕ) (h : n<D+E) : f D E=0 := by
    simp only [f,c,preCoefficient_zero _ _ _ h,mul_zero]
  have power (D E : ℕ) : (((P^D*Q^E).coeff n:ℤ):ℚ)=
      (den:ℚ)^(D+E)*c D E := by
    change (Int.castRingHom ℚ) _=_
    rw [← coeff_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,hP,hQ,mul_pow,mul_pow,
      mul_mul_mul_comm,← C_pow,← C_pow,← C_mul,coeff_C_mul,pow_add]
    rfl
  have term (D E : ℕ) :
      ((if D+E≤N then C ((tickSum t s D E:ℤ)*(den:ℤ)^(N-(D+E)))*(P^D*Q^E) else 0:ℤ[X]).coeff n:ℚ)=f D E := by
    by_cases h : D+E≤N
    · simp only [ite_eq_left h,coeff_C_mul,Int.cast_mul,Int.cast_natCast,Int.cast_pow,power,f]
      have he : (den:ℚ)^N=(den:ℚ)^(N-(D+E))*(den:ℚ)^(D+E) := by rw [← pow_add,Nat.sub_add_cancel h]
      rw [he]
      ring
    · rw [ite_eq_right h,coeff_zero,Int.cast_zero,hz _ _ (by omega)]
  simp only [angularPolynomial,finsetSum_coeff,Int.cast_sum,term]
  have inner (d : ℕ) := truncate_sum (f d) hn (fun E h => hz d E (by omega))
  simp_rw [inner]
  rw [truncate_sum (fun D => ∑ E∈range (n+1), f D E) hn (fun D h =>
    sum_eq_zero fun E _ => hz D E (by omega))]
  simp only [angularCenter,mul_sum]
  apply sum_congr rfl
  intro D _
  apply sum_congr rfl
  intro E _
  have hg : (energyGrid:ℚ)≠0 := by norm_num [energyGrid]
  have hh (a b c g : ℚ) (hg : g≠0) : a*b*c=(a*g)*(c*(b/g)) := by field_simp
  exact hh _ _ _ _ hg

end Grothendieck.Harmonic
