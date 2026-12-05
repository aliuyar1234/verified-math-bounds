import Grothendieck.PackedMatrix

open Polynomial Finset
open scoped Polynomial
namespace Grothendieck.Harmonic

private theorem pack_eq_evalSum (B : ℤ) (P : ℤ[X]) (n : ℕ) :
    pack B (List.ofFn (fun j : Fin n => P.coeff j.val))=∑ j∈range n,P.coeff j*B^j := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact packVector_eq B _

private theorem eval_low_mod (B : ℤ) (P : ℤ[X]) (n : ℕ) :
    P.eval B % B^n=(∑ j∈range n,P.coeff j*B^j)%B^n := by
  have he := P.eval_eq_sum_range' (show P.natDegree<n+(P.natDegree+1) by omega) B
  rw [he,sum_range_add]
  have hx : (∑ j∈range (P.natDegree+1),P.coeff (n+j)*B^(n+j))=
      (∑ j∈range (P.natDegree+1),P.coeff (n+j)*B^j)*B^n := by
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  rw [hx,Int.add_mul_emod_self_right]

private theorem biased_pack_range (B D : ℤ) (hB : 0<B) (l : List ℤ)
    (h : ∀ x∈l,0≤x+D ∧ x+D<B) : 0≤pack B l+offset B D l.length ∧ pack B l+offset B D l.length<B^l.length := by
  induction l with
  | nil => simp [pack,offset]
  | cons a l ih =>
    obtain ⟨hl,hu⟩ := h a (List.mem_cons_self ..)
    obtain ⟨hl',hu'⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [pack,List.length_cons,offset,pow_succ']
    constructor
    · nlinarith [mul_nonneg hB.le hl']
    · have hmul := mul_le_mul_of_nonneg_left (show pack B l+offset B D l.length≤B^l.length-1 by omega) hB.le
      linarith

/-- All coefficients below the cutoff are encoded by one modular evaluation.
The digit bounds apply only to the low coefficients. -/
theorem packedPolynomial_digit (B D : ℤ) (hB : 0<B) (P : ℤ[X]) (n : ℕ)
    (h : ∀ j<n, 0≤P.coeff j+D ∧ P.coeff j+D<B) (j : Fin n) :
    getDigit B D ((P.eval B+offset B D n)%B^n) j.val=P.coeff j.val := by
  let l := List.ofFn (fun j : Fin n => P.coeff j.val)
  have length_eq : l.length=n := List.length_ofFn
  have hc (x : ℤ) (hx : x∈l) : 0≤x+D ∧ x+D<B := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact h i i.isLt
  have hr := biased_pack_range B D hB l hc
  rw [length_eq] at hr
  have he : (P.eval B+offset B D n)%B^n=pack B l+offset B D n := by
    rw [Int.add_emod,eval_low_mod,← pack_eq_evalSum,← Int.add_emod]
    exact Int.emod_eq_of_lt hr.1 hr.2
  rw [he]
  have hj : j.val<l.length := by simpa only [length_eq] using j.isLt
  simpa only [l,List.length_ofFn,List.getElem_ofFn] using unpack _ _ hB l hc j.val hj

end Grothendieck.Harmonic
