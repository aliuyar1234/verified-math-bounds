import Grothendieck.AngularPacking
import Grothendieck.BinaryHorner
import Grothendieck.SparseHelperCode
import Grothendieck.CombinedColumns

open Finset Polynomial
open scoped Polynomial
namespace Grothendieck.Harmonic

def angularCode (bits N den : ℕ) (ps qs : List (ℕ×ℤ)) (e : ℕ → ℕ → ℕ) : ℤ :=
  let mask : ℕ := 2^(bits*(N+1))-1
  let inner (j : ℕ) := binaryHorner mask (fun w => sparseMultiply bits w ps)
    (fun d => e d j*(den:ℤ)^(N-(d+j))) (N-j+1) 0
  binaryHorner mask (fun w => sparseMultiply bits w qs) inner (N+1) 0

theorem angularCode_correct (bits N den : ℕ) (ps qs : List (ℕ×ℤ)) (e : ℕ → ℕ → ℕ) :
    let B : ℤ := 2^bits
    let V := angularPolynomial (sparsePolynomial ps) (sparsePolynomial qs) den N e
    angularCode bits N den ps qs e ≡ V.eval B [ZMOD B^(N+1)] := by
  intro B V
  let M := (2:ℤ)^(bits*(N+1))
  let p := (sparsePolynomial ps).eval B
  let q := (sparsePolynomial qs).eval B
  let c (d j : ℕ) : ℤ := e d j*(den:ℤ)^(N-(d+j))
  let mask := (2:ℕ)^(bits*(N+1))-1
  let inner (j : ℕ) := binaryHorner mask (fun w => sparseMultiply bits w ps) (fun d => c d j) (N-j+1) 0
  have he (j : ℕ) : inner j ≡ ∑ d∈range (N-j+1),c d j*p^d [ZMOD M] := by
    unfold inner mask M
    rw [binaryHorner_eq]
    simpa only [Nat.zero_add] using hornerMod_correct _ p (fun w => sparseMultiply bits w ps)
      (fun w => by rw [sparseMultiply_eq]) (fun d => c d j) (N-j+1) 0
  have ho : angularCode bits N den ps qs e ≡ ∑ j∈range (N+1),inner j*q^j [ZMOD M] := by
    change binaryHorner mask _ inner _ _ ≡ _ [ZMOD M]
    unfold mask M
    rw [binaryHorner_eq]
    simpa only [Nat.zero_add] using hornerMod_correct _ q (fun w => sparseMultiply bits w qs)
      (fun w => by rw [sparseMultiply_eq]) inner (N+1) 0
  have hm : B^(N+1)=M := by dsimp [B,M]; rw [pow_mul]
  rw [hm]
  apply ho.trans
  have heval : V.eval B=∑ j∈range (N+1),(∑ d∈range (N-j+1),c d j*p^d)*q^j := by
    simp only [V,angularPolynomial,eval_finsetSum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [sum_mul]
    symm
    apply sum_subset_zero_on_sdiff (range_mono (by omega : N-j+1≤N+1))
    · intro d hd
      have hh := (mem_sdiff.mp hd).2
      have := mem_range.mp hj
      simp only [mem_range] at hh
      simp only [ite_eq_right (by omega : ¬d+j≤N),eval_zero]
    · intro d hd
      have := mem_range.mp hd
      have := mem_range.mp hj
      simp only [ite_eq_left (by omega : d+j≤N),eval_mul,eval_C,eval_pow,c,p,q]
      ring
  rw [heval]
  have total (U : Finset ℕ) : ∑ j∈U,inner j*q^j ≡ ∑ j∈U,(∑ d∈range (N-j+1),c d j*p^d)*q^j [ZMOD M] := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert j U h ih =>
      rw [sum_insert h,sum_insert h]
      exact ((he j).mul_right _).add ih
  exact total _

end Grothendieck.Harmonic
