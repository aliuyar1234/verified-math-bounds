import Grothendieck.ModularSeries

open Finset Polynomial
open scoped Polynomial
namespace Grothendieck.Harmonic

noncomputable def sparsePolynomial : List (ℕ × ℤ) → ℤ[X]
  | [] => 0
  | (n,z)::xs => C z*X^n+sparsePolynomial xs

def sparseMultiply (bits : ℕ) (w : ℤ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (n,z)::xs => ((z*w) <<< (bits*n))+sparseMultiply bits w xs

theorem sparseMultiply_eq (bits : ℕ) (w : ℤ) (xs : List (ℕ × ℤ)) :
    sparseMultiply bits w xs=(sparsePolynomial xs).eval (2^bits)*w := by
  induction xs with
  | nil => simp [sparseMultiply,sparsePolynomial]
  | cons head tail ih =>
    obtain ⟨n,z⟩ := head
    simp only [sparseMultiply,sparsePolynomial,ih,Int.shiftLeft_eq,pow_mul,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    ring

def helperWord (bits N den : ℕ) (xs : List (ℕ×ℤ)) : ℤ :=
  let B : ℤ := 2^bits
  let D : ℤ := 2^(bits-1)
  let M := B^(N+1)
  (helperCode M (fun w => sparseMultiply bits w xs) den N+offset B D (N+1))%M

theorem helperWord_correct (bits N den : ℕ) (xb : bits≠0) (hd : 0<den) (xs : List (ℕ×ℤ))
    (cs : Array ℚ) (hc : (Row.helper cs).Valid) (pos : Bool)
    (ht : (sparsePolynomial xs).map (Int.castRingHom ℚ)=C (den:ℚ)*helperQ cs pos)
    (bound : (4*(den:ℤ))^N<2^(bits-1)) (n : Fin (N+1)) :
    (getDigit (2^bits) (2^(bits-1)) (helperWord bits N den xs) n.val:ℚ)/(4*(den:ℚ))^N=
      helperFactor cs pos n.val := by
  let B : ℤ := 2^bits
  let D : ℤ := 2^(bits-1)
  let M := B^(N+1)
  let P := helperIntegerPolynomial (sparsePolynomial xs) den N
  have hh := helperCode_correct M B (sparsePolynomial xs) (fun w => sparseMultiply bits w xs)
    (fun w => by rw [sparseMultiply_eq]) den N
  have he : helperWord bits N den xs=(P.eval B+offset B D (N+1))%M :=
    (hh.add_right (offset B D (N+1))).eq
  have hb : B=2*D := by
    change 2^bits=2*2^(bits-1)
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤bits)]
  rw [he]
  exact packedHelper_factor cs hc pos _ hd ht B D bound hb n

end Grothendieck.Harmonic
