import Grothendieck.AngularCode

open Finset Polynomial
open scoped Polynomial
namespace Grothendieck.Harmonic

structure EnergyColumns (t : RadialInput) (s : Array ℤ) (cut : ℕ) where
  words : Array ℤ
  correct : ∀ D E, D+E<2*cut → columnTicks (words[E]?.getD 0) D E=tickSum t s D E

structure CovNumbers where
  den : ℕ
  p : ℕ
  q : ℕ
  neg : Bool

def CovNumbers.first (c : CovNumbers) : ℚ := (c.p:ℚ)/c.den
def CovNumbers.second (c : CovNumbers) : ℚ := (c.q:ℚ)/c.den

def covTerms (den a : ℕ) (neg : Bool) : List (ℕ×ℤ) :=
  if neg then [(1,(a:ℤ)-den),(3,(a:ℤ))] else [(1,(den:ℤ)-a),(3,-(a:ℤ))]

private theorem covTerms_map (den a : ℕ) (hd : 0<den) (neg : Bool) :
    (sparsePolynomial (covTerms den a neg)).map (Int.castRingHom ℚ)=C (den:ℚ)*rationalPre ((a:ℚ)/den) neg := by
  have hh : (den:ℚ)≠0 := by positivity
  have h₁ : (den:ℚ)*(1-(a:ℚ)/den)=den-a := by field_simp
  have h₂ : (den:ℚ)*((a:ℚ)/den)=a := by field_simp
  cases neg <;> simp only [covTerms,sparsePolynomial,rationalPre,Bool.false_eq_true,↓reduceIte,pow_one,
    add_zero,Polynomial.map_add,Polynomial.map_mul,map_C,map_X,Polynomial.map_pow,Int.coe_castRingHom,
    Int.cast_sub,Int.cast_natCast,Int.cast_neg,mul_sub,mul_neg,← mul_assoc,← C_mul,h₁,h₂] <;>
    simp only [map_neg,map_sub] <;> ring

def angularWord (c : CovNumbers) (cut : ℕ) (cols : Array ℤ) : ℤ :=
  let n := 2*cut-1
  let bits := angularBits c.den n
  let B : ℤ := 2^bits
  let b : ℤ := 2^(bits-1)
  (angularCode bits n c.den (covTerms c.den c.p false) (covTerms c.den c.q c.neg)
    (fun d e => columnTicks (cols[e]?.getD 0) d e)+offset B b (n+1))%B^(n+1)

def angularRead (c : CovNumbers) (cut : ℕ) (w : ℤ) (j : ℕ) : ℚ :=
  let n := 2*cut-1
  let bits := angularBits c.den n
  (getDigit (2^bits) (2^(bits-1)) w j:ℚ)/((c.den:ℚ)^n*energyGrid)

theorem angularWord_correct (t : RadialInput) (s : Array ℤ) (c : CovNumbers) {cut : ℕ}
    (hi : 0<cut) (hcut : cut≤610) (hd : 0<c.den) (hp : 0≤c.first ∧ c.first≤1)
    (hq : 0≤c.second ∧ c.second≤1) (cols : EnergyColumns t s cut) {n : ℕ} (hn : n<2*cut) :
    angularRead c cut (angularWord c cut cols.words) n=angularCenter t s c.first c.second c.neg n := by
  let N := 2*cut-1
  let bits := angularBits c.den N
  let B : ℤ := 2^bits
  let b : ℤ := 2^(bits-1)
  let xs := covTerms c.den c.p false
  let ys := covTerms c.den c.q c.neg
  let e (d j : ℕ) := columnTicks (cols.words[j]?.getD 0) d j
  have hx : angularPolynomial (sparsePolynomial xs) (sparsePolynomial ys) c.den N e=
      angularPolynomial (sparsePolynomial xs) (sparsePolynomial ys) c.den N (tickSum t s) := by
    unfold angularPolynomial
    apply sum_congr rfl
    intro D _
    apply sum_congr rfl
    intro E _
    by_cases h : D+E≤N
    · have hDE : D+E<2*cut := by dsimp [N] at h; omega
      simp only [ite_eq_left h,e,cols.correct D E hDE]
    · simp only [ite_eq_right h]
  have hc := angularCode_correct bits N c.den xs ys e
  dsimp only at hc
  rw [hx] at hc
  let V := angularPolynomial (sparsePolynomial xs) (sparsePolynomial ys) c.den N (tickSum t s)
  have he : angularWord c cut cols.words=(V.eval B+offset B b (N+1))%B^(N+1) :=
    (hc.add_right (offset B b (N+1))).eq
  rw [he]
  exact packedAngular_coeff t s hp hq c.neg _ _ hd (by dsimp [N]; omega : N≤1219)
    (covTerms_map _ _ hd false) (covTerms_map _ _ hd c.neg) ⟨n,by dsimp [N]; omega⟩

end Grothendieck.Harmonic
