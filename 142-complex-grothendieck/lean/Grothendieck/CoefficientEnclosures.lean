import Grothendieck.SparseProjection

open Polynomial
open scoped Polynomial

namespace Grothendieck

namespace Enclosure

def ContainsComplex (v : Enclosure) (z : ℂ) : Prop := ∃ x : ℝ, z=x ∧ v.Contains x

theorem complex_sum {ι : Type*} (s : Finset ι) (v : ι → Enclosure) (z : ι → ℂ)
    (h : ∀ i∈s, (v i).ContainsComplex (z i)) : (sum s v).ContainsComplex (∑ i∈s, z i) := by
  refine ⟨∑ i∈s, (z i).re,?_,sum_contains s v _ ?_⟩
  · rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨x,hx,_⟩ := h i hi
    rw [hx,Complex.ofReal_re]
  · intro i hi
    obtain ⟨x,hx,he⟩ := h i hi
    simpa [hx] using he

theorem complex_scale (a : ℚ) {v : Enclosure} {z : ℂ} (h : v.ContainsComplex z) :
    ((exactValue a).times v).ContainsComplex ((a:ℂ)*z) := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨(a:ℝ)*x,by rw [hx,Complex.ofReal_mul,Complex.ofReal_ratCast],times_contains (exact_contains a) he⟩

end Enclosure

namespace Harmonic

/-- Rational arithmetic for a Taylor coefficient. The inputs are radix-independent
enclosures of the one-dimensional radial integrals and rational coefficients
of the polynomial preprocessing powers. -/
def coefficientEnclosure (s : Array ℤ) (n : ℕ) (prep : ℕ → ℕ → ℚ)
    (r : Fin 96 → ℕ → ℕ → Enclosure) : Enclosure :=
  Enclosure.sum (Finset.range (n+1)) fun d => Enclosure.sum (Finset.range (n+1)) fun e =>
    (Enclosure.exactValue (prep d e)).times
      (Enclosure.sum (Finset.range (d+1)) fun i => Enclosure.sum (Finset.range (e+1)) fun j =>
        let v := sparseProjection s i (d-i) j (e-j) r
        (Enclosure.exactValue ((d.choose i : ℚ)/d.factorial * ((e.choose j : ℚ)/e.factorial))).times (v.times v))

theorem coefficientEnclosure_correct (s : Array ℤ) (P Q : ℂ[X]) (hp : P.eval 0=0) (hq : Q.eval 0=0)
    (n : ℕ) (prep : ℕ → ℕ → ℚ)
    (hc : ∀ d e, (prep d e : ℂ)=(P^d*Q^e).coeff n)
    (r : Fin 96 → ℕ → ℕ → Enclosure)
    (hr : ∀ i u v, (r i u v).Contains (wickCell (edge i.castSucc) (edge i.succ) u v)) :
    (coefficientEnclosure s n prep r).ContainsComplex
      (taylorCoefficient (fun z => densityKernel (binnedRule s) (P.eval z) (Q.eval z)) n) := by
  rw [densityKernel_energy_formula (binnedRule_measurable s) (binnedRule_norm s) _ _ hp hq]
  apply Enclosure.complex_sum
  intro d _
  apply Enclosure.complex_sum
  intro e _
  rw [← hc]
  apply Enclosure.complex_scale
  apply Enclosure.complex_sum
  intro i _
  apply Enclosure.complex_sum
  intro j _
  let v := sparseProjection s i (d-i) j (e-j) r
  have he := sparseProjection_contains s i (d-i) j (e-j) r hr
  have hh : (v.times v).ContainsComplex (projectionEnergy (binnedRule s) i (d-i) j (e-j) : ℂ) := by
    refine ⟨_,rfl,?_⟩
    rw [binnedRule_energy,pow_two]
    exact Enclosure.times_contains he he
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_natCast] using
    Enclosure.complex_scale ((d.choose i : ℚ)/d.factorial * ((e.choose j : ℚ)/e.factorial)) hh

end Harmonic
end Grothendieck
