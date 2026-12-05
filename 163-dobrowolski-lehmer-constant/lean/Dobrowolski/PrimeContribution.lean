import Dobrowolski.Weighted

namespace Dobrowolski

open Finset Polynomial Real OrbitDescent

/-- Keep all diagonal discriminants and both occurrences of every
guaranteed prime resultant. Other nonzero integer factors can be discarded. -/
theorem prime_contribution {z : K} (hi : IsIntegral ℤ z) (hs : PowerSeparated (minpoly ℤ z))
    (ns : Finset ℕ) (h1 : 1 ∈ ns) (hp : ∀ i ∈ ns, i ≠ 1 → i.Prime) (m : ↥ns → ℕ)
    (delta : ℝ) (hd : ∀ i : ns, (minpoly ℤ z).natDegree*delta ≤ log (powerFactor z i.val i.val)) :
    let d := (minpoly ℤ z).natDegree
    let r := m ⟨1,h1⟩
    d*(2*r*(∑ i : ns, (m i:ℝ)*log i.val) + (∑ i : ns, (m i:ℝ)^2)*delta) ≤
      ∑ i : ns, ∑ j : ns, ((m i*m j:ℕ):ℝ)*log (powerFactor z i.val j.val) := by
  classical
  let d := (minpoly ℤ z).natDegree
  let o : ↥ns := ⟨1,h1⟩
  let r := m o
  let E (i : ↥ns) := (r:ℝ)*d*((m i:ℝ)*log i.val)
  let A (i : ↥ns) := (m i:ℝ)^2*(d:ℝ)*delta
  let G (i j : ↥ns) := ((m i:ℝ)*(m j:ℝ))*log (powerFactor z i.val j.val)
  have he₀ : E o=0 := by simp [E,o]
  have hdiag (i : ↥ns) : A i ≤ G i i := by
    dsimp [A,G,d]
    linarith only [mul_le_mul_of_nonneg_left (hd i) (sq_nonneg (m i:ℝ))]
  have hpos (i : ↥ns) : 0 < i.val := by
    by_cases h : i.val=1
    · omega
    · exact (hp _ i.prop h).pos
  have hoff (i j : ↥ns) : 0 ≤ G i j :=
    mul_nonneg (by positivity) (log_nonneg (powerFactor_ge_one hi hs (hpos i) (hpos j)))
  have hrow (i : ↥ns) (h : i ≠ o) : E i ≤ G o i := by
    have hh := hp i.val i.prop (fun he => h (Subtype.ext he))
    have hpos : 0 < (i.val:ℝ) := by exact_mod_cast hh.pos
    have H := log_le_log (pow_pos hpos d) (power_resultant_prime_lower hi hs hh)
    rw [log_pow] at H
    have he : powerFactor z o.val i.val =
        ‖(overComplex (minpoly ℤ z)).resultant (overComplex (minpoly ℤ (z^i.val)))‖ := by
      change powerFactor z 1 i.val = _
      unfold powerFactor
      rw [ite_eq_right hh.ne_one.symm,pow_one]
    dsimp only [E,G]
    rw [he]
    change _ ≤ ((r:ℝ)*m i)*_
    linarith only [mul_le_mul_of_nonneg_left H (show 0 ≤ (r:ℝ)*m i by positivity)]
  have he (i j : ↥ns) :
      (if j=i then A i else 0)+(if i=o then E j else 0)+(if j=o then E i else 0) ≤ G i j := by
    by_cases hij : j=i
    · subst j
      by_cases h : i=o
      · subst i; simpa [he₀] using hdiag o
      · simpa [h] using hdiag i
    · by_cases h : i=o
      · subst i; simpa [hij] using hrow j hij
      · by_cases h' : j=o
        · subst j
          have hg : G i o=G o i := by simp only [G,powerFactor_symm z i.val o.val,mul_comm (m i:ℝ) (m o:ℝ)]
          simpa [h,hij,hg] using hrow i h
        · simpa [h,h',hij] using hoff i j
  have H := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => he i j))
  simp only [sum_add_distrib,sum_ite_irrel,sum_ite_eq',mem_univ,ite_true] at H
  simp only [sum_const_zero,sum_ite_eq',mem_univ,ite_true] at H
  dsimp only [A,E,G] at H
  simp only [← sum_mul,← mul_sum] at H
  dsimp only
  push_cast
  change (d:ℝ)*(2*(r:ℝ)*(∑ i : ns, (m i:ℝ)*log i.val)+(∑ i : ns, (m i:ℝ)^2)*delta) ≤ _
  linarith only [H]

end Dobrowolski
