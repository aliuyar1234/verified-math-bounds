import Dobrowolski.Reduction
import Mathlib.Algebra.Polynomial.Reverse

namespace Dobrowolski

open Polynomial Real Filter MeasureTheory Set

private theorem measure_mono_on_circle {p q : Polynomial ℂ} (hq : q ≠ 0)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ ‖q.eval z‖) :
    p.mahlerMeasure ≤ q.mahlerMeasure := by
  by_cases hp : p = 0
  · simpa [hp] using q.mahlerMeasure_nonneg
  rw [mahlerMeasure_def_of_ne_zero hp, mahlerMeasure_def_of_ne_zero hq]
  gcongr
  apply intervalIntegral.integral_mono_ae_restrict (by positivity)
    p.intervalIntegrable_mahlerMeasure q.intervalIntegrable_mahlerMeasure
  rw [EventuallyLE, eventually_iff_exists_mem]
  refine ⟨{x : ℝ | eval (circleMap 0 1 x) p ≠ 0}, ?_, ?_⟩
  · rw [mem_ae_iff, compl_def, Measure.restrict_apply' (by simp)]
    apply (Finite.of_sdiff _ <| finite_singleton (2 * π)).measure_zero
    simp only [ne_eq, mem_ofPred_eq, Decidable.not_not, inter_sdiff_assoc, Icc_sdiff_right]
    rw [ofPred_inter_eq_sep]
    apply Finite.of_finite_image (f := circleMap 0 1) ((Multiset.finite_toSet p.roots).subset _)
      <| fun _ h _ k l ↦ injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith) h.1 k.1 l
    simp [hp]
  · intro θ hθ
    exact Real.log_le_log (norm_pos_iff.mpr hθ) (h _ (by simp))

private theorem reverse_norm_on_circle (P : Polynomial ℤ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖P.reverse.eval₂ (Int.castRingHom ℂ) z‖ = ‖P.eval₂ (Int.castRingHom ℂ) z‖ := by
  let _ : Invertible z := invertibleOfNonzero (fun h => by simp [h] at hz)
  have he := P.eval₂_reverse_mul_pow (Int.castRingHom ℂ) z
  have hc := Polynomial.hom_eval₂ P.reverse (Int.castRingHom ℂ) (starRingEnd ℂ) z
  have hc' : (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ := Subsingleton.elim _ _
  calc
    _ = ‖(starRingEnd ℂ) (P.reverse.eval₂ (Int.castRingHom ℂ) z)‖ :=
      (Complex.norm_conj _).symm
    _ = ‖P.reverse.eval₂ (Int.castRingHom ℂ) z⁻¹‖ := by
      exact congrArg norm (by simpa only [hc', Complex.inv_eq_conj hz] using hc)
    _ = _ := by simpa only [invOf_eq_inv, norm_mul, norm_pow, hz, one_pow, mul_one]
                  using congrArg norm he

private theorem norm_product_le {u v : ℂ} (h : ‖u‖ = ‖v‖) :
    2 * ‖u + v‖ ^ 2 * ‖u - v‖ ≤ 7 * ‖u‖ ^ 3 := by
  have hp := parallelogram_law_with_norm ℝ u v
  rw [← h] at hp
  have hmul := congrArg (· * ‖u - v‖) hp
  have hsq := mul_nonneg (sq_nonneg (‖u - v‖ - 7 / 6 * ‖u‖))
    (show 0 ≤ ‖u - v‖ + 7 / 3 * ‖u‖ by positivity)
  have huv : 0 ≤ ‖u‖ ^ 2 * ‖u - v‖ := by positivity
  have hu : 0 ≤ ‖u‖ ^ 3 := by positivity
  nlinarith only [hmul, hsq, huv, hu]

/-- On the unit circle the polynomial and its signed reciprocal have equal modulus.
The sum has constant coefficient of modulus two, and the difference is integral. -/
theorem bounds_of_nonreciprocal_unit {P : Polynomial ℤ} (hd : 2 ≤ P.natDegree)
    (hmon : P.Monic) (hc : |P.coeff 0| = 1)
    (hn : P ≠ C (P.coeff 0) * P.reverse) : Bounds P := by
  let Q := C (P.coeff 0) * P.reverse
  let A := P + Q
  let B := P - Q
  have hcast : |(P.coeff 0 : ℝ)| = 1 := by exact_mod_cast hc
  have hA : 2 ≤ mahlerMeasure A := by
    have := abs_constant_le_measure A
    simpa [A, Q, hmon.leadingCoeff, ← two_mul, abs_mul, hcast] using this
  have hB : 1 ≤ mahlerMeasure B := one_le_measure (sub_ne_zero.mpr hn)
  let f := Int.castRingHom ℂ
  have hQ (z : ℂ) (hz : ‖z‖ = 1) : ‖Q.eval₂ f z‖ = ‖P.eval₂ f z‖ := by
    simp only [Q, f, eval₂_mul, eval₂_C, norm_mul, reverse_norm_on_circle P hz]
    have hnorm : ‖(Int.castRingHom ℂ) (P.coeff 0)‖ = 1 :=
      (Complex.norm_intCast _).trans hcast
    rw [hnorm, one_mul]
  have hbig := measure_mono_on_circle (p := C (2 : ℂ) * (A.map f) ^ 2 * B.map f)
    (q := C (7 : ℂ) * (P.map f) ^ 3)
    (by simp [Polynomial.map_eq_zero_iff f.injective_int, hmon.ne_zero])
    (by
      intro z hz
      have hh := norm_product_le (hQ z hz).symm
      simpa [A, B, eval_map, norm_mul, norm_pow, mul_assoc] using hh)
  have hadd := hA
  have hsub := hB
  simp only [mahlerMeasure_eq_map] at hadd hsub
  simp [pow_succ, Polynomial.mahlerMeasure_mul] at hbig
  apply bounds_of_measure_ge hd
  rw [mahlerMeasure_eq_map]
  change 2 ≤ (A.map f).mahlerMeasure at hadd
  change 1 ≤ (B.map f).mahlerMeasure at hsub
  have hprod : 4 ≤ (A.map f).mahlerMeasure ^ 2 * (B.map f).mahlerMeasure := by
    calc 4 = (2 : ℝ)^2 * 1 := by norm_num
      _ ≤ _ := by gcongr
  by_contra! hsmall
  have hcube := (Odd.strictMono_pow (by decide : Odd 3)) hsmall
  change (P.map f).mahlerMeasure ^ 3 < (26 / 25 : ℝ) ^ 3 at hcube
  nlinarith only [hbig, hprod, hcube]

/-- After the coefficient and circle estimates, only monic reciprocal units
of even degree at least four can still require the determinant argument. -/
theorem bounds_or_even_reciprocal {P : Polynomial ℤ} (hi : Irreducible P)
    (hd : 2 ≤ P.natDegree) (hl : 0 < P.leadingCoeff) :
    Bounds P ∨ (P.Monic ∧ P.coeff 0 = 1 ∧ P = P.reverse ∧ Even P.natDegree ∧
      4 ≤ P.natDegree) := by
  by_cases h2 : P.natDegree = 2
  · exact Or.inl (bounds_degree_two h2)
  by_cases hbig : 2 ≤ |P.leadingCoeff| ∨ 2 ≤ |P.coeff 0|
  · exact Or.inl (bounds_of_large_coefficient hd hbig)
  have hm : P.Monic := by
    change P.leadingCoeff = 1
    rw [abs_of_pos hl] at hbig
    omega
  have hnroot (a : ℤ) : P.eval a ≠ 0 :=
    hi.not_isRoot_of_natDegree_ne_one (by omega)
  have hc0 : P.coeff 0 ≠ 0 := by simpa only [coeff_zero_eq_eval_zero] using hnroot 0
  have hc : |P.coeff 0| = 1 := by
    have := Int.one_le_abs hc0
    omega
  let _ : Invertible (1 : ℤ) := ⟨1, by decide, by decide⟩
  let _ : Invertible (-1 : ℤ) := invertibleNeg 1
  by_cases hrec : P = C (P.coeff 0) * P.reverse
  · have evalOne : P.reverse.eval 1 = P.eval 1 := by
      simpa using P.eval₂_reverse_mul_pow (RingHom.id ℤ) (1 : ℤ)
    have hcn : P.coeff 0 = 1 := by
      have := congrArg (eval (1 : ℤ)) hrec
      simp only [eval_mul, eval_C, evalOne] at this
      have hv := hnroot 1
      rcases abs_eq_abs.mp (show |P.coeff 0| = |(1 : ℤ)| by simpa using hc) with h | h
      · exact h
      · rw [h] at this
        omega
    have hr : P = P.reverse := by simpa [hcn] using hrec
    have he : Even P.natDegree := by
      by_contra hn
      have ho := Nat.not_even_iff_odd.mp hn
      have := P.eval₂_reverse_mul_pow (RingHom.id ℤ) (-1 : ℤ)
      have hv := hnroot (-1)
      simp only [invOf_neg, invOf_one, eval₂_id, ho.neg_one_pow, mul_neg_one, ← hr] at this
      omega
    exact Or.inr ⟨hm, hcn, hr, he, by obtain ⟨k, hk⟩ := he; omega⟩
  · exact Or.inl (bounds_of_nonreciprocal_unit hd hm hc hrec)

theorem bounds_of_odd_degree {P : Polynomial ℤ} (hi : Irreducible P)
    (hd : 2 ≤ P.natDegree) (hl : 0 < P.leadingCoeff) (ho : Odd P.natDegree) :
    Bounds P :=
  (bounds_or_even_reciprocal hi hd hl).resolve_right (fun h => (Nat.not_even_iff_odd.mpr ho) h.2.2.2.1)

end Dobrowolski
