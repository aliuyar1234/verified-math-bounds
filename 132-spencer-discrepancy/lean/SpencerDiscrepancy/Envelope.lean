import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-! Exact coefficient comparisons for the two heat-polynomial branches. -/

namespace SpencerDiscrepancy.Envelope

noncomputable section

/-- Here x is the reciprocal square root of the matrix size. -/
def variance (x : ℝ) : ℝ :=
  ((1 - 81 / 100 - x ^ 2) * (81 / 100 + x ^ 2)) / (81 / 100 - 9 / 10000)

def centerA (v : ℝ) : ℝ :=
  let u := v / (296 / 125 : ℝ) ^ 2
  11133/40000 + 93179/20000*u + 120969/12500*u^2 +
    56043603/200*u^6 + 127357899669*u^10

def centerB (v : ℝ) : ℝ :=
  let u := v / (296 / 125 : ℝ) ^ 2
  56293/200000 + 18357/4000*u + 38277/4000*u^2 +
    55295163/200*u^6 + 125629414911*u^10

def phaseA (x : ℝ) : ℝ := 477/200 + centerA (variance x) + 213/1000*x - 31/9*x^2

def phaseB (x : ℝ) : ℝ := 477/200 + centerB (variance x) - 7/1000*x - 137/45*x^2

private def cut : ℝ := 293386 / 100000000

private theorem variance_eq (x : ℝ) :
    variance x = variance 0 - (6200/8091)*x^2 - (10000/8091)*x^4 := by
  unfold variance
  ring

private theorem variance_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    variance y ≤ variance x := by
  rw [variance_eq y, variance_eq x]
  gcongr

private theorem centerA_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    centerA u ≤ centerA v := by
  unfold centerA
  dsimp only
  gcongr

private theorem centerB_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    centerB u ≤ centerB v := by
  unfold centerB
  dsimp only
  gcongr

/-- All coefficients of the increment, after removing this linear term, are nonnegative. -/
private theorem centerA_growth (z d : ℝ) (hz : 0 ≤ z) (hd : 0 ≤ d) :
    (9748/10000 : ℝ)*d ≤
      centerA (951/5000 + z + d) - centerA (951/5000 + z) := by
  unfold centerA
  dsimp only
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem leading_bound {x : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ variance x) :
    phaseA x ≤ 2833183 / 1000000 + (213/1000)*x := by
  have hm := centerA_mono hv (variance_anti (x := 0) (by norm_num) hx)
  have hc : 477/200 + centerA (variance 0) ≤ 2833183/1000000 := by
    norm_num [centerA, variance]
  unfold phaseA
  nlinarith [sq_nonneg x]

/-- The two branches cover the whole interval at the requested six-decimal precision. -/
theorem uniform_bound {x : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ variance x) :
    min (phaseA x) (phaseB x) ≤ 2833770984 / 1000000000 := by
  have hc : 0 ≤ cut := by norm_num [cut]
  rcases le_total x cut with h | h
  · apply (min_le_left _ _).trans
    have hu : 951/5000 ≤ variance x :=
      (show 951/5000 ≤ variance cut by norm_num [variance, cut]).trans (variance_anti hx h)
    have hv0 := variance_anti (x := 0) (by norm_num) hx
    have hg := centerA_growth (variance x - 951/5000) (variance 0 - variance x)
      (sub_nonneg.mpr hu) (sub_nonneg.mpr hv0)
    ring_nf at hg
    have hdelta : (6200/8091 : ℝ)*x^2 ≤ variance 0 - variance x := by
      rw [variance_eq x]
      nlinarith [sq_nonneg (x^2)]
    let c : ℝ := 31/9 + (9748/10000)*(6200/8091)
    have hpos : 0 ≤ 213/1000 - c*(x+cut) := by
      have hmax : c*(x+cut) ≤ c*(cut+cut) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num [c])
      have hcut : c*(cut+cut) ≤ 213/1000 := by norm_num [cut,c]
      linarith
    have hm := mul_nonneg (sub_nonneg.mpr h) hpos
    have hend : 477/200 + centerA (variance 0) + (213/1000)*cut - c*cut^2 ≤
        2833770984/1000000000 := by norm_num [centerA, variance, cut,c]
    dsimp [c] at hm hend
    unfold phaseA
    linarith only [hg, hdelta, hend, hm]
  · apply (min_le_right _ _).trans
    have hm := centerB_mono hv (variance_anti hc h)
    have h2 := pow_le_pow_left₀ hc h 2
    have hend : phaseB cut ≤ 2833770984/1000000000 := by norm_num [phaseB, centerB, variance, cut]
    unfold phaseB at *
    linarith

end
end SpencerDiscrepancy.Envelope
