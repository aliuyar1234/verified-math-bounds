import Dobrowolski.ProfileBound
import Dobrowolski.PoweredPacking
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Dobrowolski

open Finset Polynomial Real OrbitDescent TraceOrbit

/-- Linear lower bound from the chord of log between 1 and 1.725. -/
theorem signature_chord {f : ℝ} (hf : 0 ≤ f) :
    log (1725/1000)-(2065/725*log (1725/1000))*f ≤
      log (max 1 (1725/1000-2065/1000*f)) := by
  let t := (2065/725:ℝ)*f
  have ht : 0 ≤ t := mul_nonneg (by norm_num) hf
  have hlog : 0 ≤ log (1725/1000) := log_nonneg (by norm_num)
  by_cases h : t ≤ 1
  · have hh := strictConcaveOn_log_Ioi.concaveOn.2
      (show (1725/1000:ℝ) ∈ Set.Ioi 0 by norm_num) (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
      (sub_nonneg.mpr h) ht (show (1-t)+t=1 by ring)
    simp only [smul_eq_mul,log_one,mul_zero,add_zero,mul_one] at hh
    have he : (1-t)*(1725/1000)+t = 1725/1000-2065/1000*f := by dsimp [t]; ring
    have hpos : 0 < (1-t)*(1725/1000)+t := by nlinarith
    have hM := log_le_log hpos (le_max_right 1 _)
    rw [he] at hh hM
    dsimp [t] at hh
    linarith only [hh,hM]
  · have hu : 1 ≤ t := le_of_not_ge h
    have hh := mul_le_mul_of_nonneg_right hu hlog
    have hM := log_nonneg (le_max_left 1 (1725/1000-2065/1000*f))
    dsimp [t] at hh
    linarith

/-- The Blichfeldt branch in precisely the linear signature form used
by the determinant. -/
theorem powered_signature_linear {z : K} (hi : IsIntegral ℤ z) (hz : z ≠ 0)
    (hr : IsConjRoot ℚ z⁻¹ z) (hnt : ∀ n : ℕ, 0 < n → z^n≠1) (hs : PowerSeparated (minpoly ℤ z))
    (hd : 4 ≤ (minpoly ℤ z).natDegree) {n : ℕ} (hn : 0 < n) :
    let d : ℝ := (minpoly ℤ z).natDegree
    let m := d/2
    let f := 2*(exterior z).card/d
    let δ := 1+log π-(2+3*log (m+1)+2*log 41)/m+log (1725/1000)
    d*(δ-2065/725*log (1725/1000)*f) ≤ log (powerFactor z n n) := by
  let d : ℝ := (minpoly ℤ z).natDegree
  let m := d/2
  let k := (exterior z).card
  have hdp : 0 < d := by dsimp [d]; exact_mod_cast minpoly.natDegree_pos hi
  have hf : 0 ≤ (k:ℝ)/m := div_nonneg (Nat.cast_nonneg _) (by dsimp [m]; positivity)
  have hc := signature_chord hf
  have hb := powered_blichfeldt hi hr hz hnt hs hd hn
  have hF : powerFactor z n n = ‖((minpoly ℤ (z^n)).map (Int.castRingHom ℂ)).discr‖ := by simp [powerFactor,overComplex]
  rw [← hF] at hb
  dsimp only at hb ⊢
  change _ ≤ log (powerFactor z n n)
  change 1+log π+log (max 1 (1725/1000-2065/1000*((k:ℝ)/m)))-
    (2+3*log (m+1)+2*log 41)/m ≤ log (powerFactor z n n)/d at hb
  have he : 2*(k:ℝ)/d = k/m := by dsimp [m]; ring
  change d*((1+log π-(2+3*log (m+1)+2*log 41)/m+log (1725/1000))-
    2065/725*log (1725/1000)*(2*(k:ℝ)/d)) ≤ _
  rw [he]
  have H := (le_div_iff₀ hdp).mp hb
  linarith only [H,mul_le_mul_of_nonneg_right hc hdp.le]

end Dobrowolski
