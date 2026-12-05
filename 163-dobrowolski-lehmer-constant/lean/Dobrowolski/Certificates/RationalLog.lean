import Dobrowolski.Certificates.GramLogs
import Mathlib.Analysis.Real.Pi.Bounds

namespace Dobrowolski.Certificates

open Real

def logLo (x : ℚ) : ℚ := ((lowerLog x.num.natAbs:ℚ)-upperLog x.den)/logScale
def logHi (x : ℚ) : ℚ := ((upperLog x.num.natAbs:ℚ)-lowerLog x.den)/logScale

theorem rational_log_bounds {q : ℚ} (hq : 0 < q) :
    (logLo q:ℝ) ≤ log (q:ℝ) ∧ log (q:ℝ) ≤ logHi q := by
  have hn := Rat.num_pos.mpr hq
  have he : (q.num.natAbs:ℤ)=q.num := Int.natAbs_of_nonneg hn.le
  have ha : 0 < q.num.natAbs := Int.natAbs_pos.mpr hn.ne'
  have h₁ := fixed_log_valid ha
  have h₂ := fixed_log_valid q.pos
  have hscale : 0 < (logScale:ℝ) := by norm_num [logScale]
  have hq' : (q:ℝ)=q.num.natAbs/(q.den:ℝ) := by
    rw [Rat.cast_def]
    congr 1
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) he.symm
  rw [hq',log_div (by exact_mod_cast ha.ne') (by exact_mod_cast q.den_ne_zero)]
  push_cast [logLo,logHi]
  constructor
  · apply (div_le_iff₀ hscale).mpr
    linarith only [h₁.1,h₂.2]
  · apply (le_div_iff₀ hscale).mpr
    linarith only [h₁.2,h₂.1]

theorem logPiLo : (logLo (314159/100000):ℝ) ≤ log π := by
  apply (rational_log_bounds (q := 314159/100000) (by norm_num)).1.trans
  apply log_le_log (by norm_num)
  norm_num
  linarith [pi_gt_d6]

/-- A strict upper bound for the logarithm of the preceding integer
certifies a lower bound for the degree throughout a rational interval. -/
theorem degree_threshold {k d : ℕ} (hk : 0 < k) (hd : 0 < d) {a : ℚ}
    (h : logHi (k:ℚ) < a) (ha : (a:ℝ) ≤ log (d:ℝ)) : k < d := by
  by_contra! hle
  have hb := (rational_log_bounds (by exact_mod_cast hk : (0:ℚ)<k)).2
  push_cast at hb
  have H := log_le_log (by exact_mod_cast hd) (by exact_mod_cast hle : (d:ℝ) ≤ k)
  have hc : (logHi (k:ℚ):ℝ)<(a:ℝ) := by exact_mod_cast h
  linarith only [hb,H,ha,hc]

end Dobrowolski.Certificates
