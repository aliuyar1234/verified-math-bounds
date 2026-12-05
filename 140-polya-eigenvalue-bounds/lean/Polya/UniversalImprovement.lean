import Polya.NovemberOptimum

noncomputable section
namespace Polya
open Set Filter Topology
open scoped ENNReal

/-- The extra signed parameter is zero in the optimized November formula. -/
def trialCoefficient (n : ℕ) (a t : ℝ) : ℝ :=
  ((a-1)/novemberJ n a (2/n) t)^((2:ℝ)/n)

def bestNovember (n : ℕ) : ℝ≥0∞ :=
  ⨆ a : {x : ℝ // 1 < x}, ENNReal.ofReal (trialCoefficient n a 0)

/-- Only the signed one-parameter subfamily is needed for strict improvement. -/
def bestSigned (n : ℕ) : ℝ≥0∞ :=
  ⨆ a : {x : ℝ // 1 < x}, ⨆ h : {x : ℝ // 0 ≤ x ∧ x < 2/(n:ℝ) ∧
    0 < novemberJ n a (2/n) x}, ENNReal.ofReal (trialCoefficient n a h)

theorem universal_strict_improvement {n : ℕ} (hn : 2 ≤ n) : bestNovember n < bestSigned n := by
  let b := 2/(n:ℝ)
  have hn0 : 0 < n := by omega
  have hb : 0 < b := div_pos (by norm_num) (by exact_mod_cast hn0)
  obtain ⟨a,ha,hm⟩ := attained_november hn hb.le
  let J := novemberJ n a b
  have hJ : 0 < J 0 := J_positive hn0 ha.le hb.le
  obtain ⟨d,hneg,hder⟩ := (november_trial_improves hn0 ha hb).1
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp hder
  have pos := hder.continuousWithinAt (Ioi_mem_nhds hJ)
  have e : ∀ᶠ h in 𝓝[>] (0:ℝ), 0<h ∧ h<b ∧ 0<J h ∧ J h<J 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb),
      hlim.eventually (Iio_mem_nhds hneg),pos]
      with h (hh : 0<h) (h1 : h<b) (hs : slope J 0 h < 0) (h2 : 0<J h)
    rw [slope_def_field,sub_zero,div_neg_iff] at hs
    exact ⟨hh,h1,h2,by rcases hs with z|z <;> linarith [z.1,z.2]⟩
  obtain ⟨h,hh,h1,h2,h3⟩ := e.exists
  have oldLe : bestNovember n ≤ ENNReal.ofReal (trialCoefficient n a 0) := by
    apply iSup_le
    intro x
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr x.2.le) (J_positive hn0 x.2.le hb.le).le) (hm x x.2) hb.le
  have strict : trialCoefficient n a 0 < trialCoefficient n a h := by
    exact Real.rpow_lt_rpow (div_nonneg (sub_nonneg.mpr ha.le) hJ.le)
      (div_lt_div_of_pos_left (sub_pos.mpr ha) h2 h3) hb
  have hn' : 0 < trialCoefficient n a h := Real.rpow_pos_of_pos (div_pos (sub_pos.mpr ha) h2) _
  apply lt_of_le_of_lt oldLe
  apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hn').mpr strict)
  let aa : {x : ℝ // 1<x} := ⟨a,ha⟩
  let tt : {x : ℝ // 0≤x ∧ x<2/(n:ℝ) ∧ 0<novemberJ n aa (2/n) x} := ⟨h,hh.le,h1,h2⟩
  exact le_iSup_of_le aa (le_iSup_of_le tt le_rfl)

end Polya
