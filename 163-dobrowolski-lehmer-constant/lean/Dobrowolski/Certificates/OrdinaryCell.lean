import Dobrowolski.Certificates.Profile
import Dobrowolski.Certificates.LowCell
import Mathlib.Analysis.Real.Pi.Bounds

namespace Dobrowolski.Certificates

open Finset Polynomial Real OrbitDescent

/-- A rational discriminant floor at the left endpoint of an ordinary cell. -/
def floorValid (a : ℚ) (k : ℕ) (δ : ℚ) : Prop :=
  δ ≤ 0 ∨ (4 ≤ k ∧ (upperLog (k-1):ℚ) < a*logScale ∧
    δ ≤ 1+1144/1000-(2+3*((upperLog k:ℚ)/logScale))/k)

instance (a δ : ℚ) (k : ℕ) : Decidable (floorValid a k δ) := by unfold floorValid; infer_instance

private theorem log_pi_floor : 1144/1000 ≤ log π := by
  have hh := reduced_log_interval (x := 314/100) (u := 157/100) (e := 1) (k := 8)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at hh
  have hp := log_le_log (by norm_num : (0:ℝ) < 314/100) (show (314:ℝ)/100 ≤ π by linarith [Real.pi_gt_d2])
  linarith [hh.1]

theorem floorValid.sound {a δ : ℚ} {k : ℕ} (h : floorValid a k δ) {z : K}
    (hi : IsIntegral ℤ z) (hs : PowerSeparated (minpoly ℤ z)) {n : ℕ} (hn : 0 < n)
    (hdeg : (a:ℝ) ≤ log (minpoly ℤ z).natDegree) :
    (minpoly ℤ z).natDegree*(δ:ℝ) ≤ log (powerFactor z n n) := by
  let d := (minpoly ℤ z).natDegree
  have hd : 0 < d := minpoly.natDegree_pos hi
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  rcases h with h | ⟨hk,ha,hδ⟩
  · have hh := log_nonneg (powerFactor_ge_one hi hs hn hn)
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by exact_mod_cast h)).trans hh
  · have hscale : 0 < (logScale:ℝ) := by norm_num [logScale]
    have h₁ := (fixed_log_valid (n := k-1) (by omega)).2
    have ha' : ((upperLog (k-1)):ℝ) < (a:ℝ)*logScale := by exact_mod_cast ha
    have hlow : k ≤ d := by
      by_contra! hsmall
      have hh := log_le_log hd₀ (by exact_mod_cast (show d ≤ k-1 by omega) : (d:ℝ) ≤ ((k-1:ℕ):ℝ))
      have ht := mul_le_mul_of_nonneg_left (hdeg.trans hh) hscale.le
      linarith only [ht,h₁,ha']
    have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
    have hk₀ : 0 < (k:ℝ) := by linarith
    have hkd : (k:ℝ) ≤ d := by exact_mod_cast hlow
    have hlo := Real.log_div_self_antitoneOn (show exp 1 ≤ k by linarith [exp_one_lt_three])
      (show exp 1 ≤ d by linarith [exp_one_lt_three]) hkd
    change log d/d ≤ log k/k at hlo
    have hrec : 2/(d:ℝ) ≤ 2/(k:ℝ) := div_le_div_of_nonneg_left (by norm_num) hk₀ hkd
    have h₂ := (fixed_log_valid (n := k) (by omega)).2
    have hlog : log k ≤ ((upperLog k):ℝ)/logScale := (le_div_iff₀ hscale).mpr (by linarith only [h₂])
    have hlog' := div_le_div_of_nonneg_right hlog hk₀.le
    have hδ' : (δ:ℝ) ≤ 1+1144/1000-(2+3*((upperLog k:ℝ)/logScale))/k := by
      have hh := (Rat.cast_le (K := ℝ)).mpr hδ
      push_cast at hh
      exact hh
    have hδD : (δ:ℝ) ≤ 1+log π-(2+3*log d)/d := by
      linear_combination hδ'+hrec+3*hlo+3*hlog'+log_pi_floor
    have hf := ordinary_powered_floor hi hs (by omega : 4 ≤ d) hn
    dsimp only at hf
    have he : ((2+3*log d)/(d:ℝ))*(d:ℝ)=_ := div_mul_cancel₀ _ hd₀.ne'
    change (d:ℝ)*δ ≤ _
    change (d:ℝ)*(1+log π)-(2+3*log d) ≤ _ at hf
    linarith only [hf,mul_le_mul_of_nonneg_right hδD hd₀.le,he]

def PrimeProfile.Stats.plainCell (s : PrimeProfile.Stats) (a b δ : ℚ) (e f : ℕ) : LowCell :=
  let den : ℚ := 2*s.mass*s.height
  ⟨a,b,(s.gainPower*0.6931471803+s.squares*δ)/den,s.squares/den,e,f⟩

theorem PrimeProfile.Stats.plain_sound {w : PrimeProfile} {s : PrimeProfile.Stats} (hc : w.checks s)
    {a b δ : ℚ} {k e f : ℕ} (hv : (s.plainCell a b δ e f).valid) (hf : floorValid a k δ)
    {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hs : PowerSeparated (minpoly ℤ z))
    (hd : 2 ≤ (minpoly ℤ z).natDegree) (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc (a:ℝ) (b:ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) := by
  have hn (i : ↥w.support) : 0 < i.val := by
    rcases hc.2.1 i.val i.prop with h | h
    · omega
    · exact (primeTest_sound h).pos
  have H := PrimeProfile.measure_line hc hi hz hs δ (fun i => hf.sound hi hs (hn i) hx.1)
  have he : (((s.plainCell a b δ e f).intercept:ℚ):ℝ)-
      (s.plainCell a b δ e f).slope*log (minpoly ℤ z).natDegree ≤ log (mahlerMeasure (minpoly ℤ z)) := by
    push_cast [plainCell]
    convert H using 1
    ring
  have hb := (s.plainCell a b δ e f).sound hv hd hx he
  rwa [exp_log (zero_lt_one.trans_le (one_le_measure (minpoly.ne_zero hi)))] at hb

end Dobrowolski.Certificates
