import Grothendieck.ColumnSpectrum
import Grothendieck.PreparedBounds

open Finset
namespace Grothendieck.Harmonic

def tickSum (t : RadialInput) (s : Array ℤ) (D E : ℕ) : ℕ := ∑ k : Fin 97, tickMode t s k D E

noncomputable def angularCenter (t : RadialInput) (s : Array ℤ) (p q : ℚ) (neg : Bool) (n : ℕ) : ℚ :=
  ∑ D∈range (n+1), ∑ E∈range (n+1), preCoefficient p q neg n D E*((tickSum t s D E:ℚ)/energyGrid)

theorem angularCenter_error (t : RadialInput) (s : Array ℤ) {p q : ℚ} (hp : 0≤p ∧ p≤1)
    (hq : 0≤q ∧ q≤1) (neg : Bool) {n : ℕ} (hn : n≤1219) :
    ‖taylorCoefficient (Row.angular p q neg s).continuation n-(angularCenter t s p q neg n:ℂ)‖≤
      29/10^11 := by
  let scale : ℝ := 97*(2/10^18)
  let a (D E : ℕ) : ℝ := (preCoefficient p q neg n D E:ℝ)*∑ k : Fin 97, oneMode s k D E
  let b (D E : ℕ) : ℝ := (preCoefficient p q neg n D E:ℝ)*((tickSum t s D E:ℝ)/energyGrid)
  have he (D E : ℕ) : |a D E-b D E|≤scale := by
    simp only [a,b,← mul_sub,abs_mul]
    by_cases h : D+E≤n
    · have hpre : |(preCoefficient p q neg n D E:ℝ)|≤1 := by exact_mod_cast preCoefficient_abs hp hq neg D E n
      apply (mul_le_of_le_one_left (abs_nonneg _) hpre).trans
      simp only [tickSum,Nat.cast_sum,Finset.sum_div,← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ _k : Fin 97, (2/10^18:ℝ) := Finset.sum_le_sum (fun k _ => tickMode_error t s k (h.trans hn))
        _ = scale := by simp [scale]
    · rw [preCoefficient_zero _ _ _ (by omega : n<D+E)]
      simp only [Rat.cast_zero,abs_zero,zero_mul]
      exact (by norm_num [scale] : (0:ℝ)≤scale)
  have hb : (angularCenter t s p q neg n:ℝ)=∑ D∈range (n+1), ∑ E∈range (n+1), b D E := by
    unfold angularCenter
    simp only [b,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast]
  rw [angular_taylor_spectrum,← Complex.ofReal_ratCast,hb,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |(∑ D∈range (n+1), ∑ E∈range (n+1), a D E)-(∑ D∈range (n+1), ∑ E∈range (n+1), b D E)|≤_
  simp only [← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _D∈range (n+1), ∑ _E∈range (n+1), scale := sum_le_sum fun D _ =>
      (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun E _ => he D E)
    _ = ((n:ℝ)+1)*(((n:ℝ)+1)*scale) := by simp
    _ ≤ 1220*(1220*scale) := by
      have hh : (n:ℝ)+1≤1220 := by exact_mod_cast (show n+1≤1220 by omega)
      have hs : 0≤scale := by norm_num [scale]
      exact mul_le_mul hh (mul_le_mul_of_nonneg_right hh hs) (by positivity) (by norm_num)
    _ ≤ _ := by norm_num [scale]

end Grothendieck.Harmonic
