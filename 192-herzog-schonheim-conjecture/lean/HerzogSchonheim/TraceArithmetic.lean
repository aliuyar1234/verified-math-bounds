module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Divisibility for the two traces in an integral eigenspace -/

public section
namespace HerzogSchonheim.Involution

private theorem multiple {k t : ℤ} {b d : ℕ} (h : k*d = (3:ℤ)^b*t)
    (hd : ¬3 ∣ d) : (3:ℤ)^b ∣ k := by
  have hh : (3:ℤ)^b ∣ k*d := ⟨_,h⟩
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hh
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  exact ((Nat.prime_three.coprime_iff_not_dvd.mpr hd).pow_left b).dvd_of_dvd_mul_right hh

theorem scalar_or_multiple {k t u : ℤ} {b d a : ℕ} (hd : 0 < d)
    (h : (k:ℝ)*d = 3^b*t) (h' : (k:ℝ)*a = 3^b*u)
    (ht : (t:ℝ) = d-2*a) (hl : -(d:ℝ) ≤ t) (_hu : (t:ℝ) ≤ d) :
    (3:ℤ) ∣ t ∨ (t:ℝ) = d ∨ (t:ℝ) = -d := by
  by_cases hh : (3:ℤ) ∣ t
  · exact .inl hh
  have he : t = (d:ℤ)-2*a := by exact_mod_cast ht
  have h1 : k*(d:ℤ) = (3:ℤ)^b*t := by exact_mod_cast h
  have h2 : k*(a:ℤ) = (3:ℤ)^b*u := by exact_mod_cast h'
  have hk : (3:ℤ)^b ∣ k := by
    by_cases h : 3 ∣ d
    · exact multiple h2 (by omega)
    exact multiple h1 h
  obtain ⟨v,hv⟩ := hk
  rw [hv,mul_assoc] at h1
  have hm := mul_left_cancel₀ (by positivity : (3:ℤ)^b ≠ 0) h1
  have ha : (v:ℝ)*d = t := by exact_mod_cast hm
  have hv : -1 ≤ (v:ℝ) ∧ (v:ℝ) ≤ 1 := by
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    exact ⟨le_of_mul_le_mul_right (by linarith) hd',le_of_mul_le_mul_right (by linarith) hd'⟩
  have hv' : -1 ≤ v ∧ v ≤ 1 := by exact_mod_cast hv
  have hn : v ≠ 0 := by intro e;rw [e,zero_mul] at hm;omega
  right
  rcases (show v = 1 ∨ v = -1 by omega) with rfl | rfl <;> norm_num at ha <;> tauto

end HerzogSchonheim.Involution
