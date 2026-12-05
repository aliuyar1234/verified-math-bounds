import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Dobrowolski

open Polynomial

noncomputable def mahlerMeasure (P : Polynomial ℤ) : ℝ :=
  |(P.leadingCoeff : ℝ)| *
    ((P.map (Int.castRingHom ℂ)).roots.map (fun z => max 1 ‖z‖)).prod

theorem mahlerMeasure_eq_map (P : Polynomial ℤ) :
    mahlerMeasure P = (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  rw [mahlerMeasure, Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int]
  simp

theorem one_le_measure {P : Polynomial ℤ} (h : P ≠ 0) : 1 ≤ mahlerMeasure P := by
  rw [mahlerMeasure_eq_map]
  exact Polynomial.one_le_mahlerMeasure_of_ne_zero h

theorem one_lt_measure_of_nontorsion_root {P : Polynomial ℤ} (hP : P ≠ 0)
    (hnt : ∃ z : ℂ, Polynomial.aeval z P = 0 ∧ z ≠ 0 ∧ ∀ k : ℕ, 0 < k → z ^ k ≠ 1) :
    1 < mahlerMeasure P := by
  refine lt_of_le_of_ne (one_le_measure hP) ?_
  intro heq
  obtain ⟨z, heval, hz, hpow⟩ := hnt
  have hroot : z ∈ P.aroots ℂ := Polynomial.mem_aroots.mpr ⟨hP, heval⟩
  rw [mahlerMeasure_eq_map] at heq
  obtain ⟨k, hk, hk'⟩ := Polynomial.pow_eq_one_of_mahlerMeasure_eq_one heq.symm hz hroot
  exact hpow k hk hk'

theorem abs_leadingCoeff_le_measure (P : Polynomial ℤ) :
    |(P.leadingCoeff : ℝ)| ≤ mahlerMeasure P := by
  rw [mahlerMeasure_eq_map]
  simpa [leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int] using
    (P.map (Int.castRingHom ℂ)).leadingCoeff_le_mahlerMeasure

theorem abs_constant_le_measure (P : Polynomial ℤ) :
    |(P.coeff 0 : ℝ)| ≤ mahlerMeasure P := by
  rw [mahlerMeasure_eq_map]
  simpa using (P.map (Int.castRingHom ℂ)).norm_coeff_le_choose_mul_mahlerMeasure 0

noncomputable def profile (d : ℕ) : ℝ := (Real.log (Real.log d) / Real.log d) ^ 3

theorem profile_lt_one_twentieth {d : ℕ} (hd : 2 ≤ d) : profile d < 1 / 20 := by
  have hx : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  let x := Real.log (d : ℝ)
  let e := Real.exp 1
  have he : 0 < e := Real.exp_pos _
  have ht := Real.log_le_sub_one_of_pos (div_pos hx he)
  rw [Real.log_div hx.ne' he.ne', Real.log_exp] at ht
  have h : Real.log x / x ≤ 1 / e := by
    apply (div_le_div_iff₀ hx he).2
    have := (le_div_iff₀ he).mp (show Real.log x ≤ x / e by linarith)
    linarith
  have he' : (2718 : ℝ) / 1000 < e := by
    dsimp [e]
    linarith [Real.exp_one_gt_d9]
  have h' : (1 / e : ℝ) < 1000 / 2718 := by
    apply (div_lt_div_iff₀ he (by norm_num : (0 : ℝ) < 2718)).2
    linarith
  calc profile d = (Real.log x / x) ^ 3 := rfl
    _ ≤ (1 / e) ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone h
    _ < (1000 / 2718 : ℝ) ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)) h'
    _ < 1 / 20 := by norm_num

/-- The nonincreasing majorant used when the degree falls under descent. -/
noncomputable def majorant (d : ℕ) : ℝ :=
  if Real.log d < 3 then 1 / 20 else profile d

theorem profile_le_majorant {d : ℕ} (hd : 2 ≤ d) : profile d ≤ majorant d := by
  unfold majorant
  split
  · exact (profile_lt_one_twentieth hd).le
  · exact le_rfl

theorem majorant_pos (d : ℕ) : 0 < majorant d := by
  unfold majorant
  split
  · norm_num
  · rename_i h
    have hx : 1 < Real.log d := by linarith
    exact pow_pos (div_pos (Real.log_pos hx) (by linarith)) _

theorem majorant_antitone {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : majorant b ≤ majorant a := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hlog := Real.log_le_log ha0 (show (a:ℝ) ≤ b by exact_mod_cast hab)
  by_cases h : Real.log a < 3
  · by_cases h' : Real.log b < 3
    · simp [majorant, h, h']
    · simpa only [majorant, h, h', ite_false, ite_true] using
        (profile_lt_one_twentieth (ha.trans hab)).le
  · have h' : ¬ Real.log b < 3 := by linarith
    simp only [majorant, h, h', ite_false, profile]
    apply (Odd.strictMono_pow (by decide : Odd 3)).monotone
    apply Real.log_div_self_antitoneOn _ _ hlog
    · change Real.exp 1 ≤ Real.log a
      linarith [Real.exp_one_lt_d9]
    · change Real.exp 1 ≤ Real.log b
      linarith [Real.exp_one_lt_d9]

def Bounds (P : Polynomial ℤ) : Prop :=
  (66012 : ℝ) / 100000 * profile P.natDegree < Real.log (mahlerMeasure P) ∧
  1 + (66190 : ℝ) / 100000 * profile P.natDegree < mahlerMeasure P

theorem bounds_of_measure_ge {P : Polynomial ℤ} (hd : 2 ≤ P.natDegree)
    (hM : 26 / 25 ≤ mahlerMeasure P) : Bounds P := by
  have hb := profile_lt_one_twentieth hd
  have hm : 0 < mahlerMeasure P := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 26/25)
  have ht := Real.log_le_log (by norm_num : (0 : ℝ) < 26/25) hM
  constructor <;> linarith

theorem bounds_of_large_coefficient {P : Polynomial ℤ} (hd : 2 ≤ P.natDegree)
    (hc : 2 ≤ |P.leadingCoeff| ∨ 2 ≤ |P.coeff 0|) : Bounds P := by
  apply bounds_of_measure_ge hd
  obtain h | h := hc
  · have h' : (2 : ℝ) ≤ |(P.leadingCoeff : ℝ)| := by exact_mod_cast h
    linarith [abs_leadingCoeff_le_measure P]
  · have h' : (2 : ℝ) ≤ |(P.coeff 0 : ℝ)| := by exact_mod_cast h
    linarith [abs_constant_le_measure P]

theorem bounds_degree_two {P : Polynomial ℤ} (hd : P.natDegree = 2) : Bounds P := by
  have hP : P ≠ 0 := by rintro rfl; simp at hd
  have hm := one_le_measure hP
  have hl := Real.log_nonneg hm
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := Real.log_neg h2 (by linarith [Real.log_two_lt_d9])
  have hb : profile P.natDegree < 0 := by
    rw [profile, hd]
    norm_num only [Nat.cast_ofNat]
    exact Odd.pow_neg (by decide : Odd 3) (div_neg_of_neg_of_pos ht h2)
  constructor <;> linarith

end Dobrowolski
