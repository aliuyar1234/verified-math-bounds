import Polya.Data.PlateFiniteTable
import Polya.Data.PlateTailTable
import Polya.Data.BuckFiniteTable
import Polya.Data.BuckTailTable

namespace Polya
open _root_.Polya.Dual

private theorem combine {s : Spec} (P : Primal s) (b : Poly) (w : Array Int)
    (F : Factors) (hw : s.base w F = b) (C ε : ℚ) (he₀ : 0 ≤ ε) (he₁ : ε < 1)
    (hf : ∑ k : Fin s.finiteCount, baseScore s false k (P.X false k) b ≤ (C:ℝ))
    (ht : ∀ k : Fin s.tailCount, baseScore s true k (P.X true k) b ≤
      (ε:ℝ)*∑ h : Fin 6, P.X true k h 0) : P.M ≤ ((C/(1-ε):ℚ):ℝ) := by
  have H := P.global w F
  rw [hw] at H
  have T := Finset.sum_le_sum (s := Finset.univ) (fun k _ => ht k)
  rw [← Finset.mul_sum] at T
  have E := mul_le_mul_of_nonneg_left P.tailEnergy (show (0:ℝ) ≤ ε by exact_mod_cast he₀)
  push_cast
  apply (le_div_iff₀ (by exact_mod_cast (sub_pos.mpr he₁))).2
  nlinarith only [H,hf,T,E]

theorem clamped_plate_mass (P : Primal plateSpec) :
    P.M ≤ ((PlateFiniteValue/(1-PlateTailValue):ℚ):ℝ) := by
  apply combine P plateBase plateWeights plateGlobalFactors plateBase_checked
    PlateFiniteValue PlateTailValue (by decide +kernel) (by decide +kernel) _ (PlateTailEntry P)
  have H := Finset.sum_le_sum (s := Finset.univ) (fun k _ => PlateFiniteEntry P k)
  rw [← Rat.cast_sum, PlateFiniteSum] at H
  exact H

theorem buckling_mass (P : Primal buckSpec) :
    P.M ≤ ((BuckFiniteValue/(1-BuckTailValue):ℚ):ℝ) := by
  apply combine P buckBase buckWeights buckGlobalFactors buckBase_checked
    BuckFiniteValue BuckTailValue (by decide +kernel) (by decide +kernel) _ (BuckTailEntry P)
  have H := Finset.sum_le_sum (s := Finset.univ) (fun k _ => BuckFiniteEntry P k)
  rw [← Rat.cast_sum, BuckFiniteSum] at H
  exact H

/-- Exact millionth floors of the two conservative mass conversions. -/
theorem planar_rounding :
    let plate := PlateFiniteValue / (1-PlateTailValue)
    let buck := BuckFiniteValue / (1-BuckTailValue)
    (760115:ℚ)/1000000 ≤ 1/plate^2 ∧ 1/plate^2 < 760116/1000000 ∧
    (910806:ℚ)/1000000 ≤ 1/buck ∧ 1/buck < 910807/1000000 := by decide +kernel

/-- Planar plate coefficient for every feasible moment array. -/
theorem clamped_plate_planar_record (P : Primal plateSpec) (h : 0 < P.M) :
    (760115:ℝ)/1000000 ≤ 1/P.M^2 := by
  let B := PlateFiniteValue/(1-PlateTailValue)
  have H : P.M ≤ (B:ℝ) := clamped_plate_mass P
  have hr : (760115:ℚ)/1000000 * B^2 ≤ 1 := by dsimp [B]; decide +kernel
  apply (le_div_iff₀ (by positivity)).2
  have hb : (760115:ℝ)/1000000 * (B:ℝ)^2 ≤ 1 := by
    have H' : ((760115/1000000 * B^2 : ℚ):ℝ) ≤ ((1:ℚ):ℝ) := Rat.cast_le.mpr hr
    push_cast at H'
    exact H'
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le H 2) (by norm_num)).trans hb

/-- Direct pencil coefficient for every feasible moment array. -/
theorem buckling_planar_record (P : Primal buckSpec) (h : 0 < P.M) :
    (910806:ℝ)/1000000 ≤ 1/P.M := by
  let B := BuckFiniteValue/(1-BuckTailValue)
  have H : P.M ≤ (B:ℝ) := buckling_mass P
  have hr : (910806:ℚ)/1000000 * B ≤ 1 := by dsimp [B]; decide +kernel
  apply (le_div_iff₀ h).2
  have hb : (910806:ℝ)/1000000 * (B:ℝ) ≤ 1 := by
    have H' : ((910806/1000000 * B : ℚ):ℝ) ≤ ((1:ℚ):ℝ) := Rat.cast_le.mpr hr
    push_cast at H'
    exact H'
  exact (mul_le_mul_of_nonneg_left H (by norm_num)).trans hb

/-- Restores the physical scale when the planar mass normalization is supplied. -/
theorem clamped_plate_planar_scaled (P : Primal plateSpec) (hM : 0 < P.M)
    (k : ℕ) (V Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hcount : P.M * Real.sqrt Λ = 4*Real.pi*k/V) :
    (760115:ℝ)/1000000 * (4*Real.pi*k/V)^2 ≤ Λ := by
  have H := (le_div_iff₀ (sq_pos_of_pos hM)).mp (clamped_plate_planar_record P hM)
  rw [← hcount, mul_pow, Real.sq_sqrt hΛ, ← mul_assoc]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right H hΛ

theorem buckling_planar_scaled (P : Primal buckSpec) (hM : 0 < P.M)
    (k : ℕ) (V σ : ℝ) (hσ : 0 ≤ σ) (hcount : P.M*σ = 4*Real.pi*k/V) :
    (910806:ℝ)/1000000 * (4*Real.pi*k/V) ≤ σ := by
  have H := (le_div_iff₀ hM).mp (buckling_planar_record P hM)
  rw [← hcount, ← mul_assoc]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right H hσ

end Polya

