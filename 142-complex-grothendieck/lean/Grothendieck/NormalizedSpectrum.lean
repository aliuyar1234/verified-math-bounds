import Grothendieck.AngularSpectrum
import Grothendieck.RadialColumns

open Finset
namespace Grothendieck.Harmonic

def orderOf (a b : ℕ) := min a b
def chargeGap (a b : ℕ) := (a-b)+(b-a)

private theorem pairDegree (a b : ℕ) : max a b=orderOf a b+chargeGap a b := by
  unfold orderOf chargeGap
  omega

private theorem wick_center (a b : ℝ) (i j : ℕ) :
    wickCell a b i j=(orderOf i j).factorial*Radial.cell a b (orderOf i j) (chargeGap i j) := by
  by_cases h : i≤j
  · have hh := Radial.wickCell_eq_cell a b i (j-i)
    simpa [orderOf,chargeGap,h,Nat.sub_eq_zero_of_le h,Nat.add_sub_of_le h] using hh
  · have h' : j ≤ i := by omega
    rw [Radial.wickCell_swap]
    have hh := Radial.wickCell_eq_cell a b j (i-j)
    simpa [orderOf,chargeGap,h',Nat.sub_eq_zero_of_le h',Nat.add_sub_of_le h'] using hh

noncomputable def normCell (idx : Fin 96) (u m : ℕ) : ℝ :=
  Radial.cell (edge idx.castSucc) (edge idx.succ) u m/(Radial.orderScale u m:ℝ)

noncomputable def normProjection (s : Array ℤ) (k : Fin 97) (u m v h : ℕ) : ℝ :=
  ∑ i : Fin 96, ∑ j : Fin 96, (coefficient s i j k:ℝ)*normCell i u m*normCell j v h

private theorem pullScale (idx : Fin 96) (a b : ℕ) :
    wickCell (edge idx.castSucc) (edge idx.succ) a b =
    ((orderOf a b).factorial*(Radial.orderScale (orderOf a b) (chargeGap a b):ℝ))*
      normCell idx (orderOf a b) (chargeGap a b) := by
  rw [wick_center,normCell]
  have hs : (Radial.orderScale (orderOf a b) (chargeGap a b):ℝ)≠0 := by unfold Radial.orderScale; positivity
  field_simp

theorem projectionMode_norm (s : Array ℤ) (k : Fin 97) (a b c d : ℕ) :
    projectionMode s k a b c d =
      ((orderOf a b).factorial*(Radial.orderScale (orderOf a b) (chargeGap a b):ℝ))*
      ((orderOf c d).factorial*(Radial.orderScale (orderOf c d) (chargeGap c d):ℝ))*
      normProjection s k (orderOf a b) (chargeGap a b) (orderOf c d) (chargeGap c d) := by
  simp only [projectionMode,normProjection,pullScale,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def orderWeight (u m : ℕ) : ℚ := (Radial.orderScale u m:ℚ)^2/(u+1).ascFactorial m

private theorem cancel_factorials (a b : ℕ) :
    ((a+b).choose a:ℝ)/(a+b).factorial * (((orderOf a b).factorial:ℝ)*Radial.orderScale (orderOf a b) (chargeGap a b))^2 =
    (orderWeight (orderOf a b) (chargeGap a b):ℝ) := by
  let u := orderOf a b
  let m := chargeGap a b
  have hc : ((a+b).choose a:ℝ)*a.factorial*b.factorial=(a+b).factorial := by
    exact_mod_cast (show (a+b).choose a*a.factorial*b.factorial=(a+b).factorial by
      simpa using Nat.choose_mul_factorial_mul_factorial (n:=a+b) (k:=a) (by omega))
  have hm : u.factorial*(u+1).ascFactorial m=(max a b).factorial := by
    rw [pairDegree]; exact Nat.factorial_mul_ascFactorial _ _
  have he : a.factorial*b.factorial=u.factorial*(max a b).factorial := by
    by_cases h : a≤b
    · simp [u,orderOf,h]
    · simp [u,orderOf,show b≤a by omega,Nat.mul_comm]
  have hh : ((a+b).choose a:ℝ)*((u.factorial:ℝ)*u.factorial*(u+1).ascFactorial m)=(a+b).factorial := by
    exact_mod_cast (show (a+b).choose a*(u.factorial*u.factorial*(u+1).ascFactorial m)=(a+b).factorial by
      rw [Nat.mul_assoc u.factorial,hm,← he,← Nat.mul_assoc]
      exact_mod_cast hc)
  have h₀ : (↑(a+b).factorial:ℝ)≠0 := by positivity
  have h₁ : (↑((u+1).ascFactorial m):ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (Nat.ascFactorial_pos u m)
  change _ * ((u.factorial:ℝ)*Radial.orderScale u m)^2 = (orderWeight u m : ℝ)
  simp only [orderWeight,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]
  field_simp [h₀,h₁]
  linear_combination (norm := ring_nf) (Radial.orderScale u m:ℝ)^2*hh

/-- Each admissible energy is a squared normalized projection times two rational
factors. The factorials and the powers of two cancel before numerical evaluation. -/
theorem normalized_energy (s : Array ℤ) (k : Fin 97) (a b c d : ℕ) :
    (((a+b).choose a:ℝ)/(a+b).factorial)*(((c+d).choose c:ℝ)/(c+d).factorial)*
       (projectionMode s k a b c d)^2 =
    (orderWeight (orderOf a b) (chargeGap a b):ℝ)*(orderWeight (orderOf c d) (chargeGap c d):ℝ)*
       (normProjection s k (orderOf a b) (chargeGap a b) (orderOf c d) (chargeGap c d))^2 := by
  rw [projectionMode_norm,← cancel_factorials,← cancel_factorials]
  ring

end Grothendieck.Harmonic
