import Dobrowolski.Spherical.Upstream.Jacobi

namespace Dobrowolski.Spherical

open SpherePacking Real

private theorem edge_squared {D i : ℕ} (hD : 3 ≤ D) :
    (Gegenbauer.jacobiCoefficient D 0 i)^2 =
      ((i+1:ℝ)*(i+D-2)) / ((2*i+D-2)*(2*i+D)) := by
  have hn : (3:ℝ) ≤ D := by exact_mod_cast hD
  have ha : 0 < (i:ℝ)+D-2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hb : 0 < 2*(i:ℝ)+D-2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hc : 0 < 2*(i:ℝ)+D := by linarith
  unfold Gegenbauer.jacobiCoefficient
  simp only [Nat.cast_zero,sub_zero,add_zero,div_pow,sq_sqrt (by positivity :
    0 ≤ ((i:ℝ)+1)*(i+D-2)*(2*i+D-2)*(2*i+D))]
  field_simp

/-- Uniform lower bound on each off-diagonal entry in a fixed-width window.
The chop is at the ceiling of t times the ambient dimension. -/
theorem edge_lower {D D₀ w i : ℕ} {a t : ℝ} (hD₀ : 3 ≤ D₀) (hD : D₀ ≤ D)
    (ht : 0 < t)
    (hl : (D:ℝ)*t ≤ i+w) (hu : (i:ℝ) ≤ D*t+1)
    (hj : 0 ≤ t-w/(D₀:ℝ)) (hℓ : 0 ≤ 1+(t-w/(D₀:ℝ))-2/D₀)
    (hnum : a^2*(1+2*t+2/D₀)^2 ≤ (t-w/(D₀:ℝ))*(1+(t-w/(D₀:ℝ))-2/D₀)) :
    a ≤ Gegenbauer.jacobiCoefficient D 0 i := by
  let j := t-w/(D₀:ℝ)
  let l := 1+j-2/D₀
  let B := 1+2*t+2/D₀
  have h₀ : 0 < (D₀:ℝ) := by exact_mod_cast (show 0<D₀ by omega)
  have hDD : (D₀:ℝ) ≤ D := by exact_mod_cast hD
  have hdp : 0 < (D:ℝ) := h₀.trans_le hDD
  have c₁ : (w:ℝ) ≤ w/(D₀:ℝ)*D := by
    calc _ = w/(D₀:ℝ)*D₀ := (div_mul_cancel₀ _ h₀.ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_left hDD (by positivity)
  have c₂ : (2:ℝ) ≤ 2/(D₀:ℝ)*D := by
    calc _ = 2/(D₀:ℝ)*D₀ := (div_mul_cancel₀ _ h₀.ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_left hDD (by positivity)
  have H₁ : j*D ≤ (i:ℝ)+1 := by dsimp [j]; linarith only [hl,c₁]
  have H₂ : l*D ≤ (i:ℝ)+D-2 := by dsimp [l,j]; linarith only [hl,c₁,c₂]
  have H₃ : 2*(i:ℝ)+D-2 ≤ B*D := by dsimp [B]; linarith only [hu,c₂]
  have H₄ : 2*(i:ℝ)+D ≤ B*D := by dsimp [B]; linarith only [hu,c₂]
  have n₀ : (3:ℝ) ≤ D := by exact_mod_cast hD₀.trans hD
  have hp : 0 < 2*(i:ℝ)+D-2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hp' : 0 < 2*(i:ℝ)+D := by linarith
  have hj' : 0 ≤ j := hj
  have hl' : 0 ≤ l := hℓ
  have hb' : 0 ≤ B := by dsimp [B]; positivity
  have hnu : a^2*B^2 ≤ j*l := hnum
  have hcomp : a^2*((2*(i:ℝ)+D-2)*(2*i+D)) ≤ ((i:ℝ)+1)*(i+D-2) := calc
    _ ≤ a^2*((B*D)*(B*D)) := mul_le_mul_of_nonneg_left
      (mul_le_mul H₃ H₄ hp'.le (by positivity)) (sq_nonneg _)
    _ = (a^2*B^2)*(D:ℝ)^2 := by ring
    _ ≤ (j*l)*(D:ℝ)^2 := mul_le_mul_of_nonneg_right hnu (sq_nonneg _)
    _ = (j*D)*(l*D) := by ring
    _ ≤ _ := mul_le_mul H₁ H₂ (by positivity) (by positivity)
  have hs := (le_div_iff₀ (mul_pos hp hp')).mpr hcomp
  rw [← edge_squared (hD₀.trans hD)] at hs
  have hpos := Gegenbauer.jacobiCoefficient_pos (hD₀.trans hD) (Nat.zero_le i)
  nlinarith only [hs,hpos]

end Dobrowolski.Spherical
