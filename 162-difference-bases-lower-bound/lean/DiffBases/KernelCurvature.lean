import DiffBases.HarmonicInputs
import DiffBases.CircleWindow

open MeasureTheory Real

namespace DiffBases.Certificate

def momentWeight (k : ℕ) : List ℤ → ℤ
  | [] => 0
  | a::as => a*(k:ℤ)^2 + momentWeight (k+1) as

private theorem poly_quadratic (z : ℝ) (as : List ℤ) (k : ℕ)
    (hnn : ∀ a ∈ as, 0 ≤ a) :
    (as.sum:ℝ)-(momentWeight k as:ℝ)*z^2/2 ≤ Poly.cosineSum z k as := by
  induction as generalizing k with
  | nil => simp [Poly.cosineSum,momentWeight]
  | cons a as ih =>
    have H := ih (k+1) (fun b hb ↦ hnn b (List.mem_cons_of_mem _ hb))
    have ha : 0 ≤ (a:ℝ) := by exact_mod_cast hnn a List.mem_cons_self
    have H' := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x:=(k:ℝ)*z)) ha
    simp only [Poly.cosineSum,momentWeight,List.sum_cons,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    linarith

theorem quintic_curvature (z : ℝ) :
    1-decode 3509148623108410*z^2 ≤ Poly.cosineSum (trialFrequency*z) 0 quintic / quintic.sum := by
  have H := poly_quadratic (trialFrequency*z) quintic 0 (by decide)
  norm_num [momentWeight,quintic,trialFrequency,decode,unit] at H ⊢
  linarith [sq_nonneg z]

theorem extra_curvature (z : ℝ) :
    1-decode 4136821135643092*z^2 ≤ Poly.cosineSum (trialFrequency*z) 0 Poly.r3 / Poly.r3.sum := by
  have H := poly_quadratic (trialFrequency*z) Poly.r3 0 (by decide)
  norm_num [momentWeight,Poly.r3,trialFrequency,decode,unit] at H ⊢
  linarith [sq_nonneg z]

/-- A nonnegative quadratic majorant of the real window also bounds the
periodic window when its value is invariant under the centered lift. -/
theorem window_le_quadratic {r z K Q : ℝ} (hr : 0 < r) (hk : K*r^2 ≤ 1) (hQ : 0 ≤ Q)
    (hcurve : 1-K*z^2 ≤ Q) : window r z ≤ Q := by
  apply max_le hQ
  have hc := (le_div_iff₀ (sq_pos_of_pos hr)).mpr hk
  have h := mul_le_mul_of_nonneg_right hc (sq_nonneg z)
  rw [one_div_mul_eq_div] at h
  linarith

private theorem sum_periodic (θ : ℝ) (n : ℤ) (k : ℕ) (as : List ℤ) :
    Poly.cosineSum (θ-n*(2*π)) k as = Poly.cosineSum θ k as := by
  induction as generalizing k with
  | nil => rfl
  | cons a as ih =>
    rw [Poly.cosineSum,Poly.cosineSum,ih]
    rw [show (k:ℝ)*(θ-n*(2*π)) = k*θ-((k:ℤ)*n:ℤ)*(2*π) by push_cast; ring,cos_sub_int_mul_two_pi]

private theorem circle_poly_majorant {L w r : ℝ} {turns : ℤ} (hp : w*L=turns*(2*π)) (rpos : 0 < r)
    (as : List ℤ) (k : ℝ) (hκ : k*r^2 ≤ 1)
    (hpos : ∀ z, 0 ≤ Poly.cosineSum (w*z) 0 as / as.sum)
    (hcurve : ∀ z : ℝ, 1-k*z^2 ≤ Poly.cosineSum (w*z) 0 as / as.sum) (c x : ℝ) :
    circleWindow L r (c:AddCircle L) x ≤ Poly.cosineSum (w*(c-x)) 0 as / as.sum := by
  let z := centeredCoordinate L 0 (c-x)
  have he : ‖(c:AddCircle L)-(x:AddCircle L)‖ = |z| := by
    rw [← AddCircle.coe_sub,AddCircle.norm_eq]; simp [z,centeredCoordinate]
  have hw : w*z = w*(c-x) - ((round (L⁻¹*(c-x))*turns : ℤ):ℝ)*(2*π) := by
    simp only [z,centeredCoordinate,sub_zero,Int.cast_mul]
    generalize (round (L⁻¹*(c-x)) : ℝ) = n
    linear_combination -n*hp
  have hh := window_le_quadratic rpos hκ (hpos z) (hcurve z)
  rw [hw,sum_periodic] at hh
  simpa only [circleWindow,he,window,sq_abs] using hh

theorem quintic_circle_majorant {L r : ℝ} {turns : ℤ} (period : trialFrequency*L=turns*(2*π))
    (hr : 0 < r) (hκ : decode 3509148623108410*r^2 ≤ 1) (c x : ℝ) :
    circleWindow L r (c:AddCircle L) x ≤ Poly.cosineSum (trialFrequency*(c-x)) 0 quintic / quintic.sum := by
  apply circle_poly_majorant period hr _ _ hκ _ quintic_curvature
  intro z
  exact div_nonneg (quintic_nonneg _) (by norm_num [quintic])

theorem extra_circle_majorant {L r : ℝ} {turns : ℤ} (period : trialFrequency*L=turns*(2*π))
    (hr : 0 < r) (hκ : decode 4136821135643092*r^2 ≤ 1) (c x : ℝ) :
    circleWindow L r (c:AddCircle L) x ≤ Poly.cosineSum (trialFrequency*(c-x)) 0 Poly.r3 / Poly.r3.sum := by
  apply circle_poly_majorant period hr _ _ hκ _ extra_curvature
  intro z
  exact div_nonneg (Poly.r3_nonneg _) (by norm_num [Poly.r3])

end DiffBases.Certificate
