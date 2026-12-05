import Polya.GramCaps
import Polya.R1Arithmetic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Polya.R1
open MeasureTheory intervalIntegral

/-- The signed Fourier objective, before taking its positive part. -/
def objective (A K U V b h d r p E : ℝ) :=
  A - K*r^2 - (U+V*r^2)*E - d*E^2 - b*p^2 - h*r*p

private theorem lin_energy {c E p : ℝ} (hp : p^2 ≤ E) (hE : E ≤ 1) :
    c*E ≤ max 0 c + min 0 c*p^2 := by
  by_cases hc : 0 ≤ c
  · rw [max_eq_right hc, min_eq_left hc]
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hE)]
  · rw [max_eq_left (le_of_not_ge hc), min_eq_right (le_of_not_ge hc)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (sub_nonneg.mpr hp)]

private theorem complete_square {B t p : ℝ} (hb : 0 < B) :
    t*p-B*p^2 ≤ t^2/(4*B) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (t-2*B*p)]

private theorem product_majorant {q f F D : ℝ} (hq : 0 < q) (hf : 0 ≤ f)
    (hd : F+q*f ≤ D) : f*F ≤ D^2/(4*q) := by
  rw [le_div_iff₀ (by positivity)]
  by_cases hv : 0 ≤ F
  · have h0 := add_nonneg hv (mul_nonneg hq.le hf)
    nlinarith [sq_nonneg (F-q*f), mul_self_le_mul_self h0 hd]
  · have hh := mul_nonpos_of_nonneg_of_nonpos hf (le_of_not_ge hv)
    exact (mul_nonpos_of_nonpos_of_nonneg hh (by positivity)).trans (sq_nonneg D)

/-- The quartic D from the cell certificate, in its completed-square form. -/
def quartic (A K U V b h d mid y q anchor r : ℝ) :=
  let c := q*y^2-(U+V*mid^2+2*d*anchor)
  let B0 := b-min 0 c
  let t := 2*q*y-(h+2*q*y^2)*r
  A - K*r^2 + d*anchor^2 + q*(1-2*y*r+y^2*r^2) + max 0 c +
    t^2/(4*B0) - anchor*V*(r^2-mid^2) + (V*(r^2-mid^2))^2/(4*d)

theorem polynomial_majorant {A K U V b h d mid y q anchor r p E f : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (hf : 0 ≤ f) (hf1 : f ≤ 1) (hp : p^2 ≤ E) (hE : E ≤ 1)
    (hgram : f*(r-p)^2 ≤ (1-f)*(E-p^2)) :
    f*objective A K U V b h d r p E ≤
      (quartic A K U V b h d mid y q anchor r)^2 / (4*q) := by
  apply product_majorant hq hf
  let c := q*y^2-(U+V*mid^2+2*d*anchor)
  let z := V*(r^2-mid^2)
  have he := lin_energy (c := c) hp hE
  have hB : 0 < b-min 0 c := sub_pos.mpr ((min_le_left 0 c).trans_lt hb)
  have hP := complete_square (p := p) (t := 2*q*y-(h+2*q*y^2)*r) hB
  have hD := complete_square (p := E-anchor) (t := -z) hd
  have ht := mul_le_mul_of_nonneg_left (Polya.gram_tangent hf1 (sub_nonneg.mpr hp) hgram y) hq.le
  unfold objective quartic
  change _ ≤ _ + _ / (4 * (b-min 0 c)) - _ + z^2/(4*d)
  dsimp only [c,z] at *
  linear_combination he + hP + hD + ht

/-- Radial antiderivative with the volume of the unit ball normalized to one. -/
theorem radial_monomial (n i : ℕ) (hn : 0 < n) (l r : ℝ) :
    (∫ x in l..r, (n : ℝ)*x^(n-1)*x^i) =
      (n : ℝ)/(n+i)*(r^(n+i)-l^(n+i)) := by
  simp_rw [mul_assoc, ← pow_add]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have h : n-1+i+1 = n+i := by omega
  rw [h]
  have hc : ((n-1+i : ℕ):ℝ)+1 = ((n+i:ℕ):ℝ) := by exact_mod_cast h
  push_cast at hc ⊢
  rw [hc]
  ring

private theorem energy_coarse {u p E : ℝ} (hE : E ≤ 1) :
    -u*E + max 0 u*(E-p^2) ≤ -min 0 u-max 0 u*p^2 := by
  by_cases hu : 0 ≤ u
  · rw [max_eq_right hu,min_eq_left hu]; linarith
  · rw [max_eq_left (le_of_not_ge hu),min_eq_right (le_of_not_ge hu)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hu) (sub_nonneg.mpr hE)]

private theorem interval_quadratic {k l r R : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hrR : r ≤ R) :
    min (k*l^2) (k*R^2) ≤ k*r^2 := by
  have hr := hl.trans hlr
  by_cases hk : 0 ≤ k
  · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlr _) hk)
  · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hr hrR _) (le_of_not_ge hk))

theorem coarse_majorant {A K U V b h d l r R p E t : ℝ}
    (hb : 0 < b) (hd : 0 ≤ d) (hp : p^2 ≤ E) (hE : E ≤ 1)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hrR : r ≤ R) :
    let ue := U+min (V*l^2) (V*R^2)+2*d*t
    let k := K-h^2/(4*(b+max 0 ue))
    objective A K U V b h d r p E + max 0 ue*(E-p^2) ≤
      max 0 (A+d*t^2-min 0 ue-min (k*l^2) (k*R^2)) := by
  dsimp only
  let ue := U+min (V*l^2) (V*R^2)+2*d*t
  have hu := energy_coarse (u := ue) (p := p) hE
  have hv := mul_le_mul_of_nonneg_right (interval_quadratic (k := V) hl hlr hrR) ((sq_nonneg p).trans hp)
  have hc := complete_square (p := p) (t := -h*r) (add_pos_of_pos_of_nonneg hb (le_max_left 0 ue))
  have hk := interval_quadratic (k := K-h^2/(4*(b+max 0 ue))) hl hlr hrR
  apply le_trans _ (le_max_right ..)
  unfold objective
  dsimp only [ue] at *
  linear_combination hu + hv + hc + hk + mul_nonneg hd (sq_nonneg (E-t))

theorem tail_product {f F H ue s e : ℝ} (hf : 0 ≤ f) (hh : F + ue*e ≤ H)
    (he : 0 ≤ e) (hue : 0 < ue) (hs : 0 < s) (hcap : f*s^2 ≤ e) :
    f*F ≤ H^2/(4*ue*s^2) := by
  rw [le_div_iff₀ (by positivity)]
  by_cases hF : 0 ≤ F
  · nlinarith [mul_le_mul_of_nonneg_right hcap (mul_nonneg (by positivity : 0 ≤ 4*ue) hF),
      mul_le_mul_of_nonneg_left hh (mul_nonneg (by positivity : 0 ≤ 4*ue) he),
      sq_nonneg (H-2*ue*e)]
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hf (le_of_not_ge hF)) (by positivity)).trans (sq_nonneg _)

theorem cutoff_majorant {A K U V b h d r p E : ℝ}
    (hb : 0 < b) (hd : 0 ≤ d) (hp : p^2 ≤ E) (hE : E ≤ 1) :
    objective A K U V b h d r p E ≤
    A-min 0 U-(K+min 0 V-h^2/(4*(b+max 0 U)))*r^2 := by
  have he := energy_coarse (u := U) (p := p) hE
  have hv : min 0 V ≤ V*E := by
    by_cases hV : 0 ≤ V
    · rw [min_eq_left hV]; exact mul_nonneg hV ((sq_nonneg _).trans hp)
    · rw [min_eq_right (le_of_not_ge hV)]; nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hV) (sub_nonneg.mpr hE)]
  have hc := complete_square (p := p) (t := -h*r) (add_pos_of_pos_of_nonneg hb (le_max_left 0 U))
  unfold objective
  linear_combination he + hc + mul_le_mul_of_nonneg_right hv (sq_nonneg r) +
    mul_nonneg hd (sq_nonneg E) + mul_nonneg (le_max_left 0 U) (sub_nonneg.mpr hp)

private theorem weighted_square_integral (n : ℕ) (hn : 0 < n) (l r a b c e : ℚ) :
    (∫ x in (l:ℝ)..(r:ℝ), (n:ℝ)*x^(n-1)*
      ((a:ℝ)+(b:ℝ)*x+(c:ℝ)*x^2+(e:ℝ)*x^4)^2) = (squareIntegral n l r a b c e : ℝ) := by
  let m := fun (i : ℕ) (x : ℝ) => (n:ℝ)*x^(n-1)*x^i
  have hm (i : ℕ) : (∫ x in (l:ℝ)..(r:ℝ), m i x) = (moment n i l r : ℝ) := by
    rw [radial_monomial n i hn]; unfold moment; push_cast; rfl
  have decomp (x : ℝ) : (n:ℝ)*x^(n-1)*
      ((a:ℝ)+(b:ℝ)*x+(c:ℝ)*x^2+(e:ℝ)*x^4)^2 =
      (a:ℝ)^2*m 0 x + (2*a*b:ℝ)*m 1 x + (2*a*c+b^2:ℝ)*m 2 x +
      (2*b*c:ℝ)*m 3 x + (c^2+2*a*e:ℝ)*m 4 x + (2*b*e:ℝ)*m 5 x +
      (2*c*e:ℝ)*m 6 x + (e:ℝ)^2*m 8 x := by dsimp [m]; ring
  simp_rw [decomp]
  simp (disch := (apply Continuous.intervalIntegrable; dsimp [m]; fun_prop)) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, hm]
  unfold squareIntegral
  push_cast
  ring

/-- The antiderivative evaluated in the rational checker equals the integral
of the pointwise polynomial bound in the real numbers. -/
theorem polynomial_integral_exact (z : Trial) (hn : 0 < z.n) (l r y q t : ℚ) :
    (∫ x in (l:ℝ)..(r:ℝ), (z.n:ℝ)*x^(z.n-1)*
      ((quartic z.A z.K z.U0 z.U2 z.b z.h z.d (((l+r)/2 : ℚ):ℝ) y q t x)^2/(4*q))) =
      (polynomialCost z l r y q t : ℝ) := by
  let mid := (l+r)/2
  let cg := q*y^2-(z.U0+z.U2*mid^2+2*z.d*t)
  let B0 := z.b-min 0 cg
  let v0 := 2*q*y
  let v1 := -(z.h+2*q*y^2)
  let e := z.U2^2/(4*z.d)
  let a := z.A+z.d*t^2+q+max 0 cg+v0^2/(4*B0)+t*z.U2*mid^2+e*mid^4
  let b := -2*q*y+v0*v1/(2*B0)
  let c := q*y^2-z.K+v1^2/(4*B0)-t*z.U2-2*e*mid^2
  have he (x : ℝ) : quartic z.A z.K z.U0 z.U2 z.b z.h z.d (mid:ℝ) y q t x =
      (a:ℝ)+(b:ℝ)*x+(c:ℝ)*x^2+(e:ℝ)*x^4 := by
    unfold quartic
    dsimp only [a,b,c,e,v0,v1,B0,cg]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  change _ = ((squareIntegral z.n l r a b c e / (4*q) : ℚ):ℝ)
  conv_lhs =>
    enter [1,x]
    rw [he x, ← mul_div_assoc]
  rw [intervalIntegral.integral_div,weighted_square_integral z.n hn]
  push_cast
  rfl

end Polya.R1
