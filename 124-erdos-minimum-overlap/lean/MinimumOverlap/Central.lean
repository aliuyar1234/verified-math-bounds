import MinimumOverlap.BindingMixture
import MinimumOverlap.Deficit
import MinimumOverlap.Conclusion

open MeasureTheory ProbabilityTheory
namespace MinimumOverlap.Certificate.Binding
noncomputable section

abbrev C := MinimumOverlap.Certificate.R2.constants
abbrev target : ℝ := (C.target:ℝ)

def gain (f : ℝ → ℝ) : ℝ := (C.varianceCap:ℝ) - variance (gridMoment 500 (1/250) f) phaseMeasure -
  C.bessel*(∫ u, wrappedEnergy f 500 (1/250) u ∂phaseMeasure)

/-- The measured physical mixture under a cap at the target is strictly below
the expression supplied by the strengthened first source matrix. -/
theorem central_gap {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Set.Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1) (cap : ∀ t, correlation f t ≤ target) :
    mixture f - 250*(theta:ℝ)/denominator * centerLag f < (C.base:ℝ) + C.alpha*gain f/4 +
      C.spin*(500-1/3-1000*centerLag f) := by
  let d : ℝ := 1/250
  let s := centerLag f
  let z := deficit f 500 d
  let x := s / target
  have ht : 0 < target := by exact_mod_cast (show 0<C.target by decide +kernel)
  have hd : 0<d := by norm_num [d]
  have hn : (500:ℝ)*d=2 := by norm_num [d]
  have S := smoothed_caps hf hs hb cap (n := 500) hd hn
  have s0 : smoothLag (evenLag f) d 0 = smoothLag (correlation f) d 0 := by
    rw [smooth_even_profile hf hb cap,neg_zero]; ring
  have sdef : s = smoothLag (evenLag f) d 0 := rfl
  have hunit : 0 ≤ x ∧ x ≤ 1 := by
    dsimp [x]; rw [sdef,s0]; exact ⟨div_nonneg (S.1 0).1 ht.le,(div_le_one ht).mpr (S.1 0).2⟩
  have hxt : x*target = s := div_mul_cancel₀ _ ht.ne'
  have Z := deficit_interval hf hs hb hm (n := 500) (by decide) hd hn cap
  have hLo : 2*x*target ≤ z := by change 2*s ≤ z ∧ _ at Z; rw [mul_assoc,hxt]; exact Z.1
  have hHi : z ≤ 2*x*target+1/750 := by
    have H := Z.2; norm_num only [Nat.cast_ofNat,Nat.reduceMul] at H; change z ≤ _ at H
    rw [mul_assoc,hxt]; dsimp [s,centerLag,d] at *; linarith
  obtain ⟨z0,z1⟩ := deficit_unit hf hs hb (n := 500) (by decide) hd hn
  have evar := gridMoment_variance hf hs hb hm (n := 500) (by decide) hd hn
  change variance (gridMoment 500 d f) phaseMeasure ≤ z^2/(3*(500:ℝ)^2) at evar
  have zEq : (∫ u, wrappedEnergy f 500 d u ∂phaseMeasure) = 500*(1-z) := by dsimp [z,deficit]; ring
  have bound : (C.varianceCap:ℝ)-500*C.bessel+500*C.bessel*z-z*z/750000 ≤ gain f := by
    unfold gain; change _ ≤ (C.varianceCap:ℝ)-variance (gridMoment 500 d f) phaseMeasure - C.bessel*(∫ u, wrappedEnergy f 500 d u ∂phaseMeasure)
    rw [zEq]; linarith
  have v0 : (500:ℝ)*C.bessel ≤ C.varianceCap := by exact_mod_cast (show 500*C.bessel ≤ C.varianceCap by decide +kernel)
  have b0 : (1:ℝ)/750000 ≤ 500*C.bessel := by
    have h : (((1:ℚ)/750000:ℚ):ℝ) ≤ ((500*C.bessel:ℚ):ℝ) := by exact_mod_cast (show (1:ℚ)/750000 ≤ 500*C.bessel by decide +kernel)
    push_cast at h; exact h
  have g0 : 0 ≤ gain f := by
    change 0 ≤ z at z0; change z ≤ 1 at z1
    nlinarith only [bound,v0,mul_le_mul_of_nonneg_right b0 z0,mul_nonneg z0 (sub_nonneg.mpr z1)]
  obtain ⟨r,hr,l,u,H⟩ := MinimumOverlap.Certificate.R2.central_positive hunit.1 hunit.2 hLo hHi g0 bound
  have width : (24:ℝ)*(1/6000) = d := by norm_num [d]
  have upper := physical_price hf hs hb hm ht (show (0:ℝ)≤1/6000 by norm_num) cap r hr
    (by simpa only [width,x,s,sdef,centerLag,d] using l) (by simpa only [width,x,s,sdef,centerLag,d] using u)
  have lower := mixture_upper hf hs hb cap
  change 0 < (C.base:ℝ)+C.alpha*gain f/4+C.spin*(500-1/3-1000*x*target)-target*r.bound at H
  rw [mul_assoc 1000,hxt] at H
  linarith only [lower,upper,H]

end
end MinimumOverlap.Certificate.Binding
