import AmbidextrousSofa.OrderedIntegral

namespace AmbidextrousSofa
open Set MeasureTheory intervalIntegral

noncomputable def hingeMean (l r a : ℝ) : ℝ :=
  (∫ x in l..r, max 0 (x-a))/(r-l)

private theorem hingeSegment (a x y : ℝ) :
    (∫ u in x..y, u-a) = (y^2-x^2)/2-a*(y-x) := by
  have he : (∫ u in x..y, u-a) = (∫ u in x..y, u)-(∫ _ in x..y, a) :=
    intervalIntegral.integral_sub ((by fun_prop : Continuous (fun u : ℝ => u)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
  rw [he,integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem hingeMean_exact {l r : ℝ} (hlr : l < r) (a : ℝ) :
    hingeMean l r a = if a ≤ l then (l+r)/2-a else if r ≤ a then 0 else (r-a)^2/(2*(r-l)) := by
  unfold hingeMean
  have hrl : r-l ≠ 0 := (sub_pos.mpr hlr).ne'
  have hc : Continuous (fun x : ℝ => max 0 (x-a)) := by fun_prop
  by_cases h : a ≤ l
  · rw [ite_eq_left h]
    have he : (∫ x in l..r, max 0 (x-a)) = ∫ x in l..r, x-a :=
      integral_congr_Ioo_of_le hlr.le (fun _ hx => max_eq_right (sub_nonneg.mpr (h.trans hx.1.le)))
    rw [he,hingeSegment]
    field_simp [hrl]
    ring
  · rw [ite_eq_right h]
    by_cases h' : r ≤ a
    · rw [ite_eq_left h']
      have he : (∫ x in l..r, max 0 (x-a)) = ∫ _ in l..r, (0:ℝ) :=
        integral_congr_Ioo_of_le hlr.le (fun _ hx => max_eq_left (sub_nonpos.mpr (hx.2.le.trans h')))
      simp [he]
    · rw [ite_eq_right h',← integral_add_adjacent_intervals (hc.intervalIntegrable l a) (hc.intervalIntegrable a r)]
      have he : (∫ x in l..a, max 0 (x-a)) = ∫ _ in l..a, (0:ℝ) :=
        integral_congr_Ioo_of_le (le_of_not_ge h) (fun _ hx => max_eq_left (sub_nonpos.mpr hx.2.le))
      have he' : (∫ x in a..r, max 0 (x-a)) = ∫ x in a..r, x-a :=
        integral_congr_Ioo_of_le (le_of_not_ge h') (fun _ hx => max_eq_right (sub_nonneg.mpr hx.1.le))
      rw [he,he',hingeSegment]
      simp only [intervalIntegral.integral_zero,zero_add]
      field_simp [hrl]
      ring

theorem hingeMean_convex {l r : ℝ} (hlr : l < r) (a b u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) :
    hingeMean l r (u*a+v*b) ≤ u*hingeMean l r a+v*hingeMean l r b := by
  let f := fun (y x : ℝ) => max 0 (x-y)
  have hc (y) : Continuous (f y) := by dsimp [f]; fun_prop
  have hc' : Continuous (fun x => u*f a x+v*f b x) := by fun_prop
  have point (x) : f (u*a+v*b) x ≤ u*f a x+v*f b x := by
    apply max_le
    · exact add_nonneg (mul_nonneg hu (le_max_left ..)) (mul_nonneg hv (le_max_left ..))
    · have h₁ := mul_le_mul_of_nonneg_left (le_max_right 0 (x-a)) hu
      have h₂ := mul_le_mul_of_nonneg_left (le_max_right 0 (x-b)) hv
      dsimp only [f]
      nlinarith only [h₁,h₂,congrArg (fun z : ℝ => z*x) hs]
  have hi := intervalIntegral.integral_mono_on (μ := volume) hlr.le ((hc _).intervalIntegrable l r)
    (hc'.intervalIntegrable l r) (fun x _ => point x)
  have hadd : (∫ x in l..r, u*f a x+v*f b x) =
      (∫ x in l..r, u*f a x)+(∫ x in l..r, v*f b x) :=
    intervalIntegral.integral_add (f := fun x => u*f a x) (g := fun x => v*f b x)
      ((continuous_const.mul (hc a)).intervalIntegrable l r) ((continuous_const.mul (hc b)).intervalIntegrable l r)
  rw [hadd,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
  change _/(r-l) ≤ u*((∫ x in l..r, f a x)/(r-l))+v*((∫ x in l..r, f b x)/(r-l))
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hi (sub_nonneg.mpr hlr.le)

theorem hingeMean_secant {l r A B a : ℝ} (hlr : l < r) (hAB : A < B) (ha : a ∈ Icc A B) :
    hingeMean l r a ≤ hingeMean l r A+
      (hingeMean l r B-hingeMean l r A)/(B-A)*(a-A) := by
  let u := (B-a)/(B-A)
  let v := (a-A)/(B-A)
  have h₀ : 0 < B-A := sub_pos.mpr hAB
  have sum : u+v=1 := by dsimp [u,v]; field_simp; ring
  have pos : u*A+v*B=a := by dsimp [u,v]; field_simp; ring
  have hi := hingeMean_convex hlr A B u v (div_nonneg (sub_nonneg.mpr ha.2) h₀.le)
    (div_nonneg (sub_nonneg.mpr ha.1) h₀.le) sum
  rw [pos] at hi
  apply hi.trans_eq
  dsimp [u,v]
  field_simp
  ring

end AmbidextrousSofa
