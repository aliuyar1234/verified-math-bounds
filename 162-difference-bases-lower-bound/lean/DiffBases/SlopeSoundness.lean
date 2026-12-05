import DiffBases.CosineBounds
import DiffBases.InputSoundness
import DiffBases.Harmonics
import DiffBases.Window

open Real

namespace DiffBases.Certificate

private def fixed (a : ℤ) : ℚ := (a:ℚ)/100000000000000
private def fourth : ℚ := 54397636766405095/100000000000000
private def sixth : ℚ := 497060593217426554/100000000000000
private def curve : ℚ := 3509148623108410/100000000000000

private theorem fixed_cast (a : ℤ) : (fixed a : ℝ) = decode a := by
  simp [fixed,decode,unit]

noncomputable def quinticKernel (z : ℝ) : ℝ := Poly.cosineSum (trialFrequency*z) 0 quintic / 125000

private theorem quintic_quadratic (z : ℝ) : 1 - (curve:ℝ)*z^2 ≤ quinticKernel z := by
  let t := trialFrequency*z
  have H (j : ℕ) := one_sub_sq_div_two_le_cos (x:=(j:ℝ)*t)
  simp only [quinticKernel,quintic,Poly.cosineSum,Nat.cast_ofNat,Nat.reduceAdd,Int.cast_ofNat,
    Nat.cast_zero,zero_mul,cos_zero,mul_one,add_zero] 
  dsimp [t,trialFrequency] at H ⊢
  have h1 := H 1
  have h2 := H 2
  have h3 := H 3
  have h4 := H 4
  have h5 := H 5
  norm_num [curve] at h1 h2 h3 h4 h5 ⊢
  linarith only [h1,h2,h3,h4,h5,sq_nonneg z]

private theorem quintic_sextic (z : ℝ) :
    1 - (curve:ℝ)*z^2 + (fourth:ℝ)*z^4 - (sixth:ℝ)*z^6 ≤ quinticKernel z := by
  let t := trialFrequency*z
  have H (j : ℕ) := Trig.cos_lower_six ((j:ℝ)*t)
  simp only [quinticKernel,quintic,Poly.cosineSum,Nat.cast_ofNat,Nat.reduceAdd,Int.cast_ofNat,
    Nat.cast_zero,zero_mul,cos_zero,mul_one,add_zero]
  dsimp [t,trialFrequency] at H ⊢
  have h1 := H 1
  have h2 := H 2
  have h3 := H 3
  have h4 := H 4
  have h5 := H 5
  norm_num [curve,fourth,sixth] at h1 h2 h3 h4 h5 ⊢
  linarith only [h1,h2,h3,h4,h5,sq_nonneg z,show 0 ≤ z^4 by positivity,show 0 ≤ z^6 by positivity]

private def slopeCheck (i : Inputs) (s : Slope) : Bool :=
  let r := fixed i.radius
  let R := 2*fixed s.radius
  let u := fixed i.upper
  let g := fixed s.value*curve/(2*u)
  let c := fourth-sixth*R^2
  decide (0 < r ∧ 0 < R ∧ 0 < u ∧ i.curvature = 3509148623108410 ∧ i.upper < s.value ∧
    0 ≤ c ∧ c*R^4 ≤ 1 ∧ (g+curve)*r^2 ≤ 1 ∧ (g+curve-c*R^2)*R^2 ≤ 1)

set_option maxHeartbeats 0 in
private theorem line_checks : (lineBranches.all fun b ↦ b.1.slopes.all (slopeCheck b.1)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem diameter_checks : (diameterBranches.all fun b ↦ b.1.slopes.all (slopeCheck b.1)) = true := by
  decide +kernel

/-- The stored coefficient is the affine slope. The pointwise quadratic gap is
obtained by multiplying by the curvature and dividing by twice the upper cap. -/
def SlopeValid (i : Inputs) (s : Slope) : Prop :=
  i.upper < s.value ∧ ∀ z : ℝ, |z| ≤ 2*decode s.radius →
    (decode s.value*decode i.curvature/(2*decode i.upper))*z^2 ≤ quinticKernel z - window (decode i.radius) z

private theorem slope_sound (i : Inputs) (s : Slope) (h : slopeCheck i s = true) : SlopeValid i s := by
  simp only [slopeCheck,decide_eq_true_eq] at h
  obtain ⟨hr,hR,_,hk,hval,hc,h4,hinner,houter⟩ := h
  let r := decode i.radius
  let R := 2*decode s.radius
  let g := decode s.value*(curve:ℝ)/(2*decode i.upper)
  let c := (fourth:ℝ)-(sixth:ℝ)*R^2
  have lift (a b : ℚ) (hh : a ≤ b) : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast hh
  have hr' : 0 < r := by simpa [r, ← fixed_cast] using (show (0:ℝ) < (fixed i.radius:ℝ) by exact_mod_cast hr)
  have hc' : 0 ≤ c := by simpa [c,R,← fixed_cast] using lift _ _ hc
  have h4' : c*R^4 ≤ 1 := by simpa [c,R,← fixed_cast] using lift _ _ h4
  have hinner' : (g+curve)*r^2 ≤ 1 := by simpa [g,r,← fixed_cast] using lift _ _ hinner
  have houter' : (g+curve-c*R^2)*R^2 ≤ 1 := by simpa [g,c,R,← fixed_cast] using lift _ _ houter
  have hcurve : decode i.curvature = (curve:ℝ) := by rw [hk]; norm_num [decode,unit,curve]
  refine ⟨hval,?_⟩
  intro z hz
  rw [hcurve]
  change g*z^2 ≤ quinticKernel z - max 0 (1-z^2/r^2)
  have hs : z^2 ≤ R^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hz 2
  have htop : g*z^2 ≤ quinticKernel z := by
    have hcs : c*R^2*z^2 ≤ 1 := (mul_le_mul_of_nonneg_left hs (mul_nonneg hc' (sq_nonneg _))).trans
      (by convert h4' using 1; ring)
    have hquad : (g+curve)*z^2 ≤ 1+c*z^4 := by
      have hh := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hcs)
      have hh' := mul_le_mul_of_nonneg_right houter' (sq_nonneg z)
      have hRpos : 0 < R := by
        simpa [R,← fixed_cast] using (show (0:ℝ) < ↑(2*fixed s.radius) by exact_mod_cast hR)
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hRpos)).mp
      nlinarith
    have he := mul_nonneg (show 0 ≤ (sixth:ℝ)*z^4 by exact mul_nonneg (by norm_num [sixth]) (by positivity)) (sub_nonneg.mpr hs)
    dsimp [c] at hquad
    nlinarith [quintic_sextic z]
  have hlin : g*z^2 ≤ quinticKernel z - (1-z^2/r^2) := by
    have hh := (le_div_iff₀ (sq_pos_of_pos hr')).mpr hinner'
    have hprod := mul_le_mul_of_nonneg_right hh (sq_nonneg z)
    rw [one_div_mul_eq_div] at hprod
    linarith [quintic_quadratic z]
  rcases le_total (1-z^2/r^2) 0 with hz' | hz'
  · simpa [max_eq_left hz'] using htop
  · simpa [max_eq_right hz'] using hlin

theorem line_slope_sound (j : Fin 50) (s : Slope) (hs : s ∈ (lineEntry j).1.slopes) :
    SlopeValid (lineEntry j).1 s := by
  have h := List.all_eq_true.mp line_checks _ (List.getElem_mem (l:=lineBranches) (n:=j.val) (line_metadata.1.symm ▸ j.isLt))
  exact slope_sound _ _ (List.all_eq_true.mp h s hs)

theorem diameter_slope_sound (j : Fin 50) (s : Slope) (hs : s ∈ (diameterEntry j).1.slopes) :
    SlopeValid (diameterEntry j).1 s := by
  have h := List.all_eq_true.mp diameter_checks _ (List.getElem_mem (l:=diameterBranches) (n:=j.val) (diameter_metadata.1.symm ▸ j.isLt))
  exact slope_sound _ _ (List.all_eq_true.mp h s hs)

end DiffBases.Certificate
