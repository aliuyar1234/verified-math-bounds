import DiffBases.ContinuousFourier
import Mathlib.Analysis.Real.Pi.Bounds

namespace DiffBases

open Real MeasureTheory

noncomputable def trialFrequency : ℝ := 4493409457909/1000000000000

theorem trialFrequency_pos : 0 < trialFrequency := by norm_num [trialFrequency]

theorem trialPeriod :
    1398311319284/1000000000000 < 2*π/trialFrequency ∧
    2*π/trialFrequency < 1398311319288/1000000000000 := by
  constructor
  · apply (lt_div_iff₀ trialFrequency_pos).mpr
    unfold trialFrequency; linarith [pi_gt_d20]
  · apply (div_lt_iff₀ trialFrequency_pos).mpr
    unfold trialFrequency; linarith [pi_lt_d20]

private theorem double_bound {x c : ℝ} (hc : 0 ≤ c) (h : c ≤ cos x) :
    2*c^2-1 ≤ cos (2*x) := by
  rw [cos_two_mul]
  nlinarith [sq_nonneg (cos x-c), mul_nonneg hc (sub_nonneg.mpr h)]

/-- This particular rational frequency suffices. -/
theorem trial_sinc_upper : sin trialFrequency / trialFrequency ≤
    -217233628210721657/1000000000000000000 := by
  let z := 3*π/2-trialFrequency
  have hz : 0 ≤ z := by dsimp [z,trialFrequency]; linarith [pi_gt_d20]
  have hzu : z ≤ (21897952247569/100000000000000 : ℝ) := by dsimp [z,trialFrequency]; linarith [pi_lt_d20]
  have hz2 := mul_self_le_mul_self hz hzu
  have h0 : (9999999999986044122120458277/10000000000000000000000000000 : ℝ) ≤ cos (z/131072) := by
    nlinarith [one_sub_sq_div_two_le_cos (x:=z/131072)]
  have h1 : (9999999999944176488481872061/10000000000000000000000000000 : ℝ) ≤ cos (z/65536) := by
    have h := double_bound (by norm_num) h0
    rw [show 2*(z/131072) = z/65536 by ring] at h
    linarith
  have h2 : (1249999999972088244241013937/1250000000000000000000000000 : ℝ) ≤ cos (z/32768) := by
    have h := double_bound (by norm_num) h1
    rw [show 2*(z/65536) = z/32768 by ring] at h
    linarith
  have h3 : (999999999910682381572241803/1000000000000000000000000000 : ℝ) ≤ cos (z/16384) := by
    have h := double_bound (by norm_num) h2
    rw [show 2*(z/32768) = z/16384 by ring] at h
    linarith
  have h4 : (9999999996427295263049224859/10000000000000000000000000000 : ℝ) ≤ cos (z/8192) := by
    have h := double_bound (by norm_num) h3
    rw [show 2*(z/16384) = z/8192 by ring] at h
    linarith
  have h5 : (9999999985709181054749743263/10000000000000000000000000000 : ℝ) ≤ cos (z/4096) := by
    have h := double_bound (by norm_num) h4
    rw [show 2*(z/8192) = z/4096 by ring] at h
    linarith
  have h6 : (9999999942836724259844474277/10000000000000000000000000000 : ℝ) ≤ cos (z/2048) := by
    have h := double_bound (by norm_num) h5
    rw [show 2*(z/4096) = z/2048 by ring] at h
    linarith
  have h7 : (9999999771346897692905915777/10000000000000000000000000000 : ℝ) ≤ cos (z/1024) := by
    have h := double_bound (by norm_num) h6
    rw [show 2*(z/2048) = z/1024 by ring] at h
    linarith
  have h8 : (9999999085387601228071902039/10000000000000000000000000000 : ℝ) ≤ cos (z/512) := by
    have h := double_bound (by norm_num) h7
    rw [show 2*(z/1024) = z/512 by ring] at h
    linarith
  have h9 : (1249999542693821526931950703/1250000000000000000000000000 : ℝ) ≤ cos (z/256) := by
    have h := double_bound (by norm_num) h8
    rw [show 2*(z/512) = z/256 by ring] at h
    linarith
  have h10 : (2499996341551241428066388477/2500000000000000000000000000 : ℝ) ≤ cos (z/128) := by
    have h := double_bound (by norm_num) h9
    rw [show 2*(z/256) = z/128 by ring] at h
    linarith
  have h11 : (4999970732431346220241662251/5000000000000000000000000000 : ℝ) ≤ cos (z/64) := by
    have h := double_bound (by norm_num) h10
    rw [show 2*(z/128) = z/64 by ring] at h
    linarith
  have h12 : (2499941465034010555464066801/2500000000000000000000000000 : ℝ) ≤ cos (z/32) := by
    have h := double_bound (by norm_num) h11
    rw [show 2*(z/64) = z/32 by ring] at h
    linarith
  have h13 : (4999531725754232033129220071/5000000000000000000000000000 : ℝ) ≤ cos (z/16) := by
    have h := double_bound (by norm_num) h12
    rw [show 2*(z/32) = z/16 by ring] at h
    linarith
  have h14 : (4998126990729235832340175799/5000000000000000000000000000 : ℝ) ≤ cos (z/8) := by
    have h := double_bound (by norm_num) h13
    rw [show 2*(z/16) = z/8 by ring] at h
    linarith
  have h15 : (1997003746472973870707340791/2000000000000000000000000000 : ℝ) ≤ cos (z/4) := by
    have h := double_bound (by norm_num) h14
    rw [show 2*(z/8) = z/4 by ring] at h
    linarith
  have h16 : (1988023963427093699349062741/2000000000000000000000000000 : ℝ) ≤ cos (z/2) := by
    have h := double_bound (by norm_num) h15
    rw [show 2*(z/4) = z/2 by ring] at h
    linarith
  have h17 : (9761196395801851933434587447/10000000000000000000000000000 : ℝ) ≤ cos (z/1) := by
    have h := double_bound (by norm_num) h16
    rw [show 2*(z/2) = z/1 by ring] at h
    linarith
  have hh : sin trialFrequency = -cos z := by
    rw [show trialFrequency = π+π/2-z by dsimp [z]; ring,
      sin_sub,sin_add,cos_add]
    simp
  rw [div_one] at h17
  rw [hh]
  apply (div_le_iff₀ trialFrequency_pos).mpr
  unfold trialFrequency
  linarith

theorem line_fourier_budget {f : ℝ → ℝ} (hf : Integrable f) (hi : ∫ x, f x = 1) :
    (∫ x, f x*cos (trialFrequency*x))^2 + (∫ x, f x*sin (trialFrequency*x))^2 +
      (∫ t, (1-cos (trialFrequency*t))*excess f (4000000/9737931) t)
      ≤ 795527230409/125000000000000000 := by
  rw [fourier_budget hf hi _ trialFrequency_pos]
  linarith [trial_sinc_upper]

theorem diameter_fourier_budget {f : ℝ → ℝ} (hf : Integrable f) (hi : ∫ x, f x = 1) :
    (∫ x, f x*cos (trialFrequency*x))^2 + (∫ x, f x*sin (trialFrequency*x))^2 +
      (∫ t, (1-cos (trialFrequency*t))*excess f (10000/24347) t)
      ≤ 11949294500179/125000000000000000 := by
  rw [fourier_budget hf hi _ trialFrequency_pos]
  linarith [trial_sinc_upper]

end DiffBases
