import Polya.RadialIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Polya
open Set Filter Topology MeasureTheory

def novemberJ (n : ℕ) (a b t : ℝ) :=
  ∫ r in Ioi (0:ℝ), (n:ℝ)*r^(n-1)*radialValue a b r t

theorem radial_cutoff {a b t r : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (ht : |t| ≤ 1) (hr : a+4 ≤ r) :
    radialValue a b r t = 0 := by
  have hr0 : 0 < r := by linarith
  have hr1 : r ≠ 1 := by linarith
  obtain ⟨p,hp,eq,hm⟩ := envelope_attains a b r t hr0 hr1
  apply le_antisymm _ (by simpa [oldScore,perturbSlope,occupationOne] using hm 1 (by constructor <;> norm_num))
  have hP : |p| ≤ 1 := abs_le.mpr hp
  have hs : |p-r| ≤ 1+r := by have h := abs_sub p r; rw [abs_of_pos hr0] at h; linarith
  have hlin : t*p*(p-r) ≤ 1+r := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    simpa using mul_le_mul (mul_le_mul ht hP (abs_nonneg _) zero_le_one) hs (abs_nonneg _) (by norm_num)
  have hcap : 0 ≤ occupationOne r p := by
    unfold occupationOne
    apply div_nonneg
    · nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (by linarith [hp.1] : 0 ≤ p+1)]
    · nlinarith [sq_nonneg (r-1),mul_nonneg hr0.le (sub_nonneg.mpr hp.2)]
  have he : a-r^2-b*p^2 + t*p*(p-r) ≤ 0 := by
    nlinarith [mul_nonneg hb (sq_nonneg p),mul_nonneg (by linarith : 0 ≤ r-3) hr0.le]
  rw [eq]; unfold oldScore perturbSlope
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos hcap he]

theorem novemberJ_eq_truncated {n : ℕ} {a b t L : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (ht : |t| ≤ 1) (hL : a+4 ≤ L) : novemberJ n a b t = truncatedJ n a b L t := by
  unfold novemberJ truncatedJ
  calc
    _ = ∫ r in Ioo (0:ℝ) L, (n:ℝ)*r^(n-1)*radialValue a b r t := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ hx => hx.1)
      intro x hx
      have hh : L ≤ x := le_of_not_gt fun h => hx.2 ⟨hx.1,h⟩
      rw [radial_cutoff ha hb ht (hL.trans hh),mul_zero]
    _ = _ := by
      apply setIntegral_congr_set
      filter_upwards [Measure.ae_ne volume (1:ℝ)] with x hx
      simp [regularInterval,hx]

/-- Every unperturbed trial at a>1 improves in a positive signed direction. -/
theorem november_trial_improves {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    (∃ d < 0, HasDerivWithinAt (novemberJ n a b) d (Ioi 0) 0) ∧
    ∃ t, 0 < t ∧ t < b ∧ novemberJ n a b t < novemberJ n a b 0 := by
  let L := a+4
  have hL : 1 < L := by dsimp [L]; linarith
  obtain ⟨d,hneg,hder⟩ := integral_right_derivative_neg hn ha hb hL
  have h0 := novemberJ_eq_truncated (n := n) ha.le hb.le (by norm_num : |(0:ℝ)| ≤ 1) (le_rfl : a+4 ≤ L)
  have hnear : novemberJ n a b =ᶠ[𝓝[>] 0] truncatedJ n a b L := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))]
      with t (ht : 0 < t) (ht1 : t < 1)
    exact novemberJ_eq_truncated ha.le hb.le ((abs_of_pos ht).symm ▸ ht1.le) le_rfl
  have deriv := hder.congr_of_eventuallyEq hnear h0
  refine ⟨⟨d,hneg,deriv⟩,?_⟩
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp deriv
  have ev := hlim.eventually (Iio_mem_nhds hneg)
  have ev' : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t ∧ t<b ∧ novemberJ n a b t < novemberJ n a b 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb),ev]
      with t (ht : 0<t) (htb : t<b) (e : slope _ 0 t < 0)
    rw [slope_def_field,sub_zero,div_neg_iff] at e
    exact ⟨ht,htb,by rcases e with h|h <;> linarith [h.1,h.2]⟩
  exact ev'.exists

end Polya
