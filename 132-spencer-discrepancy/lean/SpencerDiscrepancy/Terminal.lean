import SpencerDiscrepancy.Conjugate
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Continuum price checks by a tangent of the entropy and a chord of the regularizer. -/

namespace SpencerDiscrepancy.Terminal

open Set Profile

noncomputable section

def line (offset s c lam m H x : ℝ) : ℝ := offset*x + ((s*c+H-1)*x+m)/lam

theorem entropy_tangent {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    Real.log (1/x) ≤ Real.log (1/m) - 1 + m/x := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hm hx)
  rw [Real.log_div hm.ne' hx.ne'] at hh
  simp only [one_div,Real.log_inv]
  linarith

theorem interpolate {p : Profile.Data} (hp : Valid p) {d a b x : ℝ}
    (hd : 0 < d) (ha : 0 ≤ a) (hab : a < b) (hx : x ∈ Icc a b)
    (offset s c lam m H : ℝ)
    (hl : line offset s c lam m H a ≤ regularizer p (d*a)/Real.sqrt d)
    (hr : line offset s c lam m H b ≤ regularizer p (d*b)/Real.sqrt d) :
    line offset s c lam m H x ≤ regularizer p (d*x)/Real.sqrt d := by
  let t := (x-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hab)).mpr (by linarith [hx.2]))
  have he : t*(b-a)=x-a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  have he' : (1-t)*(d*a)+t*(d*b)=d*x := by linear_combination d*he
  have hconc := (concave hp).concaveOn.2
    (show d*a ∈ Ici 0 from mul_nonneg hd.le ha)
    (show d*b ∈ Ici 0 from mul_nonneg hd.le (ha.trans hab.le)) ht' ht (by ring)
  simp only [smul_eq_mul,he'] at hconc
  calc _ = (1-t)*line offset s c lam m H a + t*line offset s c lam m H b := by
           unfold line
           linear_combination -(offset + (s*c+H-1)/lam)*he
       _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hl ht') (mul_le_mul_of_nonneg_left hr ht)
       _ = ((1-t)*regularizer p (d*a) + t*regularizer p (d*b))/Real.sqrt d := by ring
       _ ≤ _ := div_le_div_of_nonneg_right hconc (Real.sqrt_nonneg d)

def price (p : Profile.Data) (d offset s c lam x : ℝ) : Prop :=
  offset + (s*c+Real.log (1/x))/lam ≤ regularizer p (d*x)/(Real.sqrt d*x)

theorem interval {p : Profile.Data} (hp : Valid p) {d a b x offset s c lam m H : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hab : a < b) (hx : x ∈ Icc a b) (hm : 0 < m) (hlam : 0 < lam)
    (hH : Real.log (1/m) ≤ H) (hl : line offset s c lam m H a ≤ regularizer p (d*a)/Real.sqrt d)
    (hr : line offset s c lam m H b ≤ regularizer p (d*b)/Real.sqrt d) :
    price p d offset s c lam x := by
  have hpos := ha.trans_le hx.1
  have hline := interpolate hp hd ha.le hab hx offset s c lam m H hl hr
  have hnorm := entropy_tangent hpos hm
  have hlog : Real.log (1/x)*x ≤ (H-1)*x+m := by
    have hh := mul_le_mul_of_nonneg_right (hnorm.trans (by linarith only [hH] :
      Real.log (1/m)-1+m/x ≤ H-1+m/x)) hpos.le
    rw [add_mul,div_mul_cancel₀ _ hpos.ne'] at hh
    exact hh
  unfold price
  rw [← div_div,le_div_iff₀ hpos]
  apply le_trans _ hline
  unfold line
  calc _ = offset*x + (s*c*x+Real.log (1/x)*x)/lam := by ring
       _ ≤ _ := by
         apply add_le_add le_rfl (div_le_div_of_nonneg_right _ hlam.le)
         linarith

theorem log_price {p : Profile.Data} (hp : Valid p) {d x : ℝ}
    (hd : 0 < d) (hx : 0 < x) (hprefix : d*x ≤ a p) :
    regularizer p (d*x)/(Real.sqrt d*x) =
      Real.sqrt d * (p.T + 2/V p + Real.log (a p/(d*x))/V p) := by
  rw [regularizer,ite_eq_left hprefix,logValue]
  have hs := Real.sqrt_pos.mpr hd
  rw [div_eq_iff (mul_pos hs hx).ne']
  linear_combination -(x*(p.T+2/V p+Real.log (a p/(d*x))/V p))*(Real.sq_sqrt hd.le)

theorem below_tiny {p : Profile.Data} (hp : Valid p) {d offset s c lam t x : ℝ}
    (hd : 0 < d) (hx : 0 < x) (hxt : x ≤ t) (hprefix : d*t ≤ a p)
    (hs : 1/lam ≤ Real.sqrt d/V p) (hbase : price p d offset s c lam t) :
    price p d offset s c lam x := by
  have ht := hx.trans_le hxt
  have hpx := (mul_le_mul_of_nonneg_left hxt hd.le).trans hprefix
  unfold price at *
  rw [log_price hp hd ht hprefix] at hbase
  rw [log_price hp hd hx hpx]
  have ha := hp.prefix_pos.ne'
  have hdiff : 0 ≤ Real.log t - Real.log x := sub_nonneg.mpr (Real.log_le_log hx hxt)
  simp only [one_div, Real.log_inv,Real.log_div ha (mul_pos hd hx).ne',
    Real.log_div ha (mul_pos hd ht).ne',Real.log_mul hd.ne' hx.ne',Real.log_mul hd.ne' ht.ne'] at *
  have hterm := mul_le_mul_of_nonneg_right hs hdiff
  linear_combination hbase + hterm

theorem lower_of_value {p : Profile.Data} {d x L R : ℝ} (hd : 0 < d) (hx : 0 < x)
    (hL : 0 ≤ L) (hR : Real.sqrt d ≤ R) (hval : L*R*x ≤ regularizer p (d*x)) :
    L ≤ regularizer p (d*x)/(Real.sqrt d*x) := by
  apply (le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hd) hx)).mpr
  calc L*(Real.sqrt d*x) = L*Real.sqrt d*x := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hL) hx.le).trans hval

theorem lower_of_log {p : Profile.Data} (hp : Valid p) {d x R l : ℝ} (hd : 0 < d) (hx : 0 < x)
    (hprefix : d*x ≤ a p) (hR : 0 ≤ R) (hR' : R ≤ Real.sqrt d)
    (hl : l ≤ Real.log (a p/(d*x))) (hpos : 0 ≤ p.T+2/V p+l/V p) :
    R*(p.T+2/V p+l/V p) ≤ regularizer p (d*x)/(Real.sqrt d*x) := by
  rw [log_price hp hd hx hprefix]
  apply mul_le_mul hR' _ hpos (Real.sqrt_nonneg d)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hl hp.cap_pos.le)

theorem line_of_price_lower {p : Profile.Data} {d x L t : ℝ} (hx : 0 < x)
    (h : L ≤ regularizer p (d*x)/(Real.sqrt d*x)) (ht : t ≤ x*L) :
    t ≤ regularizer p (d*x)/Real.sqrt d := by
  rw [← div_div,le_div_iff₀ hx] at h
  exact ht.trans (by rwa [mul_comm])

theorem lower_of_tail {p : Profile.Data} (hp : Valid p) {d x R r L : ℝ}
    (hd : 0 < d) (hx : 0 < x) (hU : U p < d*x) (hL : 0 ≤ L)
    (hR : Real.sqrt d ≤ R) (hr : r ≤ Real.sqrt (U p*(d*x)))
    (hn : L*R*x ≤ 2*lastSlope p*r-budget p) :
    L ≤ regularizer p (d*x)/(Real.sqrt d*x) := by
  apply lower_of_value hd hx hL hR
  rw [(tail_formulas hp hU).1]
  have hu := zero_lt_one.trans (hp.tail_gt_one.trans_le hp.tail_join)
  rw [Real.sqrt_mul hu.le] at hr
  have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*lastSlope p by linarith [hp.last_slope_pos])
  unfold sqrtValue
  linarith


end
end SpencerDiscrepancy.Terminal
