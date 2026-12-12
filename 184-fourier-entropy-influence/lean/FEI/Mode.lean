module

public import FEI.Remainder
public import Mathlib.Analysis.Convex.Deriv

/-! Reflection and rescaling of the two-slice entropy loss. -/
@[expose] public section
noncomputable section
namespace FEI
open Real Set

def mode (m x : ℝ) :=
  ((1+m)*G (x+1)+(1-m)*G (x-1)-2*G (x+m))/(2*(1-m^2))

private theorem diff_convex {x : ℝ} (hx : 0 ≤ x) :
    ConvexOn ℝ (Icc 0 1) (fun z => G (x+z) - G (x-z)) := by
  let S (z : ℝ) := G' (x+z) + G' (x-z)
  have hc : Continuous S := by
    have := continuous_G'
    unfold S
    fun_prop
  have hd (z : ℝ) (hz : 0 < z) (hne : x ≠ z) :
      HasDerivAt S (G'' (x+z) - G'' (x-z)) z := by
    have dt := hasDerivAt_id' z
    have hp := (G'_deriv (by positivity : x+z ≠ 0)).comp z (dt.const_add x)
    have hm := (G'_deriv (sub_ne_zero.mpr hne)).comp z (dt.const_sub x)
    convert hp.add hm using 1
    · rfl
    ring
  have step {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b)
      (hs : ∀ s : ℝ, a < s → s < b → x ≠ s) : S a ≤ S b := by
    have H : MonotoneOn S (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
      · rw [interior_Icc]
        exact fun s h => (hd s (ha.trans_lt h.1) (hs s h.1 h.2)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s h
        have hn := hs s h.1 h.2
        have hp := ha.trans_lt h.1
        rw [(hd s hp hn).deriv,G'',G'']
        have H := log_le_log (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
          (show (x-s)^2 ≤ (x+s)^2 by nlinarith)
        linarith
    exact H ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ hb
  have hg (z : ℝ) : HasDerivAt (fun z => G (x+z) - G (x-z)) (S z) z := by
    have dt := hasDerivAt_id' z
    have hp := (G_deriv_all (x+z)).comp z (dt.const_add x)
    have hm := (G_deriv_all (x-z)).comp z (dt.const_sub x)
    convert hp.sub hm using 1
    · rfl
    unfold S
    ring
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt).continuousOn
    (fun z _ => (hg z).differentiableAt.differentiableWithinAt)
  rw [interior_Icc]
  intro a ha b _ hab
  rw [(hg a).deriv,(hg b).deriv]
  by_cases hu : x ≤ a
  · exact step ha.1.le hab fun _ hl _ => (hu.trans_lt hl).ne
  by_cases hv : b ≤ x
  · exact step ha.1.le hab fun _ _ hr => (hr.trans_le hv).ne'
  exact (step ha.1.le (le_of_not_ge hu) fun _ _ hr => hr.ne').trans
    (step hx (le_of_not_ge hv) fun _ hl _ => hl.ne)

theorem mode_reflection {a x : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hx : 0 ≤ x) :
    mode (-a) x ≤ mode a x := by
  have h := (diff_convex hx).2 (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    (sub_nonneg.mpr ha'.le) ha (by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,add_zero,sub_zero,_root_.sub_self] at h
  rw [mode,mode,neg_sq,← sub_eq_add_neg x a]
  apply div_le_div_of_nonneg_right _ (by nlinarith)
  linarith only [h]

theorem mode_neg (m x : ℝ) : mode (-m) (-x) = mode m x := by
  rw [mode,mode,neg_sq,show -x+1 = -(x-1) by ring,show -x-1 = -(x+1) by ring,
    show -x + -m = -(x+m) by ring,G_neg,G_neg,G_neg]
  ring

theorem mode_le_abs {m : ℝ} (hm : |m| < 1) (u : ℝ) :
    mode m u ≤ mode |m| |u| := by
  have H (a y : ℝ) (ha : |a| < 1) (hy : 0 ≤ y) : mode a y ≤ mode |a| y := by
    rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h] at ha ⊢
    simpa only [neg_neg] using mode_reflection (neg_nonneg.mpr h) ha hy
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h]
    exact H m u hm h
  rw [abs_of_nonpos h,← mode_neg m u]
  simpa only [abs_neg] using H (-m) (-u) (by rwa [abs_neg]) (neg_nonneg.mpr h)

private theorem pair_rescale (x : Bias) (hx : 0 < x.val) (hx' : x.val < 1) (u s : ℝ) :
    pairDrop x ((u-1)*s) ((u+1)*s) = bitVar x * mode (2*x.val-1) u * s^2 := by
  have hv : 0 < 1-(2*x.val-1)^2 := by nlinarith
  have hv' : bitVar x = 1-(2*x.val-1)^2 := by rw [bitVar]; ring
  have H : bitVar x * mode (2*x.val-1) u =
      x.val*G (u+1) + (1-x.val)*G (u-1) - G (u+(2*x.val-1)) := by
    rw [hv',mode]
    field_simp
    ring
  rw [H,pairDrop,
    show ((u+1)*s-(u-1)*s)/2 = s by ring,
    show (1-x.val)*((u-1)*s)+x.val*((u+1)*s) = (u+(2*x.val-1))*s by ring,
    G_product (u-1),G_product (u+1),G_product (u+(2*x.val-1)),bitVar]
  ring

theorem mode_support {x : Bias} {c d : ℝ} (hx : 0 < x.val) (hx' : x.val < 1)
    (hd : 0 ≤ d) (h : ∀ r : ℝ, 0 ≤ r → mode |2*x.val-1| r ≤ c+d*r^2) :
    SupportsDrop x c d := by
  intro l r
  by_cases he : r = l
  · subst r
    rw [pairDrop,show (1-x.val)*l+x.val*l = l by ring,_root_.sub_self,zero_div,
      show G 0 = 0 by simp [G]]
    linarith only [mul_nonneg (bitVar_nn x) (mul_nonneg hd (sq_nonneg ((l+l)/2)))]
  let s := (r-l)/2
  let u := ((r+l)/2)/s
  have hs : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr he) (by norm_num)
  have hu : u*s = (r+l)/2 := div_mul_cancel₀ _ hs
  have hl : (u-1)*s = l := by rw [sub_mul,hu,one_mul]; unfold s; ring
  have hr : (u+1)*s = r := by rw [add_mul,hu,one_mul]; unfold s; ring
  have hpair := pair_rescale x hx hx' u s
  rw [hl,hr] at hpair
  have hm : |2*x.val-1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have H := (mode_le_abs hm u).trans (h |u| (abs_nonneg _))
  rw [sq_abs] at H
  rw [hpair,← hu]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (bitVar_nn x)) (sq_nonneg s)).trans_eq
  change _ = bitVar x * (c*s^2+d*(u*s)^2)
  ring

end FEI
