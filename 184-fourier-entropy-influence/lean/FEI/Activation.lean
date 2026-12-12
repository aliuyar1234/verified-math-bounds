module

public import FEI.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The entropy increment from exposing one threshold input.
We work in nats. The upper bound comes from a polynomial majorant for
the second derivative after a change of variables. -/
@[expose] public section
noncomputable section
namespace FEI
open Real Set

def activation (x : ℝ) := 4 * ent (x + 1/2) - 2*ent x - 2*ent (x+1)

theorem activation_zero : activation 0 = log 4 := by
  simp only [activation,ent,zero_add,neg_zero,zero_mul,log_one,mul_zero,
    one_div,log_inv,log_four]
  ring

theorem activation_mul (b : ℝ) {c : ℝ} (hc : 0 < c) :
    activation (b/c) * c = 4*ent ((b+b+c)/2)-2*ent b - 2*ent (b+c) := by
  have hh := ent_mul (b/c+1/2) c
  have hl := ent_mul (b/c) c
  have hr := ent_mul (b/c+1) c
  rw [show (b/c+1/2)*c = (b+b+c)/2 by field_simp; ring] at hh
  rw [div_mul_cancel₀ _ hc.ne'] at hl
  rw [add_mul,div_mul_cancel₀ _ hc.ne',one_mul] at hr
  rw [activation,hh,hl,hr]
  ring

private theorem activation_cont : Continuous activation := by
  have he : Continuous ent := continuous_negMulLog
  unfold activation
  fun_prop

private theorem activation_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt activation (2 * log (1-1/(2*x+1)^2)) x := by
  have hm : 0 < x+1/2 := by positivity
  have hp : 0 < x+1 := by positivity
  have hd {y : ℝ} (hy : 0 < y) : HasDerivAt ent (-log y-1) y :=
    hasDerivAt_negMulLog hy.ne'
  have dt := hasDerivAt_id' x
  have hh := ((((hd hm).comp x (dt.add_const (1/2))).const_mul 4).sub
    ((hd hx).const_mul 2)).sub (((hd hp).comp x (dt.add_const 1)).const_mul 2)
  have he : 1-1/(2*x+1)^2 = x*(x+1)/(x+1/2)^2 := by field_simp; ring
  rw [he,log_div (by positivity) (by positivity),log_mul hx.ne' hp.ne',log_pow]
  convert hh using 1 <;> first | rfl | push_cast; ring

private theorem activation_arg_pos {x : ℝ} (hx : 0 < x) :
    0 < 1-1/(2*x+1)^2 := by
  rw [sub_pos,div_lt_one (by positivity)]
  nlinarith

theorem activation_anti : AntitoneOn activation (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) activation_cont.continuousOn
  · rw [interior_Ici]
    exact fun _ hx => (activation_deriv hx).differentiableAt.differentiableWithinAt
  rw [interior_Ici]
  intro x hx
  rw [(activation_deriv hx).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (log_nonpos (activation_arg_pos hx).le (sub_le_self _ (by positivity)))

theorem activation_convex : ConvexOn ℝ (Ici 0) activation := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ici _) activation_cont.continuousOn
  · rw [interior_Ici]
    exact fun _ hx => (activation_deriv hx).differentiableAt.differentiableWithinAt
  rw [interior_Ici]
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  rw [(activation_deriv hx).deriv,(activation_deriv hy).deriv]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply log_le_log (activation_arg_pos hx)
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith) 2)) _

private theorem series_bound {z : ℝ} (hz : 0 < z) (hu : z < 1) :
    (1+z)*log (1+z) + (1-z)*log (1-z) ≤
      z^2 + z^4/6 + z^6/15 + z^8/(28*(1-z^2)) := by
  let f (t : ℝ) := t^2 + t^4/6 + t^6/15 + t^8/(28*(1-z^2)) -
    ((1+t)*log (1+t) + (1-t)*log (1-t))
  let g (t : ℝ) := 2*t + 2*t^3/3 + 2*t^5/5 + 2*t^7/(7*(1-z^2)) -
    (log (1+t) - log (1-t))
  have hd (t : ℝ) (ht : t ∈ Icc 0 z) : HasDerivAt f (g t) t := by
    have hl : 0 < 1+t := by linarith [ht.1]
    have hr : 0 < 1-t := by linarith [ht.2]
    have dt := hasDerivAt_id' t
    have H := ((((dt.pow 2).add ((dt.pow 4).div_const 6)).add ((dt.pow 6).div_const 15)).add
      ((dt.pow 8).div_const (28*(1-z^2)))).sub
        (((hasDerivAt_mul_log hl.ne').comp t (dt.const_add 1)).add
          ((hasDerivAt_mul_log hr.ne').comp t (dt.const_sub 1)))
    convert H using 1 <;> first | rfl | unfold g; norm_num; simp only [div_eq_mul_inv,mul_inv]; ring
  have dh (t : ℝ) (ht : t ∈ Icc 0 z) :
      HasDerivAt g (2*t^6/(1-z^2)-2*t^6/(1-t^2)) t := by
    have hl : 0 < 1+t := by linarith [ht.1]
    have hr : 0 < 1-t := by linarith [ht.2]
    have dt := hasDerivAt_id' t
    have H := ((((dt.const_mul 2).add (((dt.pow 3).const_mul 2).div_const 3)).add
      (((dt.pow 5).const_mul 2).div_const 5)).add
      (((dt.pow 7).const_mul 2).div_const (7*(1-z^2)))).sub
       (((dt.const_add 1).log hl.ne').sub ((dt.const_sub 1).log hr.ne'))
    have he : 2*t^6/(1-z^2)-2*t^6/(1-t^2) =
        2+2*t^2+2*t^4+2*t^6/(1-z^2)-(1/(1+t)-(-1)/(1-t)) := by
      rw [show 1-t^2 = (1+t)*(1-t) by ring]
      have h : 0 < 1-z^2 := by nlinarith
      field_simp
      ring
    rw [he]
    convert H using 1
    norm_num
    simp only [div_eq_mul_inv,mul_inv]
    ring
  have hg : MonotoneOn g (Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (dh t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (dh t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hh : t ∈ Icc 0 z := interior_subset ht
    rw [(dh t hh).deriv,sub_nonneg]
    exact div_le_div_of_nonneg_left (by positivity) (by nlinarith)
      (sub_le_sub_left (pow_le_pow_left₀ hh.1 hh.2 2) _)
  have hf : MonotoneOn f (Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hh : t ∈ Icc 0 z := interior_subset ht
    rw [(hd t hh).deriv]
    simpa [g] using hg ⟨le_rfl,hz.le⟩ hh hh.1
  have he : f 0 = 0 := by simp [f]
  have H := hf ⟨le_rfl,hz.le⟩ ⟨hz.le,le_rfl⟩ hz.le
  rw [he] at H
  exact sub_nonneg.mp H

theorem activation_le {x : ℝ} (hx : 0 < x) :
    let z := 1/(2*x+1)
    activation x ≤ z+z^3/6+z^5/15+z^7/(28*(1-z^2)) := by
  let z := 1/(2*x+1)
  have hz : 0 < z := by unfold z; positivity
  have hu : z < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hl : (x+1/2)*(1-z) = x := by unfold z; field_simp; ring
  have hr : (x+1/2)*(1+z) = x+1 := by unfold z; field_simp; ring
  have he : activation x * z = (1+z)*log (1+z) + (1-z)*log (1-z) := by
    have hs : (x+1/2)*z = 1/2 := by unfold z; field_simp
    have h₁ := ent_mul (x+1/2) (1-z)
    have h₂ := ent_mul (x+1/2) (1+z)
    rw [hl] at h₁
    rw [hr] at h₂
    rw [activation,h₁,h₂]
    rw [show ent (1-z) = -(1-z) * log (1-z) from rfl,show ent (1+z) = -(1+z)*log (1+z) from rfl]
    linarith only [congrArg (fun t => t*((1+z)*log (1+z)+(1-z)*log (1-z))) hs]
  apply le_of_mul_le_mul_right _ hz
  rw [he]
  exact (series_bound hz hu).trans_eq (by ring)

end FEI
