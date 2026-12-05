import SpencerDiscrepancy.Profile
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The continuous regularizer obtained by gluing the log, quadratic and square-root formulas. -/

namespace SpencerDiscrepancy.Profile

open Cells Filter Topology Set

noncomputable section

def coord (p : Data) (k : Knot) : ℝ := k.x / S p
def value (p : Data) (k : Knot) : ℝ := k.value / S p
def slope (p : Data) (k : Knot) : ℝ := k.slope / S p
def curv (p : Data) (c : Step) : ℝ := c.curvature / S p

def cellValue (p : Data) (k : Knot) (c : Step) (z : ℝ) : ℝ :=
  value p k + slope p k*(z-coord p k) - curv p c*(z-coord p k)^2/2

def cellSlope (p : Data) (k : Knot) (c : Step) (z : ℝ) : ℝ :=
  slope p k - curv p c*(z-coord p k)

def logValue (p : Data) (z : ℝ) := z*(p.T + 2/V p + Real.log (a p/z)/V p)
def logSlope (p : Data) (z : ℝ) := p.T + 1/V p + Real.log (a p/z)/V p
def sqrtValue (p : Data) (z : ℝ) := 2*lastSlope p*Real.sqrt (U p)*Real.sqrt z-budget p
def sqrtSlope (p : Data) (z : ℝ) := lastSlope p*Real.sqrt (U p)/Real.sqrt z

def right (p : Data) (k : Knot) : List Step → ℝ → ℝ
  | [], z => sqrtValue p z
  | c::cs, z => if z ≤ coord p c.stop then cellValue p k c z else right p c.stop cs z

def rightSlope (p : Data) (k : Knot) : List Step → ℝ → ℝ
  | [], z => sqrtSlope p z
  | c::cs, z => if z ≤ coord p c.stop then cellSlope p k c z else rightSlope p c.stop cs z

def regularizer (p : Data) (z : ℝ) : ℝ :=
  if z ≤ a p then logValue p z else right p p.start p.steps z

def derivative (p : Data) (z : ℝ) : ℝ :=
  if z ≤ a p then logSlope p z else rightSlope p p.start p.steps z

private theorem scale_pos {p : Data} (hp : Valid p) : 0 < S p := by
  unfold S; exact_mod_cast hp.scale

theorem joins {p : Data} (hp : Valid p) {k : Knot} {c : Step} (ok : stepOK p.params k c = true) :
    coord p k < coord p c.stop ∧ 0 < curv p c ∧
    cellValue p k c (coord p c.stop) = value p c.stop ∧
    cellSlope p k c (coord p c.stop) = slope p c.stop := by
  simp only [stepOK,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  obtain ⟨hl,hg,hP,hF,_,_⟩ := ok
  have hS := scale_pos hp
  have hP' : ((c.stop.slope : ℝ)-k.slope)*p.params.scale =
      -(c.curvature : ℝ)*(c.stop.x-k.x) := by exact_mod_cast hP
  have hF' : ((c.stop.value : ℝ)-k.value)*2*p.params.scale^2 =
      2*(k.slope : ℝ)*(c.stop.x-k.x)*p.params.scale - c.curvature*(c.stop.x-k.x : ℝ)^2 := by
    exact_mod_cast hF
  refine ⟨(div_lt_div_iff_of_pos_right hS).mpr (by exact_mod_cast (sub_pos.mp hl)),
    div_pos (by exact_mod_cast hg) hS, ?_, ?_⟩
  · dsimp [cellValue,coord,value,slope,curv]
    field_simp
    dsimp [S]
    linear_combination -hF'
  · dsimp [cellSlope,coord,slope,curv]
    field_simp
    dsimp [S]
    linear_combination -hP'

theorem tail_join {p : Data} (hp : Valid p) :
    sqrtValue p (U p) = value p p.stop ∧ sqrtSlope p (U p) = slope p p.stop := by
  have hu : 0 < U p := lt_trans zero_lt_one (hp.tail_gt_one.trans_le hp.tail_join)
  have he := hp.end_value
  have hs := Real.sq_sqrt hu.le
  constructor
  · change 2*lastSlope p*Real.sqrt (U p)*Real.sqrt (U p)-budget p = p.stop.value/S p
    rw [he]; linear_combination 2*lastSlope p*hs
  · unfold sqrtSlope
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hu).ne']
    rfl

theorem right_start {p : Data} (hp : Valid p) {k steps} (hc : Chain p.params k p.stop steps) :
    right p k steps (coord p k) = value p k ∧ rightSlope p k steps (coord p k) = slope p k := by
  cases hc with
  | nil => exact tail_join hp
  | cons h _ => simp [right,rightSlope,(joins hp h).1.le,cellValue,cellSlope]

private theorem join_deriv (f g : ℝ → ℝ) {x m : ℝ} (he : f x = g x)
    (hf : HasDerivAt f m x) (hg : HasDerivAt g m x) :
    HasDerivAt (fun z ↦ if z ≤ x then f z else g z) m x := by
  apply hasDerivWithinAt_univ.mp
  rw [← Iic_union_Ici (a := x)]
  apply HasDerivWithinAt.union
  · exact hf.hasDerivWithinAt.congr_of_mem (fun z (hz : z ∈ Iic x) ↦ ite_eq_left (show z ≤ x from hz)) self_mem_Iic
  · apply hg.hasDerivWithinAt.congr_of_mem _ le_rfl
    intro z hz
    rcases (show x ≤ z from hz).eq_or_lt with rfl | hz
    · simpa using he
    · exact ite_eq_right hz.not_ge

theorem cell_deriv (p : Data) (k : Knot) (c : Step) (z : ℝ) :
    HasDerivAt (cellValue p k c) (cellSlope p k c z) z := by
  unfold cellValue cellSlope
  convert (hasDerivAt_const z (value p k)).add
    (((hasDerivAt_id z).sub_const (coord p k)).const_mul (slope p k)) |>.sub
      (((((hasDerivAt_id z).sub_const (coord p k)).pow 2).const_mul (curv p c)).div_const 2) using 1
  · rfl
  · simp; ring

theorem sqrt_deriv (p : Data) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (sqrtValue p) (sqrtSlope p z) z := by
  unfold sqrtValue sqrtSlope
  convert ((Real.hasDerivAt_sqrt hz.ne').const_mul (2*lastSlope p*Real.sqrt (U p))).sub_const
    (budget p) using 1
  ring

private theorem right_deriv {p : Data} (hp : Valid p) {k steps} (hc : Chain p.params k p.stop steps)
    {z : ℝ} (hz : coord p k ≤ z) (hzpos : 0 < z) :
    HasDerivAt (right p k steps) (rightSlope p k steps z) z := by
  generalize hend : p.stop = stop at hc
  induction hc generalizing z with
  | nil => exact sqrt_deriv p hzpos
  | @cons k last c cs h hc ih =>
    subst last
    obtain ⟨_,_,hvalue,hslope⟩ := joins hp h
    obtain ⟨hvalue', hslope'⟩ := right_start hp hc
    rcases lt_trichotomy z (coord p c.stop) with hlt | heq | hgt
    · rw [rightSlope,ite_eq_left hlt.le]
      apply (cell_deriv p k c z).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hlt] with y hy
      exact ite_eq_left hy.le
    · subst z
      rw [rightSlope,ite_eq_left le_rfl]
      apply join_deriv _ _ (hvalue.trans hvalue'.symm) (cell_deriv p k c _)
      rw [hslope, ← hslope']
      exact ih le_rfl hzpos rfl
    · rw [rightSlope,ite_eq_right hgt.not_ge]
      apply (ih hgt.le hzpos rfl).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hgt] with y hy
      exact ite_eq_right hy.not_ge

theorem log_deriv {p : Data} (hp : Valid p) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (logValue p) (logSlope p z) z := by
  have ha := hp.prefix_pos
  have hv := hp.cap_pos
  have hdiv := (hasDerivAt_const z (a p)).div (hasDerivAt_id z) hz.ne'
  have hlog := (hdiv.log (div_pos ha hz).ne').div_const (V p)
  have h := (hasDerivAt_id z).mul ((hasDerivAt_const z (p.T+2/V p)).add hlog)
  apply h.congr_deriv
  change 1 * (p.T+2/V p+Real.log (a p/z)/V p) + z*(0+(0*z-a p*1)/z^2/(a p/z)/V p) = logSlope p z
  unfold logSlope
  field_simp
  ring

theorem regularizer_deriv {p : Data} (hp : Valid p) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (regularizer p) (derivative p z) z := by
  rcases lt_trichotomy z (a p) with hl | he | hr
  · rw [derivative,ite_eq_left hl.le]
    apply (log_deriv hp hz).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hl] with y hy
    exact ite_eq_left hy.le
  · subst z
    have h := right_start hp hp.cells
    have hl : logValue p (a p) = value p p.start := by
      simp [logValue, hp.prefix_pos.ne', value,hp.start_value]
    have hs : logSlope p (a p) = slope p p.start := by
      simp [logSlope, hp.prefix_pos.ne', slope,hp.start_slope]
    rw [derivative,ite_eq_left le_rfl]
    apply join_deriv _ _ (hl.trans h.1.symm) (log_deriv hp hz)
    rw [hs, ← h.2]
    exact right_deriv hp hp.cells le_rfl hz
  · rw [derivative,ite_eq_right hr.not_ge]
    apply (right_deriv hp hp.cells hr.le hz).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with y hy
    exact ite_eq_right hy.not_ge

private theorem log_continuous {p : Data} (hp : Valid p) : Continuous (logValue p) := by
  have he : logValue p = fun z ↦ z*(p.T+2/V p)+(z*Real.log (a p)-z*Real.log z)/V p := by
    funext z
    by_cases hz : z=0
    · simp [hz,logValue]
    · rw [logValue,Real.log_div hp.prefix_pos.ne' hz]
      ring
  rw [he]
  exact (continuous_id.mul_const _).add (((continuous_id.mul_const _).sub Real.continuous_mul_log).div_const _)

theorem regularizer_continuous {p : Data} (hp : Valid p) : Continuous (regularizer p) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases lt_or_ge z (a p) with hl | hr
  · apply (log_continuous hp).continuousAt.congr
    filter_upwards [gt_mem_nhds hl] with y hy
    exact (ite_eq_left hy.le).symm
  · exact (regularizer_deriv hp (hp.prefix_pos.trans_le hr)).continuousAt

theorem regularizer_zero {p : Data} (hp : Valid p) : regularizer p 0 = 0 := by
  simp [regularizer,hp.prefix_pos.le,logValue]

private theorem join_cont (f g : ℝ → ℝ) {x : ℝ} (he : f x = g x)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun z ↦ if z ≤ x then f z else g z) x := by
  rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := x)]
  apply ContinuousWithinAt.union
  · apply hf.continuousWithinAt.congr_of_mem _ self_mem_Iic
    exact fun z hz ↦ ite_eq_left (show z ≤ x from hz)
  · apply hg.continuousWithinAt.congr_of_mem _ self_mem_Ici
    intro z hz
    rcases (show x ≤ z from hz).eq_or_lt with rfl | hz
    · simpa using he
    · exact ite_eq_right hz.not_ge

private theorem right_slope_cont {p : Data} (hp : Valid p) {k steps} (hc : Chain p.params k p.stop steps)
    {z : ℝ} (hz : coord p k ≤ z) (hzpos : 0 < z) : ContinuousAt (rightSlope p k steps) z := by
  generalize hend : p.stop = stop at hc
  induction hc generalizing z with
  | nil =>
    change ContinuousAt (fun z ↦ lastSlope p*Real.sqrt (U p)/Real.sqrt z) z
    fun_prop (disch := exact (Real.sqrt_pos.mpr hzpos).ne')
  | @cons k last c cs h hc ih =>
    subst last
    obtain ⟨_,_,_,hslope⟩ := joins hp h
    obtain ⟨_,hslope'⟩ := right_start hp hc
    have hc' : Continuous (cellSlope p k c) := by unfold cellSlope; fun_prop
    rcases lt_trichotomy z (coord p c.stop) with hlt | heq | hgt
    · apply hc'.continuousAt.congr
      filter_upwards [gt_mem_nhds hlt] with y hy
      exact (ite_eq_left hy.le).symm
    · subst z
      exact join_cont _ _ (hslope.trans hslope'.symm) hc'.continuousAt (ih le_rfl hzpos rfl)
    · apply (ih hgt.le hzpos rfl).congr
      filter_upwards [lt_mem_nhds hgt] with y hy
      exact (ite_eq_right hy.not_ge).symm

theorem derivative_continuous {p : Data} (hp : Valid p) :
    ContinuousOn (derivative p) (Ioi 0) := by
  intro z hz
  have hz' : 0 < z := hz
  have hlog : ContinuousAt (logSlope p) z := by
    have hv := hp.cap_pos
    have ha := hp.prefix_pos
    unfold logSlope
    fun_prop (disch := positivity)
  apply ContinuousAt.continuousWithinAt
  rcases lt_trichotomy z (a p) with hl | he | hr
  · apply hlog.congr
    filter_upwards [gt_mem_nhds hl] with y hy
    exact (ite_eq_left hy.le).symm
  · subst z
    have hs : logSlope p (a p) = slope p p.start := by
      simp [logSlope,hp.prefix_pos.ne',slope,hp.start_slope]
    exact join_cont _ _ (hs.trans (right_start hp hp.cells).2.symm) hlog
      (right_slope_cont hp hp.cells le_rfl hz')
  · apply (right_slope_cont hp hp.cells hr.le hz').congr
    filter_upwards [lt_mem_nhds hr] with y hy
    exact (ite_eq_right hy.not_ge).symm

private theorem right_strictAnti {p : Data} (hp : Valid p) {k steps} (hc : Chain p.params k p.stop steps) :
    StrictAntiOn (rightSlope p k steps) (Ici (coord p k)) := by
  generalize hend : p.stop = stop at hc
  induction hc with
  | nil =>
    subst_vars
    intro x hx y _ hxy
    have hu := zero_lt_one.trans (hp.tail_gt_one.trans_le hp.tail_join)
    have hx' := hu.trans_le (show U p ≤ x from hx)
    apply div_lt_div_of_pos_left (mul_pos hp.last_slope_pos (Real.sqrt_pos.mpr hu))
      (Real.sqrt_pos.mpr hx')
    exact Real.sqrt_lt_sqrt hx'.le hxy
  | @cons k last c cs h hc ih =>
    subst last
    have hjoin := (joins hp h).2.2.2.trans (right_start hp hc).2.symm
    have hcell : StrictAnti (cellSlope p k c) := by
      intro x y hxy
      unfold cellSlope
      linarith [mul_lt_mul_of_pos_left hxy (joins hp h).2.1]
    intro x _ y _ hxy
    by_cases hx : x ≤ coord p c.stop
    · by_cases hy : y ≤ coord p c.stop
      · simpa [rightSlope,hx,hy] using hcell hxy
      · have hlt := ih rfl (a := coord p c.stop) (b := y) self_mem_Ici (le_of_not_ge hy) (lt_of_not_ge hy)
        rw [← hjoin] at hlt
        simpa [rightSlope,hx,hy] using hlt.trans_le (hcell.antitone hx)
    · have hgt := lt_of_not_ge hx
      have hy := hgt.trans hxy
      simpa [rightSlope,hx,hy.not_ge] using (ih rfl hgt.le hy.le hxy)

private theorem logSlope_anti {p : Data} (hp : Valid p) :
    StrictAntiOn (logSlope p) (Ioi 0) := by
  intro x hx y _ hxy
  have hx' : 0 < x := hx
  have hy := hx'.trans hxy
  have hcomp := div_lt_div_of_pos_left hp.prefix_pos hx' hxy
  unfold logSlope
  exact add_lt_add_right (div_lt_div_of_pos_right (Real.log_lt_log (div_pos hp.prefix_pos hy) hcomp)
    hp.cap_pos) _

theorem derivative_strictAnti {p : Data} (hp : Valid p) :
    StrictAntiOn (derivative p) (Ioi 0) := by
  intro x hx y hy hxy
  have hA := hp.prefix_pos
  have hjoin : logSlope p (a p) = rightSlope p p.start p.steps (a p) := by
    rw [show logSlope p (a p) = slope p p.start by simp [logSlope,hA.ne',slope,hp.start_slope]]
    exact (right_start hp hp.cells).2.symm
  by_cases hx' : x ≤ a p
  · by_cases hy' : y ≤ a p
    · simpa [derivative,hx',hy'] using logSlope_anti hp hx hy hxy
    · have hgt := lt_of_not_ge hy'
      have h := right_strictAnti hp hp.cells self_mem_Ici hgt.le hgt
      change rightSlope p p.start p.steps y < rightSlope p p.start p.steps (a p) at h
      rw [← hjoin] at h
      simpa [derivative,hx',hy'] using h.trans_le ((logSlope_anti hp).antitoneOn hx hA hx')
  · have hgt := lt_of_not_ge hx'
    have hgt' := hgt.trans hxy
    simpa [derivative,hx',hgt'.not_ge] using right_strictAnti hp hp.cells hgt.le hgt'.le hxy


end
end SpencerDiscrepancy.Profile
