import SpencerDiscrepancy.Conjugate
import SpencerDiscrepancy.LocalQuadratic
import SpencerDiscrepancy.SecondDifference

/-! Local strong concavity on the three types of pieces and at their joins. -/

namespace SpencerDiscrepancy.Profile

open Cells Filter Topology Set

noncomputable section

def Supported (p : Data) (f : ℝ → ℝ) (z d : ℝ) : Prop :=
  ∃ w, 0 < w ∧ Atom p z (2*z*d-f z) w ∧ StrongSupport f z d w

private theorem Supported.congr {p : Data} {f g : ℝ → ℝ} {z d : ℝ}
    (h : Supported p f z d) (he : g =ᶠ[𝓝 z] f) : Supported p g z d := by
  obtain ⟨w,hw,ha,hs⟩ := h
  exact ⟨w,hw,he.self_of_nhds ▸ ha,hs.congr he⟩

private theorem Supported.glue {p : Data} {f g : ℝ → ℝ} {z d : ℝ}
    (hl : Supported p f z d) (hr : Supported p g z d) (he : f z = g z) :
    Supported p (fun y ↦ if y ≤ z then f y else g y) z d := by
  obtain ⟨v,hv,ha,hs⟩ := hl
  obtain ⟨w,hw,hb,ht⟩ := hr
  refine ⟨max v w,hv.trans_le (le_max_left _ _),?_,hs.glue ht he⟩
  simp only [le_refl,if_true]
  rcases le_total v w with h | h
  · rw [max_eq_right h,he]; exact hb
  · rwa [max_eq_left h]

private theorem cell_supported {p : Data} (hp : Valid p) {k : Knot} {c : Step} {z : ℝ}
    (hm : InCell k c p.start p.steps) (hz : coord p k ≤ z) (hz' : z ≤ coord p c.stop) :
    Supported p (cellValue p k c) z (cellSlope p k c z) := by
  let G := curv p c
  have hG : 0 < G := (joins hp (hm.checked hp.cells)).2.1
  have hS : 0 < S p := by unfold S; exact_mod_cast hp.scale
  have he : 1/G = S p/c.curvature := by simp [G,curv]
  refine ⟨1/G,one_div_pos.mpr hG,?_,?_⟩
  · rw [he]
    have ha := Atom.cell (p := p) (t := z-coord p k) hm (sub_nonneg.mpr hz) (by
      change z-k.x/S p ≤ (c.stop.x-k.x : ℝ)/S p
      rw [sub_div]; exact sub_le_sub_right hz' _)
    convert ha using 1
    · change z = coord p k+(z-coord p k); ring
    · dsimp [cellValue,cellSlope,chargeAt,curv,coord,slope,value,S]; ring
  · intro W hW
    have hW' := (one_div_pos.mpr hG).trans hW
    have hGW : 1 ≤ G*W := by
      have hh := (div_lt_iff₀ hG).mp hW
      linarith
    filter_upwards with y
    have hh := mul_nonneg (sub_nonneg.mpr hGW) (sq_nonneg (y-z))
    have hbound : (y-z)^2/(2*W) ≤ G*(y-z)^2/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    unfold cellValue cellSlope
    dsimp [G,curv] at hbound ⊢
    linarith only [hbound]

private theorem prefix_supported {p : Data} (hp : Valid p) {z : ℝ} (hz : 0 < z) (hza : z ≤ a p) :
    Supported p (logValue p) z (logSlope p z) := by
  have hV := hp.cap_pos
  have ha := hp.prefix_pos
  refine ⟨V p*z,mul_pos hV hz,?_,?_⟩
  · have hb : 2*z*logSlope p z-logValue p z = prefCharge p z := by
      unfold logValue logSlope prefCharge; ring
    rw [hb]; exact .logPart hz hza
  · apply strongSupport_of_taylor isOpen_Ioi (convex_Ioi _) hz _ (log_deriv hp hz).deriv _ (mul_pos hV hz)
    · unfold logValue
      intro y hy
      have hy' : 0 < y := hy
      apply ContDiffAt.contDiffWithinAt
      fun_prop (disch := positivity)
    · have hloc : deriv (logValue p) =ᶠ[𝓝 z] logSlope p :=
        (lt_mem_nhds hz).mono fun y hy ↦ (log_deriv hp hy).deriv
      rw [hloc.deriv_eq]
      have h := ((((hasDerivAt_const z (a p)).div (hasDerivAt_id z) hz.ne').log
        (div_pos ha hz).ne').div_const (V p)).const_add (p.T+1/V p)
      apply (h.congr_deriv _).deriv
      simp only [Pi.div_apply,id_eq,zero_mul,zero_sub,mul_one]
      field_simp

private theorem tail_supported {p : Data} (hp : Valid p) {z : ℝ} (hz : 0 < z) (hUz : U p ≤ z) :
    Supported p (sqrtValue p) z (sqrtSlope p z) := by
  let w := 2*z*Real.sqrt z/(lastSlope p*Real.sqrt (U p))
  have hs := hp.last_slope_pos
  have hU := zero_lt_one.trans (hp.tail_gt_one.trans_le hp.tail_join)
  have hr := Real.sqrt_pos.mpr hz
  have hrU := Real.sqrt_pos.mpr hU
  have hw : 0 < w := by dsimp [w]; positivity
  refine ⟨w,hw,?_,?_⟩
  · have hb : 2*z*sqrtSlope p z - sqrtValue p z = budget p := by
      unfold sqrtSlope sqrtValue
      field_simp
      linear_combination -2 * lastSlope p * Real.sqrt (U p) * Real.sq_sqrt hz.le
    rw [hb]; exact .tail hUz
  · apply strongSupport_of_taylor isOpen_Ioi (convex_Ioi _) hz _ (sqrt_deriv p hz).deriv _ hw
    · unfold sqrtValue
      intro y hy
      have hy' : 0 < y := hy
      apply ContDiffAt.contDiffWithinAt
      fun_prop (disch := positivity)
    · have hloc : deriv (sqrtValue p) =ᶠ[𝓝 z] sqrtSlope p :=
        (lt_mem_nhds hz).mono fun y hy ↦ (sqrt_deriv p hy).deriv
      rw [hloc.deriv_eq]
      have h := (hasDerivAt_const z (lastSlope p*Real.sqrt (U p))).div
        (Real.hasDerivAt_sqrt hz.ne') hr.ne'
      apply (h.congr_deriv _).deriv
      dsimp [w]
      field_simp
      linear_combination lastSlope p*Real.sqrt (U p)*Real.sq_sqrt hz.le

private theorem right_supported {p : Data} (hp : Valid p) {k steps} (hc : Chain p.params k p.stop steps)
    (hin : ∀ {a c}, InCell a c k steps → InCell a c p.start p.steps)
    {z : ℝ} (hz : coord p k ≤ z) (hzpos : 0 < z) :
    Supported p (right p k steps) z (rightSlope p k steps z) := by
  generalize he : p.stop = stop at hc
  induction hc generalizing z with
  | nil => subst_vars; exact tail_supported hp hzpos hz
  | @cons k last c cs h hc ih =>
    subst last
    have him := hin (.here cs)
    have hrec {z : ℝ} (hs : coord p c.stop ≤ z) (hs' : 0 < z) :=
      ih (fun h' ↦ hin (.later k c h')) hs hs' rfl
    rcases lt_trichotomy z (coord p c.stop) with hlt | hEq | hgt
    · rw [rightSlope,ite_eq_left hlt.le]
      apply (cell_supported hp him hz hlt.le).congr
      filter_upwards [gt_mem_nhds hlt] with y hy
      exact ite_eq_left hy.le
    · subst z
      rw [rightSlope,ite_eq_left le_rfl]
      have hright := hrec le_rfl hzpos
      have hstart := right_start hp hc
      have hjoin := joins hp h
      rw [hstart.2,← hjoin.2.2.2] at hright
      exact (cell_supported hp him hz le_rfl).glue hright (hjoin.2.2.1.trans hstart.1.symm)
    · rw [rightSlope,ite_eq_right hgt.not_ge]
      apply (hrec hgt.le hzpos).congr
      filter_upwards [lt_mem_nhds hgt] with y hy
      exact ite_eq_right hy.not_ge

theorem regularizer_supported {p : Data} (hp : Valid p) {z : ℝ} (hz : 0 < z) :
    Supported p (regularizer p) z (derivative p z) := by
  rcases lt_trichotomy z (a p) with hl | he | hr
  · rw [derivative,ite_eq_left hl.le]
    apply (prefix_supported hp hz hl.le).congr
    filter_upwards [gt_mem_nhds hl] with y hy
    exact ite_eq_left hy.le
  · subst z
    rw [derivative,ite_eq_left le_rfl]
    have h := right_supported hp hp.cells (fun h ↦ h) le_rfl hz
    obtain ⟨hf,hs⟩ := right_start hp hp.cells
    have hd : logSlope p (a p) = slope p p.start := by simp [logSlope,hp.prefix_pos.ne',slope,hp.start_slope]
    have hF : logValue p (a p) = value p p.start := by simp [logValue,hp.prefix_pos.ne',value,hp.start_value]
    rw [hs,← hd] at h
    exact (prefix_supported hp hz le_rfl).glue h (hF.trans hf.symm)
  · rw [derivative,ite_eq_right hr.not_ge]
    apply (right_supported hp hp.cells (fun h ↦ h) hr.le hz).congr
    filter_upwards [lt_mem_nhds hr] with y hy
    exact ite_eq_right hy.not_ge

theorem conjugate_supported {p : Data} (hp : Valid p) {v : ℝ} (hv : 0 < v) :
    let z := inverseSlope p hp v
    ∃ w, 0 < w ∧ Atom p z (2*z*v-regularizer p z) w ∧
      ∀ η : ℝ, 0 < η → Dual.UpperSupport (conjugate p hp) v (-z) (w+η) := by
  dsimp only
  obtain ⟨hz,hv'⟩ := inverse_spec hp hv
  obtain ⟨w,hw,ha,hs⟩ := regularizer_supported hp hz
  rw [hv'] at ha hs
  refine ⟨w,hw,ha,fun η hη ↦ ?_⟩
  apply Dual.upperSupport_of_primal (regularizer p) _ (inverseSlope p hp) _ _ (by linarith)
    ((inverse_continuous hp v hv).continuousAt (isOpen_Ioi.mem_nhds hv)) (Filter.Eventually.of_forall (fun _ ↦ rfl))
  exact hs _ (by linarith)

end
end SpencerDiscrepancy.Profile
