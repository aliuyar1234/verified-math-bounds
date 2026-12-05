import SpencerDiscrepancy.ProfileFunction
import SpencerDiscrepancy.Dual
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.MonotoneContinuity

/-! The inverse slope and the scalar conjugate of each certified profile. -/

namespace SpencerDiscrepancy.Profile

open Cells Set Topology Filter

noncomputable section

theorem concave {p : Data} (hp : Valid p) : StrictConcaveOn ℝ (Ici 0) (regularizer p) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici _) (regularizer_continuous hp).continuousOn
  rw [interior_Ici]
  intro x hx y hy hxy
  rw [(regularizer_deriv hp hx).deriv, (regularizer_deriv hp hy).deriv]
  exact derivative_strictAnti hp hx hy hxy

theorem tangent {p : Data} (hp : Valid p) {x z : ℝ} (hx : 0 < x) (hz : 0 ≤ z) :
    regularizer p z - derivative p x*z ≤ regularizer p x - derivative p x*x := by
  have hc := (concave hp).concaveOn
  rcases lt_trichotomy x z with h | rfl | h
  · have hh := hc.slope_le_of_hasDerivAt hx.le hz h (regularizer_deriv hp hx)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hh
    linarith
  · rfl
  · have hh := hc.le_slope_of_hasDerivAt hz hx.le h (regularizer_deriv hp hx)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hh
    linarith

theorem price_antitone {p : Data} (hp : Valid p) {d : ℝ} (hd : 0 < d) :
    AntitoneOn (fun q ↦ regularizer p (d*q)/q) (Ioi 0) := by
  intro x hx y hy hxy
  have hs := (concave hp).concaveOn.antitoneOn_slope_gt (show (0:ℝ) ∈ Ici 0 from self_mem_Ici)
    (a := d*x) (b := d*y) ⟨(mul_pos hd hx).le,mul_pos hd hx⟩
    ⟨(mul_pos hd hy).le,mul_pos hd hy⟩ (mul_le_mul_of_nonneg_left hxy hd.le)
  simp only [slope_def_field, regularizer_zero hp,sub_zero] at hs
  rw [div_le_div_iff₀ (mul_pos hd hy) (mul_pos hd hx)] at hs
  rw [div_le_div_iff₀ hy hx]
  exact le_of_mul_le_mul_left (a := d) (by linarith only [hs]) hd

private theorem chain_le {p : Data} (hp : Valid p) {k l steps} (hc : Chain p.params k l steps) :
    coord p k ≤ coord p l := by
  induction hc with
  | nil => rfl
  | cons ok _ ih => exact (joins hp ok).1.le.trans ih

theorem tail_formulas {p : Data} (hp : Valid p) {z : ℝ} (hz : U p < z) :
    regularizer p z = sqrtValue p z ∧ derivative p z = sqrtSlope p z := by
  have hstart : a p ≤ U p := chain_le hp hp.cells
  have hrec {k steps} (hc : Chain p.params k p.stop steps) :
      right p k steps z = sqrtValue p z ∧ rightSlope p k steps z = sqrtSlope p z := by
    generalize he : p.stop = stop at hc
    induction hc with
    | nil => exact ⟨rfl,rfl⟩
    | @cons k l c cs h hc ih =>
      subst l
      have hbound : coord p c.stop < z := (chain_le hp hc).trans_lt hz
      simpa [right,rightSlope,hbound.not_ge] using ih rfl
  simpa [regularizer,derivative,(hstart.trans_lt hz).not_ge] using hrec hp.cells

theorem derivative_positive {p : Data} (hp : Valid p) {z : ℝ} (hz : 0 < z) : 0 < derivative p z := by
  let y := max (U p) z + 1
  have hy : U p < y := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hyz : z < y := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have h := derivative_strictAnti hp hz (hz.trans hyz) hyz
  rw [(tail_formulas hp hy).2] at h
  have hU := zero_lt_one.trans (hp.tail_gt_one.trans_le hp.tail_join)
  exact (div_pos (mul_pos hp.last_slope_pos (Real.sqrt_pos.mpr hU)) (Real.sqrt_pos.mpr (hz.trans hyz))).trans h

theorem slope_onto {p : Data} (hp : Valid p) {v : ℝ} (hv : 0 < v) :
    ∃ z, 0 < z ∧ derivative p z = v := by
  let P := p.T + 1/V p
  let t := V p*|v-P|
  let L := a p / Real.exp t
  have hL : 0 < L := div_pos hp.prefix_pos (Real.exp_pos _)
  have ht : 0 ≤ t := mul_nonneg hp.cap_pos.le (abs_nonneg _)
  have hLa : L ≤ a p := div_le_self hp.prefix_pos.le (Real.one_le_exp ht)
  have hL' : v ≤ derivative p L := by
    rw [derivative,ite_eq_left hLa,logSlope]
    have he : a p / L = Real.exp t := by dsimp [L]; field_simp [hp.prefix_pos.ne']
    rw [he, Real.log_exp]
    dsimp [t]
    rw [mul_div_cancel_left₀ _ hp.cap_pos.ne']
    linarith [le_abs_self (v-P)]
  let C := lastSlope p*Real.sqrt (U p)
  have hU := zero_lt_one.trans (hp.tail_gt_one.trans_le hp.tail_join)
  have hC : 0 < C := mul_pos hp.last_slope_pos (Real.sqrt_pos.mpr hU)
  let H := max (max (U p) (L)) ((C/v)^2) + 1
  have hHU : U p < H := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (lt_add_one _)
  have hHL : L ≤ H := ((le_max_right _ _).trans (le_max_left _ _)).trans (lt_add_one _).le
  have hpow : (C/v)^2 ≤ H := (le_max_right _ _).trans (lt_add_one _).le
  have hH' : derivative p H ≤ v := by
    rw [(tail_formulas hp hHU).2]
    have h := Real.sqrt_le_sqrt hpow
    rw [Real.sqrt_sq (div_pos hC hv).le] at h
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (hU.trans hHU))).mpr
    have := (div_le_iff₀ hv).mp h
    linarith
  obtain ⟨z,hz,hval⟩ := intermediate_value_Icc' hHL ((derivative_continuous hp).mono
    (fun z hz ↦ hL.trans_le hz.1)) ⟨hH',hL'⟩
  exact ⟨z,hL.trans_le hz.1,hval⟩

def inverseSlope (p : Data) (hp : Valid p) (v : ℝ) : ℝ :=
  if hv : 0 < v then (slope_onto hp hv).choose else 0

theorem inverse_spec {p : Data} (hp : Valid p) {v : ℝ} (hv : 0 < v) :
    0 < inverseSlope p hp v ∧ derivative p (inverseSlope p hp v) = v := by
  simpa [inverseSlope,hv] using (slope_onto hp hv).choose_spec

theorem inverse_at {p : Data} (hp : Valid p) {z : ℝ} (hz : 0 < z) :
    inverseSlope p hp (derivative p z) = z := by
  have hs := inverse_spec hp (derivative_positive hp hz)
  exact (derivative_strictAnti hp).injOn hs.1 hz hs.2

theorem inverse_anti {p : Data} (hp : Valid p) : StrictAntiOn (inverseSlope p hp) (Ioi 0) := by
  intro x hx y hy hxy
  have h₁ := inverse_spec hp hx
  have h₂ := inverse_spec hp hy
  by_contra! h
  have hh := (derivative_strictAnti hp).antitoneOn h₁.1 h₂.1 h
  rw [h₁.2,h₂.2] at hh
  linarith

def conjugate (p : Data) (hp : Valid p) (v : ℝ) : ℝ :=
  regularizer p (inverseSlope p hp v) - v*inverseSlope p hp v

theorem conjugate_bound {p : Data} (hp : Valid p) {v z : ℝ} (hv : 0 < v) (hz : 0 ≤ z) :
    regularizer p z-v*z ≤ conjugate p hp v := by
  have ⟨hz',he⟩ := inverse_spec hp hv
  simpa only [he,conjugate] using tangent hp hz' hz

theorem inverse_continuous {p : Data} (hp : Valid p) :
    ContinuousOn (inverseSlope p hp) (Ioi 0) := by
  let F : Ioi (0 : ℝ) → (Ioi (0 : ℝ))ᵒᵈ := fun x ↦ ⟨inverseSlope p hp x,(inverse_spec hp x.property).1⟩
  have hm : Monotone F := fun x y h ↦ (inverse_anti hp).antitoneOn x.property y.property h
  have hsurj : Function.Surjective F := by
    intro x
    let z : Ioi (0 : ℝ) := OrderDual.ofDual x
    refine ⟨⟨derivative p z.val, derivative_positive hp z.property⟩, ?_⟩
    exact Subtype.ext (inverse_at hp z.property)
  have hc : Continuous F := hm.continuous_of_surjective hsurj
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hc)

theorem potential_eq_conjugate {p : Data} (hp : Valid p) {I : Type*} [Fintype I] [Nonempty I]
    (y : I → ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ lam : ℝ, (∀ i, y i < lam) ∧ (∑ i, inverseSlope p hp ((lam-y i)/Real.sqrt d) = d) ∧
      Dual.potential (regularizer p) y d = Dual.dualValue (conjugate p hp) y d lam := by
  obtain ⟨lam,hl,hm⟩ := Dual.multiplier (inverseSlope p hp) y hd
    (inverse_continuous hp) (fun _ hv ↦ (inverse_spec hp hv).1.le) (inverse_anti hp).antitoneOn
    (fun z hz ↦ ⟨derivative p z, derivative_positive hp hz, inverse_at hp hz⟩)
  exact ⟨lam,hl,hm,Dual.strong_duality _ _ _ y hd hl (fun _ _ ↦ conjugate_bound hp)
    (fun _ hv ↦ ⟨(inverse_spec hp hv).1.le,rfl⟩) hm⟩


end
end SpencerDiscrepancy.Profile
