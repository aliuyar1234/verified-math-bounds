module

public import FEI.AxisUnate
public import FEI.AxisSums
public import FEI.BitFlow

/-! Selection and elimination of a pivotal coordinate on the simultaneous
flow, and the fair elimination step for arbitrary signed thresholds. -/
@[expose] public section
noncomputable section
namespace FEI
open Cube Real Finset
open scoped Classical
variable {a : Cube}

/-- The sum of the singleton masses, compared with the full influence,
detects a large pivot. This implication does not require unateness. -/
theorem exists_large_axis {f : Fn a} (hf : Boolean f) {p : Law a} {u : ℝ} (hu : 1 < u)
    (hr : 1/(u^2-1) * (Delta p f + W p f) < R p f) :
    ∃ i : Axis a, 1 ≤ pivotMass (i.law p) (i.slice f false) (i.slice f true) * u^2 := by
  by_contra! h
  have hh : R p f * u^2 ≤ D p f := by
    rw [← sum_axis_R,← sum_axis_D,sum_mul]
    apply sum_le_sum
    intro i _
    exact small_axis (i.slice_boolean hf false) (i.slice_boolean hf true)
      (i.law p) (i.bias p) (h i).le
  have hp : 0 < u^2-1 := by nlinarith
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ hp,Delta,W] at hr
  linarith only [hh,hr]

private theorem free_of_pivot (i : Axis a) (f : Fn a) (r : Pins a) (p : Law i.rest)
    (hp : 0 < pivotMass p (i.slice (restrict f r) false) (i.slice (restrict f r) true))
    (z : Bool) : free a (i.set r z) < free a r := by
  rcases i.free_set r z with h|h
  · exact h
  rw [i.slice_eq f r z h,pivot_same] at hp
  exact False.elim (lt_irrefl _ hp)

theorem flow_pivot {f : Fn a} (hf : Boolean f) {q : Law a} (hq : OpenLaw a q)
    {k γ u : ℝ → ℝ} (hu : ∀ t ∈ interiorTime, 1 < u t)
    (hγ : ∀ t ∈ interiorTime, γ t = 1/((u t)^2-1))
    (hdrop : ∀ t ∈ interiorTime, ∀ {b : Cube} (x : Bias) (p : Law b) {l h : Fn b},
      Boolean l → Boolean h → |2*x.val-1| ≤ exp t - 1 → 0 < x.val → x.val < 1 →
      1 ≤ pivotMass p l h * (u t)^2 →
      nats (x,p) (mux l h) - ((1-x.val)*nats p l + x.val*nats p h) ≤ k t * J x p l h) :
    Pivot (flow a q) f k γ := by
  intro r t ht ih hr
  rw [hγ t ht] at hr
  obtain ⟨i,hi⟩ := exists_large_axis (hf.restrict r) (hu t ht) hr
  let p := flow a q t
  let g := restrict f r
  have hp : 0 < pivotMass (i.law p) (i.slice g false) (i.slice g true) := by
    by_contra! h
    exact absurd hi (not_le.mpr ((mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)).trans_lt zero_lt_one))
  have hs (z : Bool) : nats (i.law p) (i.slice g z) ≤ k t * Delta (i.law p) (i.slice g z) := by
    have H := ih (i.set r z) (free_of_pivot i f r (i.law p) hp z)
    rw [Fpath,Dpath,i.nats_set,i.Delta_set] at H
    exact H
  have hx : Nonempty (BitRates (i.bias p) t) := by
    unfold p
    rw [i.bias_flow]
    obtain ⟨w,_⟩ := bit_rates (i.bias q) (i.bias_open q hq) ht
    exact ⟨w⟩
  obtain ⟨w⟩ := hx
  have hd := hdrop t ht (i.bias p) (i.law p)
    (i.slice_boolean (hf.restrict r) false) (i.slice_boolean (hf.restrict r) true)
    w.bound w.pos w.lt hi
  rw [← pivotal_deficit] at hd
  change nats p g ≤ k t * Delta p g
  rw [i.nats_split,i.Delta_split]
  change nats (i.bias p,i.law p) (mux (i.slice g false) (i.slice g true)) -
    ((1-(i.bias p).val) * nats (i.law p) (i.slice g false) +
      (i.bias p).val * nats (i.law p) (i.slice g true)) ≤ k t *
      (Delta (i.bias p,i.law p) (mux (i.slice g false) (i.slice g true)) -
      ((1-(i.bias p).val) * Delta (i.law p) (i.slice g false) +
        (i.bias p).val * Delta (i.law p) (i.slice g true))) at hd
  linarith only [hd,mul_le_mul_of_nonneg_left (hs false) (sub_nonneg.mpr w.lt.le),
    mul_le_mul_of_nonneg_left (hs true) w.pos.le]

theorem fair_drop_of_axis {f : Fn a} (hf : Threshold f)
    (hsel : ∀ {b : Cube} {g : Fn b}, Threshold g →
      50 * I g < 103 * V (fair b) g →
      ∃ i : Axis b, 3/10 * V (fair b) g ≤
        pivotMass (fair i.rest) (i.slice g false) (i.slice g true)) : FairDrop f := by
  intro r hr
  have hg := hf.pinned r
  obtain ⟨i,hi⟩ := hsel hg hr
  have hp : 0 < pivotMass (fair i.rest) (i.slice (restrict f r) false)
      (i.slice (restrict f r) true) := by
    linarith only [hi,hr,I_nn (restrict f r)]
  refine ⟨i.set r false,i.set r true,free_of_pivot i f r _ hp false,
    free_of_pivot i f r _ hp true,?_⟩
  have he := hg.axis_abs i (fair i.rest)
  rw [mean_fair,mean_fair] at he
  rw [i.V_split,i.bias_fair,i.law_fair] at hi
  rw [i.Hplus_set,i.Hplus_set,i.Delta_set,i.Delta_set,i.Hplus_split,i.Delta_split,
    i.bias_fair,i.law_fair]
  exact fair_pivotal_drop (i.slice_boolean hg.boolean false) (i.slice_boolean hg.boolean true) he hi

end FEI
