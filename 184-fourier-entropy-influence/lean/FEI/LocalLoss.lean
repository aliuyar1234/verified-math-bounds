module

public import FEI.Axis
public import FEI.AxisDeriv
public import FEI.AxisSums
public import FEI.OneLoss
public import FEI.BitFlow
public import Mathlib.Tactic.Choose

/-! Simultaneous restriction rates and the three loss estimates of (F3). -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real Set
open scoped Classical
variable {a : Cube}

/-- Pin both ways on each free coordinate. Already pinned coordinates
contribute zero because both updates leave the pins unchanged. -/
private def rateJump {q : Law a} {t : ℝ} (r : Pins a)
    (w : ∀ i : Axis a, BitRates (bitFlow (i.bias q) t) t) : Jump a r where
  op :=
    { toFun := fun Y => ∑ i : Axis a, ((w i).lo * (Y r - Y (i.set r false)) +
        (w i).hi * (Y r - Y (i.set r true)))
      map_add' := by
        intro Y Z
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        simp only [Pi.add_apply]
        ring
      map_smul' := by
        intro c Y
        simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
        apply sum_congr rfl
        intro i _
        ring }
  pos := by
    intro Y hr hs
    apply sum_nonneg
    intro i _
    have h (b : Bool) : 0 ≤ Y r - Y (i.set r b) := by
      rcases i.free_set r b with h|h
      · exact sub_nonneg.mpr ((hs _ h).trans hr.le)
      · rw [h,_root_.sub_self]
    exact add_nonneg (mul_nonneg (w i).lo_nn (h false)) (mul_nonneg (w i).hi_nn (h true))

private theorem sum_rates {q : Law a} {t : ℝ} (r : Pins a)
    (w : ∀ i : Axis a, BitRates (bitFlow (i.bias q) t) t)
    (Y : Pins a → ℝ) (d : Axis a → ℝ) :
    (∑ i, d i) + (rateJump r w).op Y =
      ∑ i : Axis a, (d i + (w i).lo * (Y r - Y (i.set r false)) +
        (w i).hi * (Y r - Y (i.set r true))) := by
  simp only [add_assoc]
  rw [sum_add_distrib]
  rfl

theorem flow_loss {f : Fn a} (_hf : Boolean f) {q : Law a} (hq : OpenLaw a q)
    (r : Pins a) (t : ℝ) (ht : t ∈ interiorTime) :
    Nonempty (LocalLoss (flow a q) f r t) := by
  have hp : OpenLaw a (flow a q t) := by
    rcases ht.2.eq_or_lt with h|h
    · rw [h,flow_end]
      exact hq
    · exact flow_open q h
  choose w hw using fun i : Axis a => bit_rates (i.bias q) (i.bias_open q hq) ht
  let g := restrict f r
  have h (i : Axis a) := one_loss (i.bias q) (i.law (flow a q t))
    (i.slice g false) (i.slice g true) ht (w i) (hw i)
  choose dF dD dV hdF hdD hdV hF hD hV using h
  refine ⟨⟨rateJump r w, ∑ i, dF i, ∑ i, dD i, ∑ i, dV i, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply nats_deriv_sum hq ht g dF
    intro i
    simp only [i.nats_split, i.bias_along, i.law_along]
    exact hdF i
  · apply Delta_deriv_sum hq ht g dD
    intro i
    simp only [i.Delta_split, i.bias_along, i.law_along]
    exact hdD i
  · apply V_deriv_sum hq ht g dV
    intro i
    simp only [i.V_split, i.bias_along, i.law_along]
    exact hdV i
  · rw [sum_rates, Dpath, ← sum_axis_cost _ _ hp, ← sum_axis_J, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simp only [Fpath, i.nats_set, i.nats_split, i.bias_flow]
    exact hF i
  · rw [sum_rates, Dpath, ← sum_axis_J]
    apply sum_congr rfl
    intro i _
    simp only [Dpath, i.Delta_set, i.Delta_split, i.bias_flow]
    exact hD i
  · rw [sum_rates, ← sum_axis_R]
    apply sum_congr rfl
    intro i _
    simp only [Vpath, i.V_set, i.V_split, i.bias_flow]
    exact hV i

end FEI
