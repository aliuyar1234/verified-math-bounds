import SpencerDiscrepancy.Caps
import SpencerDiscrepancy.Cells.A
import SpencerDiscrepancy.Cells.B
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Concrete scalar profiles and the continuum cap, including either side of every join. -/

namespace SpencerDiscrepancy.Profile

open Cells

noncomputable section

structure Data where
  params : Parameters
  start : Knot
  stop : Knot
  steps : List Step
  T : ℝ

def A : Data :=
  ⟨Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop, Cells.A.steps,
    299346020157031 / 72650000000000⟩

def B : Data :=
  ⟨Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop, Cells.B.steps,
    94332299191501 / 27060000000000⟩

def S (p : Data) : ℝ := p.params.scale
def budget (p : Data) : ℝ := p.params.budget / S p
def V (p : Data) : ℝ := p.params.cap / S p
def Z (p : Data) : ℝ := p.params.tailStart / S p
def a (p : Data) : ℝ := p.start.x / S p
def U (p : Data) : ℝ := p.stop.x / S p
def lastSlope (p : Data) : ℝ := p.stop.slope / S p

structure Valid (p : Data) : Prop where
  cells : Chain p.params p.start p.stop p.steps
  scale : 0 < p.params.scale
  budget_pos : 0 < budget p
  cap_pos : 0 < V p
  tail_gt_one : 1 < Z p
  tail_join : Z p ≤ U p
  prefix_pos : 0 < a p
  last_slope_pos : 0 < lastSlope p
  prefix_curv : a p * V p ≤ budget p
  prefix_charge : V p ≤ p.T
  start_value : p.start.value / S p = a p * (p.T + 2/V p)
  start_slope : p.start.slope / S p = p.T + 1/V p
  end_value : p.stop.value / S p = 2*U p*lastSlope p - budget p
  prefix_mixed : ∀ ρ : ℝ, budget p ≤ ρ → ρ ≤ V p →
    0 ≤ ρ^2 + ((Z p-1)*p.T-budget p-Z p*V p)*ρ + budget p*V p

private theorem prefix_test (B V Z T : ℝ)
    (ht : ((Z-1)*T-B-Z*V)^2 ≤ 4*(B*V)) (ρ : ℝ) :
    0 ≤ ρ^2 + ((Z-1)*T-B-Z*V)*ρ + B*V := by
  nlinarith [sq_nonneg (2*ρ + ((Z-1)*T-B-Z*V))]

theorem validA : Valid A := by
  refine ⟨Cells.A.certified, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | solve | norm_num [A, S, budget, V, Z, a, U, lastSlope, Cells.A.params,
        Cells.A.Block000.start, Cells.A.Block069.stop]
    | intro ρ _ _
      apply prefix_test
      norm_num [A,S,budget,V,Z,Cells.A.params]

theorem validB : Valid B := by
  refine ⟨Cells.B.certified, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | solve | norm_num [B, S, budget, V, Z, a, U, lastSlope, Cells.B.params,
        Cells.B.Block000.start, Cells.B.Block048.stop]
    | intro ρ _ _
      apply prefix_test
      norm_num [B,S,budget,V,Z,Cells.B.params]

def prefCharge (p : Data) (z : ℝ) := z*(p.T + Real.log (a p/z)/V p)

theorem prefix_bounds {p : Data} (hp : Valid p) {z : ℝ} (hz : 0 < z) (hza : z ≤ a p) :
    EndpointBounds (budget p) (V p) (Z p) z (prefCharge p z) (V p*z) := by
  have hlog := Real.log_nonneg ((one_le_div hz).mpr hza)
  have he : z*p.T ≤ prefCharge p z := by
    unfold prefCharge
    gcongr
    linarith [div_nonneg hlog hp.cap_pos.le]
  refine ⟨?_, ?_, le_rfl, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hza hp.cap_pos.le).trans (by simpa [mul_comm] using hp.prefix_curv)
  · calc V p*z ≤ z*p.T := by rw [mul_comm]; gcongr; exact hp.prefix_charge
         _ ≤ _ := he
  · intro ρ hl hr
    have hc := mul_nonneg hz.le (hp.prefix_mixed ρ hl hr)
    have hdiff := mul_le_mul_of_nonneg_left he
      (mul_nonneg (sub_nonneg.mpr hp.tail_gt_one.le) (hp.budget_pos.le.trans hl))
    linarith only [hc, hdiff]

/-- Membership of a directed cell in the exported chain with its actual left endpoint. -/
inductive InCell (k : Knot) (step : Step) : Knot → List Step → Prop where
  | here (rest : List Step) : InCell k step k (step :: rest)
  | later (start : Knot) (skip : Step) {rest : List Step} :
      InCell k step skip.stop rest → InCell k step start (skip :: rest)

theorem InCell.checked {k start stop : Knot} {step : Step} {p : Parameters} {steps : List Step}
    (h : InCell k step start steps) (hc : Chain p start stop steps) : stepOK p k step = true := by
  induction h with
  | here => cases hc with | cons h _ => exact h
  | later _ _ _ ih => cases hc with | cons _ ht => exact ih ht

/-- At a knot the two incident formulas are both allowed. -/
inductive Atom (p : Data) : ℝ → ℝ → ℝ → Prop where
  | logPart {z : ℝ} : 0 < z → z ≤ a p → Atom p z (prefCharge p z) (V p*z)
  | cell {k step} {t : ℝ} : InCell k step p.start p.steps → 0 ≤ t →
      t ≤ (step.stop.x-k.x : ℝ)/S p →
      Atom p (k.x/S p+t) (chargeAt p.params k step.curvature t) (S p/step.curvature)
  | tail {z : ℝ} : U p ≤ z →
      Atom p z (budget p) (2*z*Real.sqrt z/(lastSlope p*Real.sqrt (U p)))

theorem atom_cap {p : Data} (hp : Valid p) {z b w ρ : ℝ} (ha : Atom p z b w) (hρ : 0 < ρ) :
    min w ρ ≤ (1-mix (budget p) (V p) (Z p) ρ)*b + mix (budget p) (V p) (Z p) ρ*ρ*z := by
  cases ha with
  | logPart hz hza => exact (prefix_bounds hp hz hza).cap_law hz.le hp.tail_gt_one hρ
  | @cell k step t hm ht hstop =>
    have hS : 0 < S p := by unfold S; exact_mod_cast hp.scale
    have hbudget : 0 ≤ p.params.budget := by
      have hb : (0 : ℝ) < p.params.budget := (div_pos_iff_of_pos_right hS).mp hp.budget_pos
      exact_mod_cast hb.le
    have hZ : p.params.scale ≤ p.params.tailStart := by
      have hz := (one_lt_div hS).mp hp.tail_gt_one
      change ((p.params.scale : Int) : ℝ) < p.params.tailStart at hz
      exact_mod_cast hz.le
    have h := hm.checked hp.cells
    have hcell := step_sound p.params k step hp.scale hbudget hZ h ht hstop
    simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨_,_,_,_,hl,_⟩ := h
    simp only [endpoint, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hl
    have hx : (0 : ℝ) < k.x := by exact_mod_cast hl.1
    exact hcell.cap_law (add_nonneg (div_nonneg hx.le hS.le) ht) hp.tail_gt_one hρ
  | tail hz => exact tail_cap (hp.tail_join.trans hz) hp.tail_gt_one hρ

end
end SpencerDiscrepancy.Profile
