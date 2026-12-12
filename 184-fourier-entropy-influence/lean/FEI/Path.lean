module

public import FEI.Regular
public import FEI.FairProfile
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The simultaneous bias path of §7.1. We work with signed means and
clamp to the moving boundary. The outer truncation keeps the extension
to all real parameters inside the probability simplex. -/
@[expose] public section
noncomputable section
namespace FEI
open Cube Real Set
open scoped Classical
variable {a : Cube}

def meanPath (q : Bias) (t : ℝ) :=
  min (exp t - 1) (max (1 - exp t) ((2*q.val-1) * exp (2*(t-log 2))))

def bitFlow (q : Bias) (t : ℝ) : Bias :=
  ⟨max 0 (min 1 ((1 + meanPath q t)/2)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

def flow : (a : Cube) → Law a → ℝ → Law a
  | unit, _, _ => ()
  | bit, p, t => bitFlow p t
  | pair a b, (p,q), t => (flow a p t,flow b q t)

theorem flow_start (q : Law a) : flow a q 0 = fair a := by
  induction a with
  | unit => rfl
  | bit =>
    apply Subtype.ext
    have he : meanPath q 0 = 0 := by
      simp only [meanPath,exp_zero,_root_.sub_self]
      exact min_eq_left (le_max_left _ _)
    change (bitFlow q 0).val = (1/2:ℝ)
    norm_num [bitFlow,he]
  | pair a b ha hb => obtain ⟨q,r⟩ := q; rw [flow,fair,ha,hb]

theorem flow_end (q : Law a) : flow a q (log 2) = q := by
  induction a with
  | unit => cases q; rfl
  | bit =>
    apply Subtype.ext
    obtain ⟨hl,hu⟩ := q.property
    have he : meanPath q (log 2) = 2*q.val-1 := by
      rw [meanPath,exp_log (by norm_num),_root_.sub_self,mul_zero,exp_zero,mul_one,
        max_eq_right (by linarith),min_eq_right (by linarith)]
    change (bitFlow q (log 2)).val = q.val
    rw [bitFlow]
    dsimp only
    rw [he,show (1+(2*q.val-1))/2 = q.val by ring,min_eq_right hu,max_eq_right hl]
  | pair a b ha hb => obtain ⟨q,r⟩ := q; rw [flow,ha,hb]

def OpenLaw : (a : Cube) → Law a → Prop
  | unit, _ => True
  | bit, p => 0 < p.val ∧ p.val < 1
  | pair a b, (p,q) => OpenLaw a p ∧ OpenLaw b q

theorem flow_open (q : Law a) {t : ℝ} (ht : t < log 2) : OpenLaw a (flow a q t) := by
  induction a with
  | unit => trivial
  | bit =>
    have hp := exp_pos t
    have hu := (lt_log_iff_exp_lt (by norm_num : (0:ℝ)<2)).mp ht
    have hl : -1 < meanPath q t :=
      lt_min (by linarith) (lt_max_of_lt_left (by linarith))
    have hh : meanPath q t < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    change 0 < (bitFlow q t).val ∧ (bitFlow q t).val < 1
    unfold bitFlow
    dsimp only
    rw [min_eq_right (by linarith : (1+meanPath q t)/2 ≤ 1),
      max_eq_right (by linarith : 0 ≤ (1+meanPath q t)/2)]
    constructor <;> linarith
  | pair a b ha hb =>
    obtain ⟨q,r⟩ := q
    exact ⟨ha q,hb r⟩

theorem continuous_bitFlow (q : Bias) : Continuous (fun t => (bitFlow q t).val) := by
  unfold bitFlow meanPath
  fun_prop

theorem continuous_kernel (q : Law a) (s x : a.X) :
    Continuous (fun t => kernel a (flow a q t) s x) := by
  induction a with
  | unit => exact continuous_const
  | bit =>
    cases s <;> cases x <;> simp [flow,kernel] <;> first
      | exact continuous_const
      | exact continuous_bitFlow q
      | exact continuous_const.sub (continuous_bitFlow q)
  | pair a b ha hb =>
    obtain ⟨q,r⟩ := q
    obtain ⟨s,t⟩ := s
    obtain ⟨x,y⟩ := x
    exact (ha q s x).mul (hb r t y)

theorem continuous_ν (q : Law a) (s : a.X) :
    Continuous (fun t => ν a (flow a q t) s) := by
  induction a with
  | unit => exact continuous_const
  | bit =>
    cases s
    · exact continuous_const
    · exact (continuous_const.mul (continuous_bitFlow q)).mul (continuous_const.sub (continuous_bitFlow q))
  | pair a b ha hb =>
    obtain ⟨q,r⟩ := q
    obtain ⟨s,t⟩ := s
    exact (ha q s).mul (hb r t)

theorem continuous_U (q : Law a) (f : Fn a) (s : a.X) :
    Continuous (fun t => U (flow a q t) f s) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_kernel q s x)

theorem continuous_P (q : Law a) (f : Fn a) (s : a.X) :
    Continuous (fun t => P (flow a q t) f s) :=
  (continuous_ν q s).mul ((continuous_U q f s).pow 2)

theorem continuous_V (q : Law a) (f : Fn a) :
    Continuous (fun t => V (flow a q t) f) :=
  continuous_const.sub (continuous_P q (sign f) a.nil)

theorem continuous_delta (q : Law a) (f : Fn a) :
    Continuous (fun t => Delta (flow a q t) f) := by
  apply Continuous.sub _ (continuous_V q f)
  exact continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_P q (sign f) s)

theorem continuous_ent : Continuous ent := by
  unfold ent
  simp_rw [neg_mul]
  exact continuous_mul_log.neg

theorem continuous_nats (q : Law a) {f : Fn a} (hf : Boolean f) :
    Continuous (fun t => nats (flow a q t) f) := by
  have hh (t) : nats (flow a q t) f =
      4 * (total (flow a q t) f - cost (mean (flow a q t) f)) := Hplus_eq _ hf
  simp_rw [hh]
  apply Continuous.mul continuous_const
  apply Continuous.sub
  · have he (t) (s : a.X) : -P (flow a q t) f s * log (U (flow a q t) f s ^ 2) =
        ν a (flow a q t) s * ent (U (flow a q t) f s ^ 2) := by unfold P ent; ring
    simp only [total,he]
    exact continuous_finsetSum _ fun s _ => (continuous_ν q s).mul
      (continuous_ent.comp ((continuous_U q f s).pow 2))
  · have hm : Continuous (fun t => mean (flow a q t) f) := continuous_U q f a.nil
    exact ((continuous_const.mul hm).mul (continuous_ent.comp hm)).add
      ((continuous_const.mul hm).mul (continuous_const.sub hm))

theorem flow_motion (q : Law a) {f : Fn a} (hf : Boolean f)
    (loss : ∀ r t, t ∈ interiorTime → Nonempty (LocalLoss (flow a q) f r t)) :
    Motion (flow a q) f :=
  ⟨flow_start q,fun r => (continuous_nats q (hf.restrict r)).continuousOn,
    fun r => (continuous_delta q (restrict f r)).continuousOn,
    fun r => (continuous_V q (restrict f r)).continuousOn,loss⟩

theorem extend_product {f : Fn a} (hf : Boolean f) {C : ℝ}
    (h : ∀ q : Law a, OpenLaw a q → Bound C q f) (p : Law a) : Bound C p f := by
  have he : IsClosed {t : ℝ | nats (flow a p t) f ≤ C * Delta (flow a p t) f * log 2} :=
    isClosed_le (continuous_nats p hf)
      ((continuous_const.mul (continuous_delta p f)).mul continuous_const)
  have hs : Set.Iio (log 2) ⊆ {t : ℝ | nats (flow a p t) f ≤ C * Delta (flow a p t) f * log 2} := by
    intro t ht
    exact mul_le_mul_of_nonneg_right (h _ (flow_open p ht)) log2pos.le
  have hx := closure_minimal hs he
  rw [closure_Iio] at hx
  have hh : nats (flow a p (log 2)) f ≤ C * Delta (flow a p (log 2)) f * log 2 := hx le_rfl
  rw [nats,flow_end] at hh
  exact le_of_mul_le_mul_right hh log2pos

/-- The outstanding part of the continuous comparison, with the path
and endpoint conditions fixed. -/
def LocalEstimates (f : Fn a) (k γ : ℝ → ℝ) :=
  ∀ q : Law a, OpenLaw a q →
    (∀ r t, t ∈ interiorTime → Nonempty (LocalLoss (flow a q) f r t)) ∧
    Pivot (flow a q) f k γ

theorem general_from_local {C : ℝ} {f : Fn a} (hf : Boolean f) (h : FairRestrictions C f)
    (hl : LocalEstimates f (generalK (max C (15/2))) generalGamma) (q : Law a) :
    Hplus q f ≤ (max C (15/2) + 17/8) * (D q f - V q f) := by
  apply extend_product hf _ q
  intro p hp
  obtain ⟨hloss,hpivot⟩ := hl p hp
  have H := transfer_of_motion hf h (flow_motion p hf hloss) hpivot
  rw [flow_end] at H
  exact H

/-- The remaining high-influence case of the fair induction. The other
case follows from the profile by the tangent at 1/2. -/
def FairDrop (f : Fn a) :=
  ∀ r : Pins a, 50 * I (restrict f r) < 103 * V (fair a) (restrict f r) →
    ∃ s t : Pins a, free a s < free a r ∧ free a t < free a r ∧
      Hplus (fair a) (restrict f r) -
        (Hplus (fair a) (restrict f s) + Hplus (fair a) (restrict f t))/2 ≤
        (15/2) * (Delta (fair a) (restrict f r) -
          (Delta (fair a) (restrict f s) + Delta (fair a) (restrict f t))/2)

theorem corrected_fair_of_drop {f : Fn a} (hf : Boolean f)
    (hg : ∀ r, GapProfile (restrict f r)) (hd : FairDrop f) : FairRestrictions (15/2) f := by
  intro r
  induction r using (measure (free a)).wf.induction with
  | h r ih =>
    rcases le_or_gt (103 * V (fair a) (restrict f r)) (50 * I (restrict f r)) with hu|hu
    · exact corrected_low (hf.restrict r) (hg r) hu
    obtain ⟨s,t,hs,ht,he⟩ := hd r hu
    have Hs := ih s hs
    have Ht := ih t ht
    unfold Bound at Hs Ht ⊢
    linarith only [he,Hs,Ht]

theorem regular_from_local {f : Fn a} (hf : Boolean f)
    (hg : ∀ r, GapProfile (restrict f r)) (hd : FairDrop f)
    (hl : LocalEstimates f regularK regularGamma) (q : Law a) :
    Hplus q f ≤ (35/4) * (D q f - V q f) := by
  apply extend_product hf _ q
  intro p hp
  obtain ⟨hloss,hpivot⟩ := hl p hp
  have H := regular_of_motion hf (flow_motion p hf hloss)
    (corrected_fair_of_drop hf hg hd) (fun r => auxiliary_of_profile (hg r))
    regular_row auxiliary_row hpivot
  rw [flow_end] at H
  exact H

theorem gates_from_local
    (hg : ∀ {a : Cube} {f : Fn a}, Threshold f → GapProfile f)
    (hd : ∀ {a : Cube} {f : Fn a}, Threshold f → FairDrop f)
    (hl : ∀ {a : Cube} {f : Fn a}, Threshold f → LocalEstimates f regularK regularGamma) :
    Single (@Threshold) (35/4) := by
  intro _ _ hf q
  exact regular_from_local hf.boolean (fun r => hg (hf.pinned r)) (hd hf) (hl hf) q

end FEI
