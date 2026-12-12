module

public import FEI.R10Base
public import FEI.GapTail

/-! Local reveal inequality from the normalized gap estimate. The zero
pivotal mass case has no gap cost and needs no normalization. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real
open scoped Classical
variable {a : Cube} {u v : Fn a}

private theorem zero_gap (ha : Ladder a) (h : SwapSlice u v) (hz : avg v - avg u = 0) :
    localGap u v = 0 := by
  have he (d : ℕ) : gapTail (diff u v) d = 0 := by
    have hh := gapTail_anti (diff u v) (Nat.zero_le d)
    rw [gapTail_zero h,hz] at hh
    exact le_antisymm hh (gapTail_nn _ _)
  simp [localGap_eq ha h,hz,he]

private theorem normalized_gap (ha : Ladder a) (h : SwapSlice u v)
    (hc : 0 < avg v - avg u) (hr : R10) :
    activation (avg u/(avg v-avg u)) * (avg v-avg u) +
    log 3 * (avg v - avg u)^2 + localGap u v ≤ log 24 * (avg v - avg u) := by
  let c := avg v - avg u
  let z := fun d => gapTail (diff u v) d / c
  have hcap (d : ℕ) (hd : d ≤ a.n) : 0 ≤ z d ∧ z d ≤ cap d := by
    exact ⟨div_nonneg (gapTail_nn _ _) hc.le,
      (div_le_iff₀ hc).mpr (gapTail_cap ha h hd)⟩
  have hs (d : ℕ) (hd : d ≤ a.n) (A : ℝ) (hA : SlopeOK d A) :
      z d ≤ 1/2^d + A*(avg u/c) := by
    apply (div_le_iff₀ hc).mpr
    have hh := gapTail_slope ha h hd hA
    rw [add_mul,mul_assoc A,div_mul_cancel₀ _ (show c ≠ 0 from hc.ne')]
    exact hh
  have he := hr (avg u/c) z a.n (div_nonneg h.low.bounds.1 hc.le) hcap hs
  have hh := mul_le_mul_of_nonneg_right he hc.le
  have hz (d : ℕ) : z d * (avg v - avg u) = gapTail (diff u v) d :=
    div_mul_cancel₀ _ hc.ne'
  rw [add_mul,add_mul,mul_assoc (log 3),hz,gapTail_end ha,sum_mul] at hh
  simp only [mul_assoc (gapJump _),hz] at hh
  have hl : log 24 = log 2 + log 12 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [localGap_eq ha h,hl]
  unfold c at hh
  linarith only [hh]

theorem SwapSlice.estimate (h : SwapSlice u v) (ha : Ladder a) (hr : R10) :
    SliceEstimate u v := by
  simp only [SliceEstimate,h.diffSq,avg_sub]
  have hc : 0 ≤ avg v - avg u := by
    rw [← avg_sub]
    exact div_nonneg (sum_nonneg fun x _ => sub_nonneg.mpr (h.mono x)) (by positivity)
  rcases hc.eq_or_lt with hz|hp
  · rw [zero_gap ha h hz.symm,sub_eq_zero.mp hz.symm,show (avg u+avg u)/2 = avg u by ring]
    linarith
  have he := normalized_gap ha h hp hr
  rw [activation_mul (avg u) hp,add_assoc (avg u) (avg u),
    show avg u + (avg v - avg u) = avg v by ring] at he
  exact he

theorem SortedGate.reveals {f : Fn a} (hf : SortedGate f) (hr : R10) : Reveals f := by
  induction hf with
  | start x hx => exact .start x hx
  | step hu _ h ih ig => exact .step ih ig (h.estimate hu.ladder hr)

end FEI
