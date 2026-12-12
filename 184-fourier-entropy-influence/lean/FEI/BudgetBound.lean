module

public import FEI.GapBudget

/-! Interpolate the common affine bound at the two ends of the interval
and account for the choice of stopping time in the gap recurrence. -/
@[expose] public section
noncomputable section
namespace FEI.Gap
open Finset Real

private theorem mix_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {v w s t : ℕ}
    (hv : v ≤ s) (hw : w ≤ t) : mix a b v w ≤ mix a b s t :=
  add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) ha)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) hb)

private theorem mass_bound {x a b : ℝ} {k v w d : ℕ} {u : ℕ → ℝ} {r : Cell}
    (hs : a+b = 1) (hx : k ≠ 0 → x ≤ mix a b v w / 1000)
    (hc : u d ≤ cap d) (hl : ∀ A : ℝ, SlopeOK d A → u d ≤ 1/2^d + A*x)
    (hr : Valid d r) :
    u d ≤ mix a b (mass r k v) (mass r k w) / 1000000000000 := by
  by_cases h : line r k = true
  · have hk : k ≠ 0 := by
      intro hk
      simp [line,hk] at h
    apply (hl _ hr.2.2.1).trans
    apply (add_le_add hr.2.1 (mul_le_mul_of_nonneg_left (hx hk) hr.2.2.1.1)).trans
    simp only [mass,h,ite_true,mix]
    push_cast
    linarith only [congrArg (fun z : ℝ => z * r.intercept) hs]
  apply (hc.trans hr.1).trans
  simp only [mass,ite_eq_right h,mix]
  push_cast
  linarith only [congrArg (fun z : ℝ => z * r.ceiling) hs]

private theorem weighted_bound {u j a b : ℝ} {v w c : ℕ} (hu : 0 ≤ u)
    (hm : u ≤ mix a b v w / 1000000000000) (hj : j ≤ (c:ℝ)/1000000000) :
    j * u ≤ mix a b (c*v) (c*w) / 1000000000000000000000 := by
  apply (mul_le_mul hj hm hu (by positivity)).trans
  unfold mix
  push_cast
  exact le_of_eq (by ring)

private theorem mix_add (a b : ℝ) (v w s t : ℕ) :
    mix a b (v+s) (w+t) / 1000000000000000000000 =
      mix a b v w / 1000000000000000000000 + mix a b s t / 1000000000000000000000 := by
  unfold mix
  push_cast
  ring

private theorem prefix_step (u : ℕ → ℝ) {d : ℕ} (hd : 1 ≤ d) :
    prefixSum u d = prefixSum u (d-1) + gapJump d * u d := by
  obtain ⟨j,rfl⟩ : ∃ j, d = j+1 := ⟨d-1, by omega⟩
  rw [prefixSum,prefixSum,sum_range_succ,Nat.add_sub_cancel]

theorem cost_bound {x a b : ℝ} {k v w : ℕ} {u : ℕ → ℝ} {m : ℕ}
    (hcap : cap 1023 ≤ 1/40) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1)
    (hx : k ≠ 0 → x ≤ mix a b v w / 1000) (hm : 2 ≤ m)
    (hc : ∀ d ≤ m, 0 ≤ u d ∧ u d ≤ cap d)
    (hl : ∀ d ≤ m, ∀ A : ℝ, SlopeOK d A → u d ≤ 1/2^d + A*x)
    {d : ℕ} {rs : List Cell} (hr : ValidFrom d rs) (hd : 1 ≤ d) (hd' : d ≤ m) :
    log 3 * u m + prefixSum u m ≤ prefixSum u (d-1) +
      mix a b (budget k v d rs) (budget k w d rs) / 1000000000000000000000 := by
  induction rs generalizing d with
  | nil =>
    rw [ValidFrom] at hr
    subst d
    have H := gapJump_tail (n := 1023) (by norm_num) (by omega : 1023 ≤ m) u hc
    change log 3 * u m + prefixSum u m ≤ 3 * cap 1023 + prefixSum u 1023 at H
    rw [budget,budget,mix,show 1024-1 = (1023:ℕ) by rfl]
    push_cast
    linarith only [H,hcap,hs]
  | cons r rs ih =>
    rw [ValidFrom] at hr
    have h := mass_bound hs hx (hc _ hd').2 (hl _ hd') hr.1
    have hj := weighted_bound (hc _ hd').1 h hr.1.2.2.2
    have hp := prefix_step u hd
    let rest (z : ℕ) := max (if d = 1 then 0 else 1098612289 * mass r k z)
      (budget k z (d+1) rs)
    rw [budget,budget]
    change _ ≤ prefixSum u (d-1) + mix a b
      (r.jump * mass r k v + rest v) (r.jump * mass r k w + rest w) / 1000000000000000000000
    rw [mix_add]
    rcases hd'.eq_or_lt with he|he
    · subst m
      have ht (z : ℕ) : 1098612289 * mass r k z ≤ rest z := by
        unfold rest
        rw [ite_eq_right (by omega : d ≠ 1)]
        exact le_max_left _ _
      have hb₀ : log 3 ≤ ((1098612289 : ℕ) : ℝ) / 1000000000 := by
        push_cast
        linarith only [log_three_lt_d9]
      have hstop := (weighted_bound (hc _ le_rfl).1 h hb₀).trans
        (div_le_div_of_nonneg_right (mix_le ha hb (ht v) (ht w)) (by norm_num))
      linarith only [hp,hj,hstop]
    have ht (z : ℕ) : budget k z (d+1) rs ≤ rest z := le_max_right _ _
    have htail := ih hr.2 (by omega) he
    rw [Nat.add_sub_cancel] at htail
    have hcont := div_le_div_of_nonneg_right (mix_le ha hb (ht v) (ht w))
      (show (0:ℝ) ≤ 1000000000000000000000 by norm_num)
    linarith only [hp,hj,htail,hcont]

end FEI.Gap
