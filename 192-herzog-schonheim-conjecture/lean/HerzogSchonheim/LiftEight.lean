module

public import HerzogSchonheim.LiftRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The eight-point obstruction with an additional charge at fifty-six -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {n p : ℕ}

def FifthPrice (n : ℕ) (D M : Finset ℕ) (β : ℚ) : Prop :=
  density (theta n) D id + 59/50 * density (theta n) M id + (17/5600+3/10000) ≤
    3/4 * rate n * (1 + 59/50 * β)

def EnrichedPrice (n : ℕ) (D M E : Finset ℕ) (β γ ξ : ℚ) : Prop :=
  density (theta n) D id + 101/100 * density (theta n) M id +
    17/100 * density (theta n) E id + 3/10000 ≤ 3/4 * rate n * (1 + 101/100 * β + 11/100 * γ + 3/50 * ξ)

namespace Fifth
variable (W : Fifth n p)
include W

theorem close {D M : Finset ℕ} {β a b v : ℚ}
    (hd : density (theta n) D id ≤ a) (hm : density (theta n) M id ≤ b)
    (hv : v ≤ β) (h0 : 0 ≤ β)
    (h : a + 59/50*b + (17/5600+3/10000) ≤ 24/145*(1+59/50*v)) : FifthPrice n D M β := by
  unfold FifthPrice
  linarith only [hd,hm,hv,h,W.rate_lb,mul_le_mul_of_nonneg_right W.rate_lb h0]


theorem augment {D M E : Finset ℕ} {β γ ξ : ℚ} (h : FifthPrice n D M β)
    (hv : β ≤ γ) (hx : γ ≤ ξ) (he : ∀ d ∈ E, d ∈ M ∨ 56 ∣ d) (hd : ∀ d ∈ E, 0 < d) :
    EnrichedPrice n D M E β γ ξ := by
  have hh : density (theta n) E id ≤ density (theta n) M id + 1/56 := by
    have hu := W.scheme.2 _ ((by decide : 56 ∣ 210^8).trans W.pad)
    rw [one_div,← show wt (theta n) 56 = (56:ℚ)⁻¹ by simpa using hu.2,
      ← prob_pass hu.1,density,density,← avg_add]
    apply avg_mono
    intro x
    have hc : (∃ d ∈ E, Pass (theta n) (id d) x) →
        (∃ d ∈ M, Pass (theta n) (id d) x) ∨ Pass (theta n) 56 x := by
      rintro ⟨d,hD,hx⟩
      rcases he _ hD with hm | hm
      · exact .inl ⟨d,hm,hx⟩
      exact .inr (pass_dvd (by decide) (hd _ hD) hm x hx)
    refine (flag_mono hc).trans ?_
    generalize (∃ d ∈ M, Pass (theta n) (id d) x) = H
    generalize (Pass (theta n) 56 x) = K
    by_cases h : H <;> by_cases k : K <;> simp [h,k,flag]
  unfold FifthPrice at h
  unfold EnrichedPrice
  have hr : 0 ≤ rate n := by linarith [W.rate_lb]
  linarith only [h,hh,mul_le_mul_of_nonneg_left hx hr,mul_le_mul_of_nonneg_left hv (show 0 ≤ rate n by linarith [W.rate_lb])]

set_option maxHeartbeats 15000000 in
theorem eight_rows {D M E : Finset ℕ} {β γ ξ : ℚ} (h0 : 0 ≤ β) (h1 : β ≤ γ) (h2 : γ ≤ ξ)
    (hD : ∀ d ∈ D, d ∈ M ∨ 8 ∣ d)
    (hd : ∀ d ∈ D, 0 < d)
    (hE : ∀ d ∈ E, d ∈ M ∨ 56 ∣ d) (he : ∀ d ∈ E, 0 < d)
    (hM : ∀ d ∈ M, d ∣ n ∧ 14 ∣ d ∧ 7 * (d:ℚ)⁻¹ ≤ β)
    (hh98 : 98 ∈ M → 1/2 ≤ γ) (hh70 : 70 ∈ M → 1/2 ≤ ξ) : EnrichedPrice n D M E β γ ξ := by
  have step (A miss : List ℕ) (m : ℕ) (v w z : ℚ) (hv : v ≤ β) (hw : w ≤ γ) (hz : z ≤ ξ)
      (hl : ∀ d ∈ M, m ≤ d) (ho : ∀ d ∈ M, d ∉ miss)
      (h : OverlapCheck A [14] ∧ OverlapCheck (8::A) [8,14] ∧ OverlapCheck (56::A) [56,14] ∧
        branch A miss [2,3,5,7] m 8 14 = true)
      (hc : upper (8::A) [8,14] + 101/100 * upper A [14] + 17/100 * upper (56::A) [56,14] + 3/10000 ≤
        24/145*(1+101/100*v+11/100*w+3/50*z)) : EnrichedPrice n D M E β γ ξ := by
    have hm := W.omitted (D := M) h.1 h.2.2.2
      (fun d h => ⟨(hM d h).1,(hM d h).2.1,hl d h,ho d h⟩)
    have hM' := W.computed h.1 hm
    have hD' := W.adjoin (D := D) h.2.1 (fun d h => (hD d h).imp_right
      fun ha x => pass_dvd (by decide) (hd d h) ha x) hm
    have hE' := W.adjoin (D := E) h.2.2.1 (fun d h => (hE d h).imp_right
      fun ha x => pass_dvd (by decide) (he d h) ha x) hm
    unfold EnrichedPrice
    linarith only [hD',hM',hE',hv,hw,hz,hc,W.rate_lb,mul_le_mul_of_nonneg_right W.rate_lb h0,
      mul_le_mul_of_nonneg_right W.rate_lb (h0.trans h1),
      mul_le_mul_of_nonneg_right W.rate_lb (h0.trans (h1.trans h2))]
  have lo (d : ℕ) (h : d ∈ M) : 14 ≤ d :=
    Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (hM d h).1 W.pos) (hM d h).2.1
  have div (d : ℕ) (h : d ∈ M) := (hM d h).2.1
  have hm (d : ℕ) (h : d ∈ M) := (hM d h).2.2

  have no98 (hh : 98 ∉ M) (d : ℕ) (h : d ∈ M) : d ∉ [98] := by
    simpa using (show d ≠ 98 from fun e => hh (e ▸ h))
  have no70 (hh : 98 ∉ M) (hk : 70 ∉ M) (d : ℕ) (h : d ∈ M) : d ∉ [70,98] := by
    simp [show d ≠ 98 from fun e => hh (e ▸ h),show d ≠ 70 from fun e => hk (e ▸ h)]
  by_cases h14 : 14 ∈ M
  · exact step [14] [] 14 _ _ _ (hm _ h14) ((hm _ h14).trans h1) (((hm _ h14).trans h1).trans h2) lo (by simp)
        (by decide +kernel) (by decide +kernel)
  have lo28 (d : ℕ) (h : d ∈ M) : 28 ≤ d := by
    have := lo d h
    have := div d h
    have : d ≠ 14 := fun e => h14 (e ▸ h)
    omega
  by_cases h28 : 28 ∈ M
  · by_cases hh : 98 ∈ M
    · exact step [28, 42, 98] [] 28 _ _ _ (hm _ h28) (hh98 hh) ((hh98 hh).trans h2) lo28 (by simp)
        (by decide +kernel) (by decide +kernel)
    exact step [28, 42, 686] [98] 28 _ _ _ (hm _ h28) ((hm _ h28).trans h1) (((hm _ h28).trans h1).trans h2) lo28 (no98 hh)
        (by decide +kernel) (by decide +kernel)
  have lo42 (d : ℕ) (h : d ∈ M) : 42 ≤ d := by
    have := lo28 d h
    have := div d h
    have : d ≠ 28 := fun e => h28 (e ▸ h)
    omega
  by_cases h42 : 42 ∈ M
  · by_cases hh : 98 ∈ M
    · exact step [42, 56, 70, 98] [] 42 _ _ _ (hm _ h42) (hh98 hh) ((hh98 hh).trans h2) lo42 (by simp)
        (by decide +kernel) (by decide +kernel)
    by_cases hk : 70 ∈ M
    · exact step [42, 56, 70, 196, 686] [98] 42 _ _ _ (hm _ h42) ((hm _ h42).trans h1) (hh70 hk) lo42 (no98 hh)
        (by decide +kernel) (by decide +kernel)
    exact step [42, 56, 196, 686] [70, 98] 42 _ _ _ (hm _ h42) ((hm _ h42).trans h1) (((hm _ h42).trans h1).trans h2) lo42 (no70 hh hk)
        (by decide +kernel) (by decide +kernel)
  have lo56 (d : ℕ) (h : d ∈ M) : 56 ≤ d := by
    have := lo42 d h
    have := div d h
    have : d ≠ 42 := fun e => h42 (e ▸ h)
    omega
  by_cases h56 : 56 ∈ M
  · by_cases hh : 98 ∈ M
    · exact step [56, 70, 84, 98, 126] [] 56 _ _ _ (hm _ h56) (hh98 hh) ((hh98 hh).trans h2) lo56 (by simp)
        (by decide +kernel) (by decide +kernel)
    exact step [56, 70, 84, 126, 196, 294, 686] [98] 56 _ _ _ (hm _ h56) ((hm _ h56).trans h1) (((hm _ h56).trans h1).trans h2) lo56 (no98 hh)
        (by decide +kernel) (by decide +kernel)
  have lo70 (d : ℕ) (h : d ∈ M) : 70 ≤ d := by
    have := lo56 d h
    have := div d h
    have : d ≠ 56 := fun e => h56 (e ▸ h)
    omega
  by_cases h70 : 70 ∈ M
  · by_cases hh : 98 ∈ M
    · exact step [70, 84, 98, 112, 126] [] 70 _ _ _ (hm _ h70) (hh98 hh) ((hh98 hh).trans h2) lo70 (by simp)
        (by decide +kernel) (by decide +kernel)
    exact step [70, 84, 112, 126, 196, 294, 686] [98] 70 _ _ _ (hm _ h70) ((hm _ h70).trans h1) (((hm _ h70).trans h1).trans h2) lo70 (no98 hh)
        (by decide +kernel) (by decide +kernel)
  have lo84 (d : ℕ) (h : d ∈ M) : 84 ≤ d := by
    have := lo70 d h
    have := div d h
    have : d ≠ 70 := fun e => h70 (e ▸ h)
    omega
  by_cases h84 : 84 ∈ M
  · exact step [84, 98, 112, 126, 140] [] 84 _ _ _ (hm _ h84) ((hm _ h84).trans h1) (((hm _ h84).trans h1).trans h2) lo84 (by simp)
        (by decide +kernel) (by decide +kernel)
  have lo98 (d : ℕ) (h : d ∈ M) : 98 ≤ d := by
    have := lo84 d h
    have := div d h
    have : d ≠ 84 := fun e => h84 (e ▸ h)
    omega
  by_cases h98 : 98 ∈ M
  · exact step [98, 112, 126, 140, 168, 210] [] 98 _ _ _ (hm _ h98) ((hm _ h98).trans h1) (((hm _ h98).trans h1).trans h2) lo98 (by simp)
        (by decide +kernel) (by decide +kernel)
  have lo112 (d : ℕ) (h : d ∈ M) : 112 ≤ d := by
    have := lo98 d h
    have := div d h
    have : d ≠ 98 := fun e => h98 (e ▸ h)
    omega
  by_cases h112 : 112 ∈ M
  · exact step [112, 126, 140, 168, 196, 210, 294, 686] [] 112 _ _ _ (hm _ h112) ((hm _ h112).trans h1) (((hm _ h112).trans h1).trans h2) lo112 (by simp)
        (by decide +kernel) (by decide +kernel)
  have lo126 (d : ℕ) (h : d ∈ M) : 126 ≤ d := by
    have := lo112 d h
    have := div d h
    have : d ≠ 112 := fun e => h112 (e ▸ h)
    omega
  by_cases h126 : 126 ∈ M
  · exact step [126, 140, 168, 196, 210, 224, 294, 686] [] 126 _ _ _ (hm _ h126) ((hm _ h126).trans h1) (((hm _ h126).trans h1).trans h2) lo126 (by simp)
        (by decide +kernel) (by decide +kernel)
  have lo140 (d : ℕ) (h : d ∈ M) : 140 ≤ d := by
    have := lo126 d h
    have := div d h
    have : d ≠ 126 := fun e => h126 (e ▸ h)
    omega
  exact step [140, 168, 196, 210, 224, 252, 294, 378, 686] [] 140 _ _ _ h0 (h0.trans h1) ((h0.trans h1).trans h2) lo140 (by simp)
        (by decide +kernel) (by decide +kernel)

end Fifth
end HerzogSchonheim.Exponents
