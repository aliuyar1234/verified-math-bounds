module

public import HerzogSchonheim.OuterBounds
import Mathlib.Tactic.Linarith

/-! # Exact arithmetic for a disjoint packing with marked indices -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle
open Finset Subgroup Table
open scoped Classical Pointwise
variable {n p : ℕ} {D M : Finset ℕ} {β : ℚ}

structure Data (D M : Finset ℕ) (β : ℚ) : Prop where
  sub : M ⊆ D
  pos : ∀ d ∈ D, 0 < d
  support : ∀ d ∈ D, ∀ q : ℕ, q.Prime → q ∣ d → q ∈ [2,3,5,7]
  shared : ∀ d ∈ D, ∀ e ∈ D, ∃ q ∈ [2,3,5,7], q ∣ d ∧ q ∣ e
  witness : ∀ d ∈ M, 7 * (d:ℚ)⁻¹ ≤ β

def ceiling (a : Bool) : ℚ := 6/35 - 83/1000 * (8/35) * (if a then 5/28 else 1)

def Cost (n : ℕ) (a : Bool) (D M : Finset ℕ) (β : ℚ) : Prop :=
  density (theta n) D id + 3/4 * density (theta n) M id ≤ ceiling a + 3/4 * (6/35 * β)

noncomputable def test (a : Bool) (b : ℚ) (L S : List ℕ) : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => false
  | m, (t,R)::u =>
    (S.all fun r => decide (0 < r) && branch R [] [2,3,5,7] m 9 r) &&
    decide (fourAmount (if a then L ++ R else L) + 3/4 * fourAmount R ≤
      ceiling a + 3/4 * (6/35 * (if t = 0 then b else 7*(t:ℚ)⁻¹))) &&
    (if t = 0 then true else test a b L S (t+1) u)

theorem calculated (h : Last n p) (L : List ℕ) (ht : ∀ d ∈ D, ∃ r ∈ L, Implies (theta n) d r) :
    density (theta n) D id ≤ fourAmount L := by
  refine le_trans ?_ (four_amount h L)
  apply avg_mono
  intro x
  apply flag_mono
  rintro ⟨d,hd,hx⟩
  obtain ⟨r,hr,hu⟩ := ht d hd
  exact ⟨r,List.mem_toFinset.mpr hr,hu x hx⟩

theorem test_sound (h : Last n p) (W : Data D M β) {b : ℚ} (hb : b ≤ β)
    {a : Bool} {L S : List ℕ} {m : ℕ} {T : List (ℕ × List ℕ)}
    (ht : test a b L S m T = true)
    (hu : ∀ d ∈ D, (a = true ∧ d ∈ M) ∨ ∃ r ∈ L, Implies (theta n) d r)
    (hs : ∀ d ∈ M, ByList S d) (hm : ∀ d ∈ M, m ≤ d) : Cost n a D M β := by
  induction T generalizing m with
  | nil => simp [test] at ht
  | cons z T ih =>
    obtain ⟨t,R⟩ := z
    rw [test,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨he,hc⟩,ht⟩ := ht
    have hh (d : ℕ) (hd : d ∈ M) : ∃ r ∈ R, Implies (theta n) d r := by
      obtain ⟨r,hr,hrd⟩ := hs d hd
      have hf := List.all_eq_true.mp he _ hr
      rw [Bool.and_eq_true] at hf
      obtain ⟨hp,hq⟩ := hf
      exact branch_sound (of_decide_eq_true hp) hq (W.support _ (W.sub hd))
        (hm d hd) (by simp) (W.pos _ (W.sub hd)) hrd
    have hM := calculated h R hh
    have hD : density (theta n) D id ≤ fourAmount (if a then L ++ R else L) := by
      apply calculated h
      intro d hd
      rcases hu d hd with ⟨ha,hmd⟩|⟨r,hr,hi⟩
      · obtain ⟨r,hr,hi⟩ := hh _ hmd
        exact ⟨r,by simp [ha,hr],hi⟩
      exact ⟨r,by split <;> simp [hr],hi⟩
    by_cases h0 : t = 0
    · rw [ite_eq_left h0] at hc
      unfold Cost
      linarith only [hc,hM,hD,hb]
    rw [ite_eq_right h0] at ht hc
    by_cases hv : ∃ d ∈ M, d ≤ t
    · obtain ⟨d,hd,hdt⟩ := hv
      have hh := (mul_le_mul_of_nonneg_left (inv_anti₀ (Nat.cast_pos.mpr (W.pos _ (W.sub hd)))
        (Nat.cast_le.mpr hdt)) (by norm_num : (0:ℚ) ≤ 7)).trans (W.witness _ hd)
      unfold Cost
      linarith only [hc,hM,hD,hh]
    exact ih ht (fun d hd => Nat.lt_of_not_ge (fun e => hv ⟨d,hd,e⟩))

end HerzogSchonheim.Exponents.Middle

