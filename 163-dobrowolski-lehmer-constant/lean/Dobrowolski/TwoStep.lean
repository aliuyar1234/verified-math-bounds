import Dobrowolski.Weighted
import Dobrowolski.PrimePrefixes

namespace Dobrowolski.PrimeCounting

open Finset Polynomial Real OrbitDescent

noncomputable def primePrefix (s : ℕ) := (Icc 1 s).image primeAt

private theorem prefix_inj (s : ℕ) : Set.InjOn primeAt (Icc 1 s : Finset ℕ) := by
  intro i hi j hj he
  have he' := Nat.nth_injective Nat.infinite_setOfPred_prime he
  have hi' := (mem_Icc.mp hi).1
  have hj' := (mem_Icc.mp hj).1
  omega

private theorem prefix_sum (s : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ primePrefix s, f p = ∑ i ∈ Icc 1 s, f (primeAt i) :=
  sum_image (prefix_inj s)

private theorem prefix_card (s : ℕ) : (primePrefix s).card = s := by
  rw [primePrefix,card_image_of_injOn (prefix_inj s)]
  simp

/-- Two nested prime prefixes receive multiplicities two and one. The
inequality is for the actual measure, at every pair of prefix sizes. -/
theorem two_step_determinant {z : K} (hi : IsIntegral ℤ z) (hz : z ≠ 0)
    (hs : PowerSeparated (minpoly ℤ z)) {s t k : ℕ} (hst : s ≤ t) (hk : 0 < k) :
    let S : ℝ := k+s+t
    let Q : ℝ := (k:ℝ)^2+3*s+t
    let H : ℝ := k+prefixWeight s+prefixWeight t
    2*k*(prefixLog s+prefixLog t)-Q*(log (minpoly ℤ z).natDegree+log S) ≤
      2*S*H*log (mahlerMeasure (minpoly ℤ z)) := by
  classical
  let A := primePrefix s
  let B := primePrefix t
  let w (p : ℕ) := if p ∈ A then 2 else 1
  have hsub : A ⊆ B := image_subset_image (Icc_subset_Icc_right hst)
  have he (f : ℕ → ℝ) :
      ∑ p ∈ B, (if p ∈ A then f p else 0) = ∑ p ∈ A, f p := by
    rw [← sum_filter]
    congr 1
    ext x
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hsub h,h⟩⟩
  have hw (f : ℕ → ℝ) : ∑ p ∈ B, (w p:ℝ)*f p = (∑ p ∈ A, f p)+(∑ p ∈ B, f p) := by
    rw [← he,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases h : p ∈ A <;> simp [w,h]; ring
  have hw₁ : ∑ p ∈ B, (w p:ℝ) = (s:ℝ)+t := by
    simpa [A,B,prefix_card] using hw (fun _ => 1)
  have hw₂ : ∑ p ∈ B, (w p:ℝ)^2 = 3*(s:ℝ)+t := by
    have hh : ∑ p ∈ B, (w p:ℝ)^2 = ∑ p ∈ B, ((if p ∈ A then (3:ℝ) else 0)+1) := by
      apply sum_congr rfl
      intro p _
      by_cases h : p ∈ A <;> norm_num [w,h]
    rw [hh,sum_add_distrib,he (fun _ => 3)]
    simp [A,B,prefix_card,mul_comm]
  have hmass : ∑ p ∈ B, (w p:ℝ)*p = prefixWeight s+prefixWeight t :=
    (hw (fun p => (p:ℝ))).trans (congrArg₂ (·+·) (prefix_sum s _) (prefix_sum t _))
  have hlog : ∑ p ∈ B, (w p:ℝ)*log p = prefixLog s+prefixLog t :=
    (hw (fun p => log p)).trans (congrArg₂ (·+·) (prefix_sum s _) (prefix_sum t _))
  have hp (p : ℕ) (h : p ∈ B) : p.Prime := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact Nat.prime_nth_prime _
  have h := weighted_prime_determinant hi hz hs B k w hk hp
  dsimp only at h ⊢
  rw [hw₁,hw₂,hmass,hlog] at h
  simpa only [add_assoc] using h

end Dobrowolski.PrimeCounting
