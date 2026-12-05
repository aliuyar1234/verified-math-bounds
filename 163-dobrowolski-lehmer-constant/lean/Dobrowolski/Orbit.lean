import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.Ring

namespace Dobrowolski

/-- Distinct positive exponents of a nontorsion element cannot be conjugate
under a multiplicative map which returns that element to itself after k steps. -/
theorem exponents_eq_of_periodic_conjugates {K : Type*} [Field K]
    (σ : K →* K) {z : K} (hz : z ≠ 0) (hnt : ∀ n : ℕ, 0 < n → z^n ≠ 1)
    {a b k : ℕ} (hk : k ≠ 0) (hperiod : σ^[k] z = z) (hab : z^a = (σ z)^b) :
    a = b := by
  have iter (n : ℕ) : z^(a^n) = (σ^[n] z)^(b^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc z^(a^(n+1)) = (z^(a^n))^a := by rw [pow_succ a n, pow_mul]
        _ = ((σ^[n] z)^a)^(b^n) := by rw [ih, ← pow_mul, ← pow_mul, Nat.mul_comm]
        _ = ((σ^[n] (σ z))^b)^(b^n) := by
          rw [← iterate_map_pow, hab, iterate_map_pow]
        _ = (σ^[n+1] z)^(b^(n+1)) := by
          rw [Function.iterate_succ_apply, ← pow_mul, pow_succ b n, Nat.mul_comm]
  let u := Units.mk0 z hz
  have hu : orderOf u = 0 := orderOf_eq_zero_iff'.mpr (fun n hn he =>
    hnt n hn (congrArg (fun y : Kˣ => (y : K)) he))
  have hpow := iter k
  rw [hperiod] at hpow
  exact Nat.pow_left_injective hk (pow_inj_iff_of_orderOf_eq_zero hu |>.mp
    (Units.ext (show z^(a^k) = z^(b^k) from hpow)))

/-- A common power of the product of a torsion class is the same power of
the representative raised to the class size. -/
theorem class_product_power {K : Type*} [CommMonoid K] (s : Multiset K) (z : K)
    (hc : ∀ w ∈ s, ∃ n : ℕ, 0 < n ∧ w^n = z^n) :
    ∃ k : ℕ, 0 < k ∧ s.prod^k = z^(s.card*k) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | cons w s ih =>
    obtain ⟨n,hn,hw⟩ := hc w (by simp)
    obtain ⟨k,hk,hprod⟩ := ih (fun v hv => hc v (by simp [hv]))
    refine ⟨n*k, Nat.mul_pos hn hk, ?_⟩
    rw [Multiset.prod_cons, Multiset.card_cons, mul_pow, pow_mul w, hw,
      show s.prod^(n*k) = (s.prod^k)^n by rw [← pow_mul, Nat.mul_comm], hprod,
      ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring

/-- Two classes of the same positive size with equal products have
representatives whose quotient is torsion. -/
theorem torsion_of_equal_class_products {K : Type*} [CommMonoid K]
    (s t : Multiset K) (z w : K) (hs : 0 < s.card) (hst : s.card = t.card)
    (hprod : s.prod = t.prod)
    (hz : ∀ v ∈ s, ∃ k : ℕ, 0 < k ∧ v^k = z^k)
    (hw : ∀ v ∈ t, ∃ k : ℕ, 0 < k ∧ v^k = w^k) :
    ∃ n : ℕ, 0 < n ∧ z^n = w^n := by
  obtain ⟨a,ha,ha'⟩ := class_product_power s z hz
  obtain ⟨b,hb,hb'⟩ := class_product_power t w hw
  refine ⟨s.card*a*b, Nat.mul_pos (Nat.mul_pos hs ha) hb, ?_⟩
  calc z^(s.card*a*b) = (s.prod^a)^b := by rw [pow_mul, ha']
    _ = (t.prod^b)^a := by rw [hprod, ← pow_mul, ← pow_mul, Nat.mul_comm a b]
    _ = w^(s.card*a*b) := by rw [hb', ← pow_mul, ← hst]; congr 1; ring

/-- Forming a product within one torsion class preserves the contribution
of that class to the Mahler measure. -/
theorem class_mahler_factor (s : Multiset ℂ) {z : ℂ} (hz : z ≠ 0)
    (hc : ∀ w ∈ s, ∃ n : ℕ, 0 < n ∧ (w/z)^n = 1) :
    max 1 ‖s.prod‖ = (s.map (fun w => max 1 ‖w‖)).prod := by
  have hn (w : ℂ) (hw : w ∈ s) : ‖w‖ = ‖z‖ := by
    obtain ⟨n,hn,h⟩ := hc w hw
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hz)] at h
    apply (pow_left_inj₀ (norm_nonneg w) (norm_nonneg z) hn.ne').mp
    simpa only [norm_pow] using congrArg norm h
  have hnorm : ‖s.prod‖ = ‖z‖^s.card := by
    have hm : s.map (fun v => ‖v‖) = s.map (fun _ => ‖z‖) :=
      Multiset.map_congr rfl hn
    calc ‖s.prod‖ = (s.map (fun v => ‖v‖)).prod := map_multiset_prod (normHom : ℂ →*₀ ℝ) s
      _ = _ := by rw [hm, Multiset.map_const', Multiset.prod_replicate]
  have hmap : s.map (fun w => max 1 ‖w‖) = s.map (fun _ => max 1 ‖z‖) :=
    Multiset.map_congr rfl (fun w hw => by rw [hn w hw])
  rw [hnorm, hmap, Multiset.map_const', Multiset.prod_replicate]
  rcases le_total 1 ‖z‖ with h | h
  · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
  · rw [max_eq_left h, max_eq_left (pow_le_one₀ (norm_nonneg _) h), one_pow]

end Dobrowolski
