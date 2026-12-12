import FugledeCyclic.TwoPrimeStructure
import FugledeCyclic.PureTransfer

namespace FugledeCyclic
open Finset
variable {N M p q n a r : ℕ} [NeZero N] [NeZero M] {A D : Finset (ZMod N)}

/-- In a two-prime group, a tile vanishes at a nonzero frequency whenever its
partner is nonvanishing at both pure components. The same multipliers P,Q
can be retained as the ambient order decreases. -/
def MixedRule (N P Q : ℕ) [NeZero N] : Prop :=
  ∀ A D : Finset (ZMod N), TilesWith N A D → ∀ y : ZMod N, y ≠ 0 →
    (∑ d ∈ D, charPair N d (P • y)) ≠ 0 → (∑ d ∈ D, charPair N d (Q • y)) ≠ 0 →
    ∑ x ∈ A, charPair N x y = 0

theorem mixed_step (hp : p.Prime) (hq : q.Prime) (hN : N ∣ p^n*q^a)
    (he : N = r*M) (hc : r.Coprime (p^n) ∨ r.Coprime (q^a))
    (hf : Fixed r A ∨ Fixed r D) (ih : MixedRule M (p^n) (q^a))
    (h : TilesWith N A D) (y : ZMod N) (hy : y ≠ 0)
    (hP : ∑ d ∈ D, charPair N d (p^n • y) ≠ 0)
    (hQ : ∑ d ∈ D, charPair N d (q^a • y) ≠ 0) : ∑ x ∈ A, charPair N x y = 0 := by
  have hd : M ∣ N := by rw [he]; exact dvd_mul_left ..
  by_cases hz : red M y = 0
  · have hh : addOrderOf y ∣ r := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero,← up_red he,hz]
      simp [up]
    rcases hc with hc|hc
    · exact h.vanish_of_order_coprime hy (hc.of_dvd_left hh) hP
    · exact h.vanish_of_order_coprime hy (hc.of_dvd_left hh) hQ
  rcases hf with ⟨b,hb⟩|⟨b,hb⟩
  · apply (fixed_vanish he hb y).mp
    apply ih _ _ (h.lower_fixed he hb 0) _ hz
    · rw [← red_smul hd]
      exact h.transfer_pure he hb _ hq (order_other_component hN y) hP
    · rw [← red_smul hd]
      exact h.transfer_pure he hb _ hp (order_other_component (hN.trans (dvd_of_eq (mul_comm ..))) y) hQ
  · apply fibers_vanish he
    intro c
    apply ih _ _ (h.symm.lower_fixed he hb c).symm _ hz
    · rw [← red_smul hd,ne_eq,fixed_vanish he hb]; exact hP
    · rw [← red_smul hd,ne_eq,fixed_vanish he hb]; exact hQ

theorem two_prime_mixed (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hN : N ∣ p^n*q^a) : MixedRule N (p^n) (q^a) := by
  revert hN
  revert ‹NeZero N›
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hne hN A D h y hy hP hQ
    by_cases hpn : p ∣ N
    · by_cases hqn : q ∣ N
      · have hc := (Nat.coprime_primes hp hq).mpr hpq
        have step (r : ℕ) (hr : r.Prime) (hrn : r ∣ N)
            (hu : r.Coprime (p^n) ∨ r.Coprime (q^a))
            (hf : Fixed r A ∨ Fixed r D) : ∑ x ∈ A, charPair N x y = 0 := by
          have he := (Nat.mul_div_cancel' hrn).symm
          have : NeZero (N/r) := ⟨right_ne_zero_of_mul (he ▸ NeZero.ne N : r*(N/r) ≠ 0)⟩
          have hl := Nat.div_lt_self (NeZero.pos N) hr.one_lt
          exact mixed_step hp hq hN he hu hf
            (ih _ hl ((Nat.div_dvd_of_dvd hrn).trans hN)) h y hy hP hQ
        rcases h.two_prime_fixed hp hq hpn hqn hN with hf|hf
        · exact step p hp hpn (Or.inr (hc.pow_right _)) hf
        · exact step q hq hqn (Or.inl (hc.symm.pow_right _)) hf
      · have hc := (hq.coprime_iff_not_dvd.mpr hqn).symm.pow_right a
        exact h.vanish_of_order_coprime hy (hc.of_dvd_left (order_dvd_N _)) hQ
    · have hc := (hp.coprime_iff_not_dvd.mpr hpn).symm.pow_right n
      exact h.vanish_of_order_coprime hy (hc.of_dvd_left (order_dvd_N _)) hP

end FugledeCyclic
