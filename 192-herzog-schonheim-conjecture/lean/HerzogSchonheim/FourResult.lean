module

public import HerzogSchonheim.FourKernel
public import HerzogSchonheim.ThetaDescent
public import HerzogSchonheim.SmallSeries
public import HerzogSchonheim.Residual

/-! # The four-prime theorem away from seven for the checked quotient factors -/

public section
namespace HerzogSchonheim
open Finset
open scoped Classical
universe u v
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]

theorem four_series {p : ℕ} (hn : (Nat.card G).primeFactors.card ≤ 4)
    (hp : Largest p (Nat.card G)) (hp11 : 11 ≤ p)
    (hs : SmallSeries false (G ⧸ primeKernel p G)) (hc : 2 ≤ Fintype.card ι)
    (H : ι → Subgroup G) (g : ι → G) (P : IsPartition H g) : Repeated H := by
  refine repeated_iff.mpr fun hi => ?_
  let := Fintype.ofFinite G
  let N := primeKernel p G
  let := Fintype.ofFinite (G ⧸ N)
  have h30 := P.contains_thirty hc hi (by omega)
  have h7 : ¬7 ∣ Nat.card G := by
    intro h
    have hu : ({2,3,5,7,p} : Finset ℕ) ⊆ (Nat.card G).primeFactors :=
      insert_subset (Nat.prime_two.mem_primeFactors (dvd_trans (by decide) h30) Nat.card_pos.ne')
        (insert_subset (Nat.prime_three.mem_primeFactors (dvd_trans (by decide) h30) Nat.card_pos.ne')
        (insert_subset ((by decide : Nat.Prime 5).mem_primeFactors (dvd_trans (by decide) h30)
          Nat.card_pos.ne') (insert_subset ((by decide : Nat.Prime 7).mem_primeFactors h Nat.card_pos.ne')
          (singleton_subset_iff.mpr hp.1))))
    have he : ({2,3,5,7,p} : Finset ℕ).card = 5 := by
      simp [show 2 ≠ p by omega,show 3 ≠ p by omega,show 5 ≠ p by omega,show 7 ≠ p by omega]
    have := (card_le_card hu).trans hn
    omega
  let n := Nat.card G ^ 8
  have he : n.primeFactors = (Nat.card G).primeFactors := Nat.primeFactors_pow _ (by decide)
  have hd : Nat.card G ∣ n := dvd_pow_self _ (by decide : 8 ≠ 0)
  have hn' : 0 < n := pow_pos Nat.card_pos _
  have h10 : 10 ∣ n := (dvd_trans (by decide : 10 ∣ 30) h30).trans hd
  have hp' := Nat.prime_of_mem_primeFactors hp.1
  have B : Exponents.Comparison.{u,v} (Exponents.theta n) (fun _ : Subgroup (G ⧸ N) => 1) :=
    SmallSeries.bound hs hn' (N.index_dvd_card.trans hd) h10 (by simp)
  have hh : N ≤ core H := Exponents.theta_inactive hn' h10 hd B
    (four_kernel_price hn' hd (pow_dvd_pow_of_dvd h30 8) (by rwa [he]) hp' hp11
      (fun h => h7 ((by decide : Nat.Prime 7).dvd_of_dvd_pow h)) (by rw [he];exact hp.2)) P hi
  obtain ⟨pq,hq⟩ := P.descend N fun i => hh.trans (core_le H i)
  have hsub : (Nat.card (G ⧸ N)).primeFactors ⊆ (Nat.card G).primeFactors.erase p := by
    intro q hq
    have hq1 : q ∣ N.index := Nat.dvd_of_mem_primeFactors hq
    exact mem_erase.mpr ⟨fun e => primeKernel_index (G := G) hp' (show p ∣ N.index from e ▸ hq1),
      Nat.primeFactors_mono N.index_dvd_card Nat.card_pos.ne' hq⟩
  have h3 := (card_le_card hsub).trans (show ((Nat.card G).primeFactors.erase p).card ≤ 3 by
    rw [card_erase_of_mem hp.1];omega)
  exact repeated_iff.mp (three_primes h3 hc _ _ pq) (fun i j e => hi ((hq i).symm.trans (e.trans (hq j))))

end HerzogSchonheim
