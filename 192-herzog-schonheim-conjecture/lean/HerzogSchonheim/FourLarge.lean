module

public import HerzogSchonheim.ResidualPrice
public import HerzogSchonheim.SixResidual
public import HerzogSchonheim.ThetaDescent
public import HerzogSchonheim.Residual

/-! # Four distinct prime divisors, except the single support {2,3,5,7} -/

public section
namespace HerzogSchonheim
open Finset Exponents
open scoped Classical
universe u v
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]

theorem four_large {p : ℕ} (hn : (Nat.card G).primeFactors.card ≤ 4)
    (hp : Largest p (Nat.card G)) (hp11 : 11 ≤ p) (hc : 2 ≤ Fintype.card ι)
    (H : ι → Subgroup G) (g : ι → G) (P : IsPartition H g) : Repeated H := by
  refine repeated_iff.mpr fun hi => ?_
  let := Fintype.ofFinite G
  have h30 := P.contains_thirty hc hi (by omega)
  have heq : (Nat.card G).primeFactors = {2,3,5,p} := by
    have hu : ({2,3,5,p} : Finset ℕ) ⊆ (Nat.card G).primeFactors :=
      insert_subset (Nat.prime_two.mem_primeFactors (dvd_trans (by decide) h30) Nat.card_pos.ne')
        (insert_subset (Nat.prime_three.mem_primeFactors (dvd_trans (by decide) h30) Nat.card_pos.ne')
        (insert_subset ((by decide : Nat.Prime 5).mem_primeFactors (dvd_trans (by decide) h30)
          Nat.card_pos.ne') (singleton_subset_iff.mpr hp.1)))
    exact (eq_of_subset_of_card_le hu (hn.trans (by
      simp [show 2 ≠ p by omega,show 3 ≠ p by omega,show 5 ≠ p by omega]))).symm
  let n := Nat.card G ^ 8
  have he : n.primeFactors = (Nat.card G).primeFactors := Nat.primeFactors_pow _ (by decide)
  have hd : Nat.card G ∣ n := dvd_pow_self _ (by decide : 8 ≠ 0)
  have hn' : 0 < n := pow_pos Nat.card_pos _
  have h10 : 10 ∣ n := (dvd_trans (by decide : 10 ∣ 30) h30).trans hd
  have hp' := Nat.prime_of_mem_primeFactors hp.1
  have h7 : ¬7 ∣ n := by
    intro h
    have hh := (by decide : Nat.Prime 7).mem_primeFactors h hn'.ne'
    rw [he,heq] at hh
    simp at hh
    omega
  have hs (d : ℕ) (h : d ∣ n) (hp : ¬p ∣ d) : Smooth235 d := by
    intro q hq hqd
    have hh := hq.mem_primeFactors (hqd.trans h) hn'.ne'
    rw [he,heq] at hh
    simp only [mem_insert,mem_singleton] at hh
    exact hh.imp_right (fun h => h.imp_right fun h => h.resolve_right fun e => hp (e ▸ hqd))
  have hpad : 30^8 ∣ n := pow_dvd_pow_of_dvd h30 8
  obtain ⟨N,⟨hN,hpn,hB⟩,hmin⟩ := six_residual.{u,v} hp' (by omega) hn' hd
    ((by decide : 720 ∣ 30^8).trans hpad)
  let := Fintype.ofFinite (G ⧸ N)
  have hh : N ≤ core H := theta_inactive_direct hn' h10 hd hB
    (fun U a => residual_price hn' (N.card_subgroup_dvd_card.trans hd) hpad (by rwa [he])
      hp' hp11 ((Nat.dvd_of_mem_primeFactors hp.1).trans hd) h7 hs (by rw [he];exact hp.2)
      hmin U a) P hi
  obtain ⟨pq,hq⟩ := P.descend N fun i => hh.trans (core_le H i)
  have hsub : (Nat.card (G ⧸ N)).primeFactors ⊆ (Nat.card G).primeFactors.erase p := by
    intro q hq
    have hq1 : q ∣ N.index := Nat.dvd_of_mem_primeFactors hq
    exact mem_erase.mpr ⟨fun e => hpn (e ▸ hq1),Nat.primeFactors_mono N.index_dvd_card Nat.card_pos.ne' hq⟩
  have h3 := (card_le_card hsub).trans (show ((Nat.card G).primeFactors.erase p).card ≤ 3 by
    rw [card_erase_of_mem hp.1];omega)
  exact repeated_iff.mp (three_primes h3 hc _ _ pq) (fun i j e => hi ((hq i).symm.trans (e.trans (hq j))))

theorem four_without_210 (hn : (Nat.card G).primeFactors.card ≤ 4)
    (hm : ¬210 ∣ Nat.card G) (hc : 2 ≤ Fintype.card ι)
    (H : ι → Subgroup G) (g : ι → G) (P : IsPartition H g) : Repeated H := by
  refine repeated_iff.mpr fun hi => ?_
  have h30 := P.contains_thirty hc hi (by omega)
  obtain ⟨p,hp⟩ := has_largest (P.remaining hc hi (by omega)).1
  have hp7 := large_max (P.remaining hc hi (by omega)).1 hp
  have hp11 : 11 ≤ p := by
    by_contra! h
    have ht : ∀ q ∈ Ico 7 11, Nat.Prime q → q = 7 := by decide
    have he := ht p (mem_Ico.mpr ⟨hp7,h⟩) (Nat.prime_of_mem_primeFactors hp.1)
    subst p
    exact hm ((by decide : Nat.Coprime 30 7).mul_dvd_of_dvd_of_dvd h30
      (Nat.dvd_of_mem_primeFactors hp.1))
  exact repeated_iff.mp (four_large hn hp hp11 hc H g P) hi

end HerzogSchonheim
