module

public import HerzogSchonheim.TwinPrice

/-! # The five-prime theorem when one of the first four primes is missing -/

public section
namespace HerzogSchonheim
open Finset Exponents
open scoped Classical
universe u v
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]

private theorem extra_primes {m : ℕ} (hm : 0 < m) (h30 : 30 ∣ m) (h7 : ¬7 ∣ m)
    (h5 : m.primeFactors.card = 5) :
    ∃ a b : ℕ, 11 ≤ a ∧ a < b ∧ a.Prime ∧ b.Prime ∧ m.primeFactors = {2,3,5,a,b} := by
  let S := ((m.primeFactors.erase 2).erase 3).erase 5
  have h2 := Nat.prime_two.mem_primeFactors (dvd_trans (by decide) h30) hm.ne'
  have h3 : 3 ∈ m.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,
    Nat.prime_three.mem_primeFactors (dvd_trans (by decide) h30) hm.ne'⟩
  have h5' : 5 ∈ (m.primeFactors.erase 2).erase 3 := mem_erase.mpr ⟨by decide,mem_erase.mpr
    ⟨by decide,(by decide : Nat.Prime 5).mem_primeFactors (dvd_trans (by decide) h30) hm.ne'⟩⟩
  have he : S.card = 2 := by
    unfold S
    rw [card_erase_of_mem h5',card_erase_of_mem h3,card_erase_of_mem h2,h5]
  have hs (x : ℕ) (hx : x ∈ S) : x.Prime ∧ 11 ≤ x := by
    obtain ⟨hx5,hx⟩ := mem_erase.mp hx
    obtain ⟨hx3,hx⟩ := mem_erase.mp hx
    obtain ⟨hx2,hx⟩ := mem_erase.mp hx
    have hx7 : x ≠ 7 := fun e => h7 (e ▸ Nat.dvd_of_mem_primeFactors hx)
    have hp := Nat.prime_of_mem_primeFactors hx
    refine ⟨hp,?_⟩
    by_contra! h
    have := (by decide : ∀ i ∈ range 11, Nat.Prime i → i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 7) _
      (mem_range.mpr h) hp
    omega
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp he
  have ha := hs a (by rw [he];simp)
  have hb := hs b (by rw [he];simp)
  have hv : m.primeFactors = {2,3,5,a,b} := by
    rw [← he]
    unfold S
    rw [insert_erase h5',insert_erase h3,insert_erase h2]
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a,b,ha.2,h,ha.1,hb.1,hv⟩
  exact ⟨b,a,hb.2,h,hb.1,ha.1,by rw [hv,pair_comm a b]⟩

theorem five_primes_without_seven (hn : (Nat.card G).primeFactors.card ≤ 5)
    (h7 : ¬7 ∣ Nat.card G) (hc : 2 ≤ Fintype.card ι)
    (H : ι → Subgroup G) (g : ι → G) (P : IsPartition H g) : Repeated H := by
  by_cases h4 : (Nat.card G).primeFactors.card ≤ 4
  · exact four_primes h4 hc H g P
  refine repeated_iff.mpr fun hi => ?_
  let := Fintype.ofFinite G
  have h30 := P.contains_thirty hc hi hn
  obtain ⟨a,b,ha,hab,hpa,hpb,hs⟩ := extra_primes Nat.card_pos h30 h7 (by omega)
  let n := Nat.card G ^ 8
  have he : n.primeFactors = {2,3,5,a,b} := (Nat.primeFactors_pow _ (by decide : 8 ≠ 0)).trans hs
  have hd : Nat.card G ∣ n := dvd_pow_self _ (by decide : 8 ≠ 0)
  have hn' : 0 < n := pow_pos Nat.card_pos _
  have hpad : 30^8 ∣ n := pow_dvd_pow_of_dvd h30 8
  have h10 : 10 ∣ n := (by decide : 10 ∣ 30^8).trans hpad
  have hpad' (p : ℕ) (hp : p.Prime) (hl : 11 ≤ p) (h : p ∈ (Nat.card G).primeFactors) :
      30^8*p^2 ∣ n := by
    have hcp : Nat.Coprime 30 p := Twin.coprime hp hl (by decide)
    exact (hcp.pow_left 8 |>.pow_right 2).mul_dvd_of_dvd_of_dvd hpad
      ((pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors h) 2).trans (pow_dvd_pow _ (by decide : 2 ≤ 8)))
  have hb : b ∈ (Nat.card G).primeFactors := by rw [hs];simp
  have hA := hpad' a hpa ha (by rw [hs];simp)
  have hB := (mul_dvd_mul_left (30^8) (dvd_pow_self b (by decide : 2 ≠ 0))).trans
    (hpad' b hpb (by omega) hb)
  obtain ⟨N,⟨hN,hpn,hbound⟩,hmin⟩ := six_residual.{u,v} hpb (by omega) hn' hd
    ((by decide : 720 ∣ 30^8).trans hpad)
  let := Fintype.ofFinite (G ⧸ N)
  have hdiv := N.card_subgroup_dvd_card.trans hd
  have hh : N ≤ core H := by
    refine theta_inactive_direct hn' h10 hd hbound ?_ P hi
    intro I _ U r hr ht
    refine Twin.price (a := a) (b := b) ⟨hn',hpa,hpb,ha,hab,hA,hB,he,?_,?_⟩ hr hdiv hmin ht
    · intro d h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (U j).index_dvd_card.trans hdiv
    intro d h e h'
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h'
    by_cases hj : j = k
    · subst k
      exact Nat.not_coprime_of_dvd_of_dvd ((by decide : 1 < 7).trans_le (hmin _ (ht j))) dvd_rfl dvd_rfl
    exact hr.not_coprime hj
  obtain ⟨pq,hq⟩ := P.descend N fun i => hh.trans (core_le H i)
  have hsub : (Nat.card (G ⧸ N)).primeFactors ⊆ (Nat.card G).primeFactors.erase b := by
    intro q hq
    have hq1 : q ∣ N.index := Nat.dvd_of_mem_primeFactors hq
    exact mem_erase.mpr ⟨fun e => hpn (e ▸ hq1),Nat.primeFactors_mono N.index_dvd_card Nat.card_pos.ne' hq⟩
  have h4' := (card_le_card hsub).trans (show ((Nat.card G).primeFactors.erase b).card ≤ 4 by
    rw [card_erase_of_mem hb];omega)
  exact repeated_iff.mp (four_primes h4' hc _ _ pq) (fun i j e => hi ((hq i).symm.trans (e.trans (hq j))))

/-- Theorem 53. -/
theorem five_without_210 (hn : (Nat.card G).primeFactors.card ≤ 5)
    (hmiss : ¬210 ∣ Nat.card G) (hc : 2 ≤ Fintype.card ι)
    (H : ι → Subgroup G) (g : ι → G) (P : IsPartition H g) : Repeated H := by
  refine repeated_iff.mpr fun hi => ?_
  have h30 := P.contains_thirty hc hi hn
  have h7 : ¬7 ∣ Nat.card G := fun h =>
    hmiss ((by decide : Nat.Coprime 30 7).mul_dvd_of_dvd_of_dvd h30 h)
  exact repeated_iff.mp (five_primes_without_seven hn h7 hc H g P) hi

end HerzogSchonheim
