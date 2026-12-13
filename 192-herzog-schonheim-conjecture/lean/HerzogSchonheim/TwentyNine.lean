module

public import HerzogSchonheim.FifthDescent
public import HerzogSchonheim.StrongResidual

/-! # Groups with five primes and a large prime divisor -/

@[expose] public section
namespace HerzogSchonheim
open Finset Exponents
open scoped Classical
universe u v
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]

theorem five_29 (hn : (Nat.card G).primeFactors.card ≤ 5)
    {p : ℕ} (hmem : p ∈ (Nat.card G).primeFactors) (hl : 29 ≤ p)
    (hc : 2 ≤ Fintype.card ι) (H : ι → Subgroup G) (g : ι → G) (P : IsPartition H g) :
    Repeated H := by
  by_cases h210 : 210 ∣ Nat.card G
  swap
  · exact five_without_210 hn h210 hc H g P
  refine repeated_iff.mpr fun hi => ?_
  let := Fintype.ofFinite G
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hs : (Nat.card G).primeFactors = {2,3,5,7,p} := by
    have hu : ({2,3,5,7} : Finset ℕ) ⊆ (Nat.card G).primeFactors := by
      have hh : ∀ q ∈ ({2,3,5,7} : Finset ℕ), Nat.Prime q ∧ q ∣ 210 := by decide
      exact fun q h => (hh _ h).1.mem_primeFactors ((hh _ h).2.trans h210) Nat.card_pos.ne'
    have h : p ∉ ({2,3,5,7} : Finset ℕ) := by simp;omega
    have he := eq_of_subset_of_card_le (insert_subset hmem hu)
      (hn.trans (by rw [card_insert_of_notMem h];decide))
    rw [← he]
    ext i
    simp
    tauto
  let n := Nat.card G ^ 8
  have he : n.primeFactors = {2,3,5,7,p} := (Nat.primeFactors_pow _ (by decide : 8 ≠ 0)).trans hs
  have hd : Nat.card G ∣ n := dvd_pow_self _ (by decide : 8 ≠ 0)
  have hn' : 0 < n := pow_pos Nat.card_pos _
  have hpad : 210^8 ∣ n := pow_dvd_pow_of_dvd h210 8
  have h10 : 10 ∣ n := (by decide : 10 ∣ 210^8).trans hpad
  obtain ⟨N,⟨hN,hpn,hB⟩,hmin,hNo⟩ := strong_residual.{u,v} hp (by omega) hn' hd
    ((by decide : 720 ∣ 210^8).trans hpad) (by omega)
  let := Fintype.ofFinite (G ⧸ N)
  have hh : N ≤ core H := fifth_inactive hn' h10 hd hB
    (fun _ _ h h' => Family.full_price (p := p)
      ⟨⟨hn',hpad,hp,hl,he⟩,N.card_subgroup_dvd_card.trans hd,hmin,h,h'⟩ hNo) P hi
  obtain ⟨pq,hq⟩ := P.descend N fun i => hh.trans (core_le H i)
  have hsub : (Nat.card (G ⧸ N)).primeFactors ⊆ (Nat.card G).primeFactors.erase p := by
    intro q hq
    have hq1 : q ∣ N.index := Nat.dvd_of_mem_primeFactors hq
    exact mem_erase.mpr ⟨fun e => hpn (e ▸ hq1),Nat.primeFactors_mono N.index_dvd_card Nat.card_pos.ne' hq⟩
  have h4 := (card_le_card hsub).trans (show ((Nat.card G).primeFactors.erase p).card ≤ 4 by
    rw [card_erase_of_mem hmem];omega)
  exact repeated_iff.mp (four_primes h4 hc _ _ pq) (fun i j e => hi ((hq i).symm.trans (e.trans (hq j))))

def Below29 : Prop :=
  ∀ {A : Type u} [Group A] [Finite A] {J : Type v} [Fintype J], 2 ≤ Fintype.card J →
    ∀ (U : J → Subgroup A) (a : J → A), IsPartition U a →
      core U = ⊥ → (∀ i, 3 ≤ (U i).index) → Critical U a →
      ∀ p : ℕ, p.Prime → 11 ≤ p → p < 29 → (Nat.card A).primeFactors = {2,3,5,7,p} → Repeated U

theorem remaining_iff_below29 : RemainingCases.{u,v} ↔ Below29.{u,v} := by
  rw [remaining_iff_five]
  constructor
  · intro h A _ _ J _ hc U a P hbot hm hcrit p hp hl hu he
    exact h hc U a P hbot hm hcrit ⟨p,hp,hl,by omega,he⟩
  intro h A _ _ J _ hc U a P hbot hm hcrit hs
  obtain ⟨p,hp,hl,_,he⟩ := hs
  by_cases hu : p < 29
  · exact h hc U a P hbot hm hcrit p hp hl hu he
  exact five_29 hcrit.1.2.1 (p := p) (by rw [he];simp) (by omega) hc U a P

end HerzogSchonheim
