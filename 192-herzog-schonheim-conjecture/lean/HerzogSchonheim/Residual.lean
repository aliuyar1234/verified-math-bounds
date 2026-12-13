module

public import HerzogSchonheim.SolvableLift
public import HerzogSchonheim.PrimeCap

/-! # The obstruction in the quotient of order prime to the largest prime -/

@[expose] public section
namespace HerzogSchonheim
open Finset
universe u v
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι] {H : ι → Subgroup G} {g : ι → G}

def Largest (p n : ℕ) : Prop :=
  p ∈ n.primeFactors ∧ ∀ q ∈ n.primeFactors, q ≤ p

theorem large_max {n p : ℕ} (h : 4 ≤ n.primeFactors.card) (hp : Largest p n) : 7 ≤ p := by
  by_contra! hlt
  have sm : ∀ q ∈ range 7, Nat.Prime q → q ∈ ({2,3,5} : Finset ℕ) := by decide
  have hs : n.primeFactors ⊆ {2,3,5} :=
    fun q hq => sm q (mem_range.mpr ((hp.2 q hq).trans_lt hlt)) (Nat.prime_of_mem_primeFactors hq)
  exact (by decide : ¬4 ≤ ({2,3,5} : Finset ℕ).card) (h.trans (card_le_card hs))

theorem has_largest {n : ℕ} (h : 4 ≤ n.primeFactors.card) : ∃ p, Largest p n := by
  have he : n.primeFactors.Nonempty := card_pos.mp (by omega)
  exact ⟨_,max'_mem _ he,fun q hq => le_max' _ q hq⟩

theorem IsPartition.inactive_largest [Finite G] (P : IsPartition H g)
    (hc : 2 ≤ Fintype.card ι) (hi : Function.Injective fun i => (H i).index)
    (hn : (Nat.card G).primeFactors.card ≤ 5) {p : ℕ} (hp : Largest p (Nat.card G))
    [Group.IsSolvable (G ⧸ primeKernel p G)] : primeKernel p G ≤ core H := by
  have h7 := large_max (P.remaining hc hi hn).1 hp
  have h30 := P.contains_thirty hc hi hn
  let n := Nat.card G ^ 8
  have he : n.primeFactors = (Nat.card G).primeFactors := Nat.primeFactors_pow _ (by decide)
  have hd : Nat.card G ∣ n := dvd_pow_self _ (by decide : 8 ≠ 0)
  have hp' : 0 < n := pow_pos Nat.card_pos _
  have hpad : 30^8 ∣ n := pow_dvd_pow_of_dvd h30 8
  have hn' := lt_of_lt_of_le (by decide : 1 < 30^8) (Nat.le_of_dvd hp' hpad)
  exact P.inactive_of_solvable hn' hd
    (kernel_price hp' hd hpad (by rwa [he]) (Nat.prime_of_mem_primeFactors hp.1) h7
      (by rw [he]; exact hp.2)) hi

theorem solvable_five [Finite G] [Group.IsSolvable G]
    (hn : (Nat.card G).primeFactors.card ≤ 5) (hc : 2 ≤ Fintype.card ι)
    (H : ι → Subgroup G) (g : ι → G) (P : IsPartition H g) : Repeated H := by
  refine repeated_iff.mpr fun hi => ?_
  obtain ⟨pq,he⟩ := P.descend _ (core_le H)
  have hi' : Function.Injective fun i => ((H i).map (QuotientGroup.mk' (core H))).index :=
    fun i j h => hi ((he i).symm.trans (h.trans (he j)))
  have hq : (Nat.card (G ⧸ core H)).primeFactors.card ≤ 5 :=
    (card_le_card (Nat.primeFactors_mono (core H).index_dvd_card Nat.card_pos.ne')).trans hn
  obtain ⟨p,hp⟩ := has_largest (pq.remaining hc hi' hq).1
  have hbot := pq.inactive_largest hc hi' hq hp
  rw [core_descends_to_bot,le_bot_iff] at hbot
  exact primeKernel_index (G := G ⧸ core H) (Nat.prime_of_mem_primeFactors hp.1)
    (by rw [hbot,Subgroup.index_bot]; exact Nat.dvd_of_mem_primeFactors hp.1)

theorem solvable_quotient_five [Finite G]
    (hn : (Nat.card G).primeFactors.card ≤ 5) {p : ℕ} (hp : Largest p (Nat.card G))
    [Group.IsSolvable (G ⧸ primeKernel p G)] (hc : 2 ≤ Fintype.card ι)
    (H : ι → Subgroup G) (g : ι → G) (P : IsPartition H g) : Repeated H := by
  refine repeated_iff.mpr fun hi => ?_
  have h := P.inactive_largest hc hi hn hp
  obtain ⟨pq,he⟩ := P.descend (primeKernel p G) (fun i => h.trans (core_le H i))
  have hq : (Nat.card (G ⧸ primeKernel p G)).primeFactors.card ≤ 5 :=
    (card_le_card (Nat.primeFactors_mono (primeKernel p G).index_dvd_card Nat.card_pos.ne')).trans hn
  exact repeated_iff.mp (solvable_five hq hc _ _ pq)
    (fun i j e => hi ((he i).symm.trans (e.trans (he j))))

end HerzogSchonheim
