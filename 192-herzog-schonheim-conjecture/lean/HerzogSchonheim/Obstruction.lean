module

public import HerzogSchonheim.Residual

/-! # Necessary conditions on the common-core quotient -/

@[expose] public section
namespace HerzogSchonheim
universe u v
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι] {H : ι → Subgroup G} {g : ι → G}

/-- Prime powers are unrestricted. The quotient in the last conjunct
has order prime to p, with at most four distinct prime divisors. -/
def Obstruction (A : Type u) [Group A] : Prop :=
  4 ≤ (Nat.card A).primeFactors.card ∧ (Nat.card A).primeFactors.card ≤ 5 ∧
  30 ∣ Nat.card A ∧ ∃ p, Largest p (Nat.card A) ∧ 7 ≤ p ∧ p < 16900 ∧
    ¬p ∣ Nat.card (A ⧸ primeKernel p A) ∧
    (Nat.card (A ⧸ primeKernel p A)).primeFactors.card ≤ 4 ∧
    ¬Group.IsSolvable (A ⧸ primeKernel p A)

theorem IsPartition.obstruction [Finite G] (P : IsPartition H g)
    (hc : 2 ≤ Fintype.card ι) (hi : Function.Injective fun i => (H i).index)
    (hn : (Nat.card G).primeFactors.card ≤ 5) (hcore : core H = ⊥) : Obstruction G := by
  have h4 := (P.remaining hc hi hn).1
  obtain ⟨p,hp⟩ := has_largest h4
  have hq : ¬p ∣ Nat.card (G ⧸ primeKernel p G) :=
    primeKernel_index (Nat.prime_of_mem_primeFactors hp.1)
  refine ⟨h4,hn,P.contains_thirty hc hi hn,p,hp,large_max h4 hp,
    P.prime_cap hc hi hn hcore p hp.1,hq,?_,?_⟩
  · have hs : (Nat.card (G ⧸ primeKernel p G)).primeFactors ⊆
        (Nat.card G).primeFactors.erase p := by
      intro q h
      exact Finset.mem_erase.mpr ⟨fun e => by subst q;exact hq (Nat.dvd_of_mem_primeFactors h),
        Nat.primeFactors_mono (primeKernel p G).index_dvd_card Nat.card_pos.ne' h⟩
    exact (Finset.card_le_card hs).trans (by rw [Finset.card_erase_of_mem hp.1];omega)
  intro h
  exact repeated_iff.mp (solvable_quotient_five hn hp hc H g P) hi

theorem IsPartition.quotient_obstruction (P : IsPartition H g)
    (hc : 2 ≤ Fintype.card ι) (hi : Function.Injective fun i => (H i).index) :
    Finite (G ⧸ core H) ∧
      (6 ≤ (Nat.card (G ⧸ core H)).primeFactors.card ∨ Obstruction (G ⧸ core H)) := by
  have hq := P.finite_core
  refine ⟨hq,?_⟩
  by_cases hn : (Nat.card (G ⧸ core H)).primeFactors.card ≤ 5
  · obtain ⟨pq,he⟩ := P.descend _ (core_le H)
    exact .inr (pq.obstruction hc (fun i j e => hi ((he i).symm.trans (e.trans (he j))))
      hn (core_descends_to_bot H))
  exact .inl (by omega)

def ResidualCases : Prop :=
  ∀ {A : Type u} [Group A] [Finite A], Obstruction A →
    ∀ {J : Type v} [Fintype J], 2 ≤ Fintype.card J →
      ∀ (U : J → Subgroup A) (a : J → A), IsPartition U a →
        core U = ⊥ → (∀ i, 3 ≤ (U i).index) → Repeated U

theorem remaining_iff_residual : RemainingCases.{u,v} ↔ ResidualCases.{u,v} := by
  constructor
  · intro h A _ _ ha J _ hc U a P _ _
    exact (theorem94_iff_remaining.mpr h) ha.2.1 hc U a P
  · intro h A _ _ ha J _ hc U a P hbot hm
    exact repeated_iff.mpr fun hi => repeated_iff.mp
      (h (P.obstruction hc hi ha.2.1 hbot) hc U a P hbot hm) hi

end HerzogSchonheim
