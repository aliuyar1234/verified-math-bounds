module

public import HerzogSchonheim.ProjectedFailure

/-! # Simultaneous restrictions on the two quotients -/

@[expose] public section
namespace HerzogSchonheim
open Finset
universe u v
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι] {H : ι → Subgroup G} {g : ι → G}

/-- A faithful permutation image of the last derived subgroup.
The image is perfect and has order prime to p. -/
def SmallImage (p : ℕ) (G : Type u) [Group G] : Prop :=
  ∃ (K : Subgroup G) (_ : K.Normal), Group.IsSolvable (G ⧸ K) ∧ commutator K = ⊤ ∧
    ∃ V : Subgroup K, 5 ≤ V.index ∧ V.index ≤ 18 ∧ ¬p ∣ V.normalCore.index ∧
      commutator (K ⧸ V.normalCore) = ⊤ ∧ V.normalCore.index ∣ V.index.factorial ∧
      ((Nat.card G).primeFactors.card ≤ 4 →
        V.index ≤ 12 ∧ V.normalCore.index.primeFactors ⊆ {2,3,5})

theorem IsPartition.small_image [Finite G] (P : IsPartition H g) (hc : 2 ≤ Fintype.card ι)
    (hi : Function.Injective fun i => (H i).index) (hn : (Nat.card G).primeFactors.card ≤ 5)
    {p : ℕ} (hmax : Largest p (Nat.card G)) : SmallImage p G := by
  obtain ⟨j,hj⟩ := perfect_base G
  let K := derivedSeries G j
  have hK : Group.IsSolvable (G ⧸ K) := derived_quotient j
  obtain ⟨_,U,hu,h12,h⟩ := P.perfect_failure hc hi hn hj
  obtain ⟨V,h5,hv,hp⟩ := h p hmax
  have h18 : U.index ≤ 18 := by simp at hu;omega
  refine ⟨K,inferInstance,hK,hj,V,h5,hv.trans h18,hp,?_,V.index_normalCore_dvd_factorial_index,?_⟩
  · rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective V.normalCore),hj]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)
  intro h4
  refine ⟨hv.trans (h12 h4),?_⟩
  have h30 := P.contains_thirty hc hi hn
  have h7 := large_max (P.remaining hc hi hn).1 hmax
  have hu' : ({2,3,5,p} : Finset ℕ) = (Nat.card G).primeFactors := by
    refine eq_of_subset_of_card_le ?_ (h4.trans ?_)
    · exact insert_subset (Nat.prime_two.mem_primeFactors (dvd_trans (by decide) h30) Nat.card_pos.ne')
        (insert_subset (Nat.prime_three.mem_primeFactors (dvd_trans (by decide) h30) Nat.card_pos.ne')
        (insert_subset ((by decide : Nat.Prime 5).mem_primeFactors (dvd_trans (by decide) h30)
          Nat.card_pos.ne') (singleton_subset_iff.mpr hmax.1)))
    have h2 : 2 ≠ p := by omega
    have h3 : 3 ≠ p := by omega
    have h5 : 5 ≠ p := by omega
    simp [h2,h3,h5]
  intro q hq
  have he := Nat.primeFactors_mono (V.normalCore.index_dvd_card.trans K.card_subgroup_dvd_card)
    Nat.card_pos.ne' hq
  rw [← hu'] at he
  have hqp : q ≠ p := fun e => hp (e ▸ Nat.dvd_of_mem_primeFactors hq)
  simpa [hqp] using he

def Critical (H : ι → Subgroup G) (g : ι → G) : Prop :=
  Obstruction G ∧ 60 ∣ Nat.card G ∧ (∀ Q : Sylow 2 G, ¬IsCyclic Q) ∧
    ∃ p, Largest p (Nat.card G) ∧ SmallImage p G ∧
      Deficit ((Nat.card G ^ 8)^2) (primeKernel p G) H g

theorem IsPartition.critical [Finite G] (P : IsPartition H g) (hc : 2 ≤ Fintype.card ι)
    (hi : Function.Injective fun i => (H i).index) (hn : (Nat.card G).primeFactors.card ≤ 5)
    (hcore : core H = ⊥) : Critical H g := by
  obtain ⟨p,hp⟩ := has_largest (P.remaining hc hi hn).1
  exact ⟨P.obstruction hc hi hn hcore,P.contains_sixty hc hi hn,
    fun Q h => repeated_iff.mp (cyclic_sylow_two_five hn Q h hc H g P) hi,
    p,hp,P.small_image hc hi hn hp,P.deficit hc hi hn hcore hp⟩

def CriticalCases : Prop :=
  ∀ {A : Type u} [Group A] [Finite A] {J : Type v} [Fintype J], 2 ≤ Fintype.card J →
    ∀ (U : J → Subgroup A) (a : J → A), IsPartition U a →
      core U = ⊥ → (∀ i, 3 ≤ (U i).index) → Critical U a → Repeated U

theorem remaining_iff_critical : RemainingCases.{u,v} ↔ CriticalCases.{u,v} := by
  constructor
  · intro h A _ _ J _ hc U a P _ _ hcrit
    exact (theorem94_iff_remaining.mpr h) hcrit.1.2.1 hc U a P
  · intro h A _ _ ha J _ hc U a P hbot hm
    exact repeated_iff.mpr fun hi => repeated_iff.mp
      (h hc U a P hbot hm (P.critical hc hi ha.2.1 hbot)) hi

end HerzogSchonheim
