module

public import HerzogSchonheim.Obstruction
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! # Reduction to the last term of the derived series -/

public section
namespace HerzogSchonheim
open Finset
universe u v
variable {G : Type u} [Group G]

theorem derived_quotient (j : ℕ) : Group.IsSolvable (G ⧸ derivedSeries G j) := by
  refine ⟨j,?_⟩
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective (derivedSeries G j)) j]
  rw [Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']

theorem perfect_base (G : Type u) [Group G] [Finite G] :
    ∃ j : ℕ, commutator (derivedSeries G j) = ⊤ := by
  classical
  have hex : ∃ n : ℕ, ∃ i, Nat.card (derivedSeries G i) = n := ⟨_,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec hex
  have he : derivedSeries G (j+1) = derivedSeries G j :=
    Subgroup.eq_of_le_of_card_ge (derivedSeries_antitone G (Nat.le_succ j))
      (by rw [hj];exact Nat.find_min' hex ⟨j+1,rfl⟩)
  refine ⟨j,?_⟩
  apply Subgroup.map_injective (derivedSeries G j).subtype_injective
  rw [Subgroup.map_subtype_commutator,Subgroup.map_top,Subgroup.range_subtype]
  exact he

theorem perfect_ker {Q : Type*} [Group Q] [Group.IsSolvable Q]
    (h : commutator G = ⊤) (f : G →* Q) : f.ker = ⊤ := by
  obtain ⟨m,hm⟩ := Group.IsSolvable.solvable (G := Q)
  have he : derivedSeries G m = ⊤ := by
    clear hm
    induction m with
    | zero => rfl
    | succ k ih => rw [derivedSeries_succ,ih];exact h
  have hh := map_derivedSeries_le_derivedSeries f m
  rw [hm,he,le_bot_iff,Subgroup.map_eq_bot_iff] at hh
  exact top_unique hh

theorem min_five_of_perfect [Finite G] (h : commutator G = ⊤) : MinFive G := by
  intro H hh
  by_contra! hsmall
  let f := MulAction.toPermHom G (G ⧸ H)
  have : Group.IsSolvable (Equiv.Perm (G ⧸ H)) := Equiv.Perm.isSolvable (by
    change H.index ≤ 4
    omega)
  apply hh
  apply top_unique
  have he : H.normalCore = ⊤ := H.normalCore_eq_ker.trans (perfect_ker h f)
  exact he.ge.trans H.normalCore_le

variable [Finite G] {ι : Type v} [Fintype ι] {H : ι → Subgroup G} {g : ι → G}

theorem IsPartition.price_failure (P : IsPartition H g)
    (hc : 2 ≤ Fintype.card ι) (hi : Function.Injective fun i => (H i).index)
    (hn : (Nat.card G).primeFactors.card ≤ 5) {K : Subgroup G} [K.Normal]
    [Group.IsSolvable (G ⧸ K)] : ¬TerminalPrice.{u,v} (Nat.card G ^ 8) K := by
  intro ht
  have hp := pow_pos (Nat.card_pos (α := G)) 8
  have hd : Nat.card G ∣ Nat.card G ^ 8 := dvd_pow_self _ (by decide : 8 ≠ 0)
  have h30 := (P.contains_thirty hc hi hn).trans hd
  have hg := lt_of_lt_of_le (by decide : 1 < 30) (Nat.le_of_dvd hp h30)
  have hk := P.inactive_of_solvable hg hd ht hi
  obtain ⟨pq,he⟩ := P.descend K (fun i => hk.trans (core_le H i))
  have hq : (Nat.card (G ⧸ K)).primeFactors.card ≤ 5 :=
    (card_le_card (Nat.primeFactors_mono K.index_dvd_card Nat.card_pos.ne')).trans hn
  exact repeated_iff.mp (solvable_five hq hc _ _ pq) (fun i j e => hi ((he i).symm.trans (e.trans (he j))))

end HerzogSchonheim
