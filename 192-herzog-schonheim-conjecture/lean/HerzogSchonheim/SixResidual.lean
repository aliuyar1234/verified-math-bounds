module

public import HerzogSchonheim.SmallResidual
public import HerzogSchonheim.A6
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! # The residual with no actions on six or fewer letters -/

public section
namespace HerzogSchonheim.Exponents
open Equiv Perm Subgroup
open scoped Classical
universe u v
variable {G : Type u} [Group G] [Finite G] {c : Box} {p n : ℕ}

theorem six_perm_card : Nat.card (Perm (Fin 6)) = 720 := by
  rw [Nat.card_perm,Nat.card_fin]
  decide

theorem six_perm_bound (hc : Scheme c 720) (ha : UnitBound.{0,v} c (alternatingGroup (Fin 6))) :
    UnitBound.{0,v} c (Perm (Fin 6)) := by
  let A := alternatingGroup (Fin 6)
  have he : A.index = 2 := alternatingGroup.index_eq_two
  have hn : A.Normal := normal_of_index_eq_two he
  let := Fintype.ofFinite (Perm (Fin 6) ⧸ A)
  have hc' : Scheme c (Nat.card (Perm (Fin 6))) := by rwa [six_perm_card]
  have hb : UnitBound.{0,v} c (Perm (Fin 6) ⧸ A) := by
    intro I
    exact prime_comparison (hc'.of_dvd A.index_dvd_card)
      (show A.index.Prime from he.symm ▸ Nat.prime_two)
  intro I
  exact UnitBound.extend hc' ha hb

private theorem min_seven_of_no_maps (h : ∀ f : G →* Perm (Fin 6), ∀ x : G, f x = 1)
    (A : Subgroup G) (ha : A ≠ ⊤) : 7 ≤ A.index := by
  by_contra! hlt
  let := Fintype.ofFinite (G ⧸ A)
  have hcard : Fintype.card (G ⧸ A) ≤ Fintype.card (Fin 6) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact Nat.le_of_lt_succ hlt
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f := MulAction.toPermHom G (G ⧸ A)
  have he : f = 1 := by
    apply MonoidHom.ext
    intro x
    apply viaEmbeddingHom_injective e
    rw [MonoidHom.one_apply,map_one]
    exact h ((viaEmbeddingHom e).comp f) x
  have ht : A.normalCore = ⊤ := by rw [normalCore_eq_ker];exact MonoidHom.ker_eq_top_iff.mpr he
  exact ha (top_unique (ht.ge.trans A.normalCore_le))

theorem six_residual (hp : p.Prime) (hp7 : 7 ≤ p) (hn : 0 < n) (hdiv : Nat.card G ∣ n)
    (h720 : 720 ∣ n) :
    ∃ N : Subgroup G, Good.{u,v} (theta n) p N ∧
      ∀ A : Subgroup N, A ≠ ⊤ → 7 ≤ A.index := by
  have hq : ¬p ∣ Nat.card (Perm (Fin 6)) := by
    rw [Nat.card_perm,Nat.card_fin]
    exact fun h => hp7.not_gt (Nat.lt_succ_iff.mpr (hp.dvd_factorial.mp h))
  have hs := (theta_scheme hn ((by decide : 10 ∣ 720).trans h720)).1
  have hu : UnitBound.{0,v} (theta n) (Perm (Fin 6)) :=
    six_perm_bound (hs.of_dvd h720) (alternatingSix_theta hn ((by decide : 360 ∣ 720).trans h720))
  obtain ⟨N,hN,hr⟩ := controlled_quotient hp hq (hs.of_dvd hdiv)
    (hs.of_dvd (by rwa [six_perm_card])) hu
  exact ⟨N,hN,min_seven_of_no_maps hr⟩

end HerzogSchonheim.Exponents
