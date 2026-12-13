module

public import HerzogSchonheim.SixResidual
import all HerzogSchonheim.SmallResidual
import all HerzogSchonheim.SixResidual
public import HerzogSchonheim.A6
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! # Excluding normal subgroups of index seven in the residual -/

public section
namespace HerzogSchonheim.Exponents
open Equiv Perm Subgroup
open scoped Classical
universe u v
variable {G : Type u} [Group G] [Finite G] {c : Box} {p n : ℕ}

theorem strong_residual (hp : p.Prime) (hp7 : 7 ≤ p) (hn : 0 < n) (hdiv : Nat.card G ∣ n)
    (h720 : 720 ∣ n) (hp8 : 7 < p) :
    ∃ N : Subgroup G, Good.{u,v} (theta n) p N ∧
      (∀ A : Subgroup N, A ≠ ⊤ → 7 ≤ A.index) ∧
        ∀ A : Subgroup N, A.index = 7 → ¬A.Normal := by
  have hq : ¬p ∣ Nat.card (Perm (Fin 6)) := by
    rw [Nat.card_perm,Nat.card_fin]
    exact fun h => hp7.not_gt (Nat.lt_succ_iff.mpr (hp.dvd_factorial.mp h))
  have hs := (theta_scheme hn ((by decide : 10 ∣ 720).trans h720)).1
  have hu : UnitBound.{0,v} (theta n) (Perm (Fin 6)) :=
    six_perm_bound (hs.of_dvd h720) (alternatingSix_theta hn ((by decide : 360 ∣ 720).trans h720))
  have : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G))
    SetLike.coe_injective
  let := Fintype.ofFinite (Subgroup G)
  let S := (Finset.univ : Finset (Subgroup G)).filter (Good.{u,v} (theta n) p)
  obtain ⟨U,hU,_⟩ := six_residual.{u,v} hp hp7 hn hdiv h720
  obtain ⟨N,hN,hmax⟩ := Finset.exists_max_image S Subgroup.index
    ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU⟩⟩
  have hn := (Finset.mem_filter.mp hN).2
  have hNorm := hn.choose
  have hr {Q : Type u} [Group Q] [Fintype Q] (h1 : ¬p ∣ Nat.card Q)
      (h2 : Scheme (theta n) (Nat.card Q)) (h3 : UnitBound.{u,v} (theta n) Q)
      (f : N →* Q) (x : N) : f x = 1 := by
    have hT := Good.reduce hp h1 (hs.of_dvd hdiv) h2 h3 hn f
    let T := (f.ker.map N.subtype).normalCore
    have ht : T ≤ N := (normalCore_le _).trans (map_subtype_le _)
    have he : N ≤ T := by
      by_contra hb
      exact (hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT⟩)).not_gt
        (index_strictAnti (lt_of_le_not_ge ht hb))
    obtain ⟨y,hy,hy'⟩ := (f.ker.map N.subtype).normalCore_le (he x.property)
    exact MonoidHom.mem_ker.mp (show x ∈ f.ker from (show y = x from Subtype.ext hy') ▸ hy)
  refine ⟨N,hn,min_seven_of_no_maps ?_,?_⟩
  · intro f x
    have hT := Good.reduce hp hq (hs.of_dvd hdiv) (hs.of_dvd (by rwa [six_perm_card])) hu hn f
    let T := (f.ker.map N.subtype).normalCore
    have ht : T ≤ N := (normalCore_le _).trans (map_subtype_le _)
    have he : N ≤ T := by
      by_contra hb
      exact (hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT⟩)).not_gt
        (index_strictAnti (lt_of_le_not_ge ht hb))
    obtain ⟨y,hy,hy'⟩ := (f.ker.map N.subtype).normalCore_le (he x.property)
    exact MonoidHom.mem_ker.mp (show x ∈ f.ker from (show y = x from Subtype.ext hy') ▸ hy)
  intro A ha hN'
  let := Fintype.ofFinite (N ⧸ A)
  have hc : Scheme (theta n) (Nat.card (N ⧸ A)) :=
    hs.of_dvd (A.index_dvd_card.trans (N.card_subgroup_dvd_card.trans hdiv))
  have hb : UnitBound.{u,v} (theta n) (N ⧸ A) := by
    intro I
    exact prime_comparison hc (show A.index.Prime by rw [ha];decide)
  have ht : A = ⊤ := by
    refine top_unique fun x _ => (QuotientGroup.eq_one_iff _).mp ?_
    exact hr (fun h => hp8.not_ge (ha ▸ (Nat.le_of_dvd
      (show 0 < A.index by omega) h))) hc hb (QuotientGroup.mk' A) x
  rw [ht,index_top] at ha
  contradiction

end HerzogSchonheim.Exponents
