module

public import HerzogSchonheim.StrongResidual
import all HerzogSchonheim.SmallResidual
import all HerzogSchonheim.SixResidual
public import HerzogSchonheim.SimplePrices

/-! # Nested residuals for simultaneous comparisons at five and at seven -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Subgroup Finset Equiv
open scoped Classical
universe u v w
variable {G : Type u} [Group G] [Finite G] {K : Subgroup G} {p n : ℕ}

def Both (n p : ℕ) (K : Subgroup G) : Prop :=
  Good.{u,v} (theta n) p K ∧ Good.{u,v} (psi n) p K

def MaxBoth (n p : ℕ) (K : Subgroup G) : Prop :=
  Both.{u,v} n p K ∧ ∀ L : Subgroup G, Both.{u,v} n p L → L.index ≤ K.index

def MaxPsi (n p : ℕ) (K J : Subgroup G) : Prop :=
  J ≤ K ∧ Good.{u,v} (psi n) p J ∧ ∀ L : Subgroup G, L ≤ K →
    Good.{u,v} (psi n) p L → L.index ≤ J.index

structure Pad (G : Type u) [Group G] (n p : ℕ) : Prop where
  pos : 0 < n
  hd : Nat.card G ∣ n
  full : 5040 ∣ n
  prime : p.Prime
  large : 7 < p

namespace Pad

omit [Finite G] in
theorem th (h : Pad G n p) : Scheme (theta n) n :=
  (theta_scheme h.pos ((by decide : 10 ∣ 5040).trans h.full)).1

omit [Finite G] in
theorem ps (h : Pad G n p) : Scheme (psi n) n :=
  (psi_scheme h.pos ((by decide : 70 ∣ 5040).trans h.full)).1

theorem two (h : Pad G n p) :
    ∃ K J : Subgroup G, MaxBoth.{u,v} n p K ∧ MaxPsi.{u,v} n p K J := by
  have : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G))
    SetLike.coe_injective
  let := Fintype.ofFinite (Subgroup G)
  have ht {c : Box} (hs : Scheme c n) : Good.{u,v} c p (⊤ : Subgroup G) := by
    refine ⟨inferInstance,by rw [index_top];exact h.prime.not_dvd_one,?_⟩
    intro ft
    exact trivial_bound (hs.of_dvd ((index_dvd_card _).trans h.hd)) index_top
  let S := (univ : Finset (Subgroup G)).filter (Both.{u,v} n p)
  obtain ⟨K,hK,hk⟩ := exists_max_image S Subgroup.index
    ⟨⊤,mem_filter.mpr ⟨mem_univ _,ht h.th,ht h.ps⟩⟩
  have hb : Both.{u,v} n p K := (mem_filter.mp hK).2
  let T := (univ : Finset (Subgroup G)).filter fun L => L ≤ K ∧ Good.{u,v} (psi n) p L
  obtain ⟨J,hJ,hj⟩ := exists_max_image T Subgroup.index
    ⟨K,mem_filter.mpr ⟨mem_univ _,le_rfl,hb.2⟩⟩
  have he := (mem_filter.mp hJ).2
  exact ⟨K,J,⟨hb,fun L hL => hk L (mem_filter.mpr ⟨mem_univ _,hL⟩)⟩,
    he.1,he.2,fun L hl hb => hj L (mem_filter.mpr ⟨mem_univ _,hl,hb⟩)⟩

end Pad

variable {Q : Type w} [Group Q] [Fintype Q] {J : Subgroup G}

omit [Fintype Q] in
private theorem trivial_of_index (f : K →* Q) (h : (f.ker.map K.subtype).normalCore.index ≤ K.index)
    (x : K) : f x = 1 := by
  let T := (f.ker.map K.subtype).normalCore
  have ht : T ≤ K := (normalCore_le _).trans (map_subtype_le _)
  have he : K ≤ T := by
    by_contra hb
    exact h.not_gt (index_strictAnti (lt_of_le_not_ge ht hb))
  obtain ⟨y,hy,hy'⟩ := (f.ker.map K.subtype).normalCore_le (he x.property)
  exact MonoidHom.mem_ker.mp (show x ∈ f.ker from (show y = x from Subtype.ext hy') ▸ hy)

theorem MaxBoth.trivial (h : Pad G n p) (hk : MaxBoth.{u,v} n p K)
    (hq : ¬p ∣ Nat.card Q) (hd : Nat.card Q ∣ n)
    (ht : UnitBound.{w,v} (theta n) Q) (hs : UnitBound.{w,v} (psi n) Q) (f : K →* Q) (x : K) :
    f x = 1 := by
  have : K.Normal := hk.1.1.choose
  exact trivial_of_index f (hk.2 _ ⟨Good.reduce h.prime hq (h.th.of_dvd h.hd) (h.th.of_dvd hd) ht hk.1.1 f,
    Good.reduce h.prime hq (h.ps.of_dvd h.hd) (h.ps.of_dvd hd) hs hk.1.2 f⟩) x

theorem MaxPsi.trivial (h : Pad G n p) (hj : MaxPsi.{u,v} n p K J)
    (hq : ¬p ∣ Nat.card Q) (hd : Nat.card Q ∣ n)
    (hs : UnitBound.{w,v} (psi n) Q) (f : J →* Q) (x : J) : f x = 1 := by
  have : J.Normal := hj.2.1.choose
  exact trivial_of_index f (hj.2.2 _ (((normalCore_le _).trans (map_subtype_le _)).trans hj.1)
    (Good.reduce h.prime hq (h.ps.of_dvd h.hd) (h.ps.of_dvd hd) hs hj.2.1 f)) x

theorem Pad.minima (h : Pad G n p) (hk : MaxBoth.{u,v} n p K) (hj : MaxPsi.{u,v} n p K J) :
    (∀ U : Subgroup K, U ≠ ⊤ → 7 ≤ U.index) ∧ (∀ U : Subgroup J, U ≠ ⊤ → 7 ≤ U.index) := by
  have hq : ¬p ∣ Nat.card (Perm (Fin 6)) := by
    rw [Nat.card_perm,Nat.card_fin]
    exact fun hd => h.large.not_ge ((h.prime.dvd_factorial.mp hd).trans (by decide))
  have hd : Nat.card (Perm (Fin 6)) ∣ n := by rw [six_perm_card];exact (by decide : 720 ∣ 5040).trans h.full
  have h720 := (by decide : 720 ∣ 5040).trans h.full
  have h360 := (by decide : 360 ∣ 5040).trans h.full
  have ht : UnitBound.{0,v} (theta n) (Perm (Fin 6)) :=
    six_perm_bound (h.th.of_dvd h720) (alternatingSix_theta h.pos h360)
  have hs : UnitBound.{0,v} (psi n) (Perm (Fin 6)) :=
    six_perm_bound (h.ps.of_dvd h720) (alternatingSix_psi h.pos h360 ((by decide : 70 ∣ 5040).trans h.full))
  exact ⟨min_seven_of_no_maps (hk.trivial h hq hd ht hs),min_seven_of_no_maps (hj.trivial h hq hd hs)⟩

end HerzogSchonheim.Exponents

