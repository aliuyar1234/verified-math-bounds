module

public import HerzogSchonheim.Flips
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Counting the distinct label characters of the block kernel -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical
variable {G X : Type*} [Group G] [MulAction G X]

private theorem flip_sum (x y : ZMod 2) :
    (if x+y = 0 then (1:ℚ) else -1) =
      (if x = 0 then (1:ℚ) else -1) * (if y = 0 then (1:ℚ) else -1) := by
  revert x y
  decide +kernel

theorem flip_count [Finite G] [Fintype X] (v : G → X → ZMod 2)
    (hv : ∀ g h : G, ∀ x, v (g*h) x = v g (h • x) + v h x)
    {N L : Subgroup G} [L.Normal] (hk : ∀ g ∈ N, ∀ x : X, g • x = x)
    (hl : ∀ g ∈ L, ∀ x, v g x = 0)
    (hi : ∀ x y, x ≠ y → ∃ g ∈ N, v g x ≠ v g y) : Nat.card X ≤ L.relIndex N := by
  let W := N ⧸ (L.subgroupOf N)
  let := Fintype.ofFinite W
  let F (x : X) : N →* ℚ := {
    toFun g := if v g x = 0 then 1 else -1
    map_one' := by
      have hh := hv 1 1 x
      simp at hh
      simp [hh]
    map_mul' g h := by
      change (if v (g.val*h.val) x = 0 then (1:ℚ) else -1) = _
      rw [hv,hk _ h.property,flip_sum] }
  have hk' (x : X) : L.subgroupOf N ≤ (F x).ker := fun g h =>
    MonoidHom.mem_ker.mpr (ite_eq_left (hl g h x))
  let χ (x : X) : W →* ℚ := QuotientGroup.lift _ (F x) (hk' x)
  have he : Function.Injective χ := by
    intro x y he
    by_contra hn
    obtain ⟨g,hg,hne⟩ := hi x y hn
    have hu := DFunLike.congr_fun he (QuotientGroup.mk (⟨g,hg⟩ : N))
    change (if v g x = 0 then (1:ℚ) else -1) = (if v g y = 0 then (1:ℚ) else -1) at hu
    exact hne ((by decide : ∀ a b : ZMod 2,
      (if a = 0 then (1:ℚ) else -1) = (if b = 0 then (1:ℚ) else -1) → a = b) _ _ hu)
  have hh := ((linearIndependent_monoidHom W ℚ).comp χ he).fintype_card_le_finrank
  rw [Module.finrank_pi,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card] at hh
  exact hh

theorem flip_agreement [Finite G] {N : Subgroup G} (v : G → X → ZMod 2)
    (hv : ∀ g h : G, ∀ x, v (g*h) x = v g (h • x) + v h x)
    {x y : X} (hk : N ≤ fixingSubgroup G ({x,y} : Set X))
    (h2 : ∀ U : Subgroup G, N ≤ U → U.relIndex (fixingSubgroup G ({x,y} : Set X)) ≠ 2)
    (he : ∀ g ∈ N, v g x = v g y) (g : G) (hx : g • x = x) (hy : g • y = y) :
    v g x = v g y := by
  let D := fixingSubgroup G ({x,y} : Set X)
  let F : D →* Multiplicative (ZMod 2) := {
    toFun k := Multiplicative.ofAdd (v k x - v k y)
    map_one' := by
      have hx' := hv 1 1 x
      have hy' := hv 1 1 y
      simp at hx' hy'
      simp [hx',hy']
    map_mul' k l := by
      have h := (mem_fixingSubgroup_iff G).mp l.property
      apply Multiplicative.toAdd.injective
      change v (k.val*l.val) x - v (k.val*l.val) y =
        v k x - v k y + (v l x - v l y)
      rw [hv,hv,h x (by simp),h y (by simp)]
      abel }
  have hM : N ≤ F.ker.map D.subtype := fun k h =>
    ⟨⟨k,hk h⟩,MonoidHom.mem_ker.mpr (by simp [F,he _ h]),rfl⟩
  have hn := h2 _ hM
  change (F.ker.map D.subtype).relIndex D ≠ 2 at hn
  rw [relIndex,← comap_subtype,comap_map_eq,D.subtype.ker_eq_bot D.subtype_injective,sup_bot_eq] at hn
  have hd : F.ker.index ≤ 2 := by
    rw [index_ker]
    exact (Nat.card_le_card_of_injective _ F.range.subtype_injective).trans_eq
      ((Nat.card_congr Multiplicative.toAdd).trans (by simp))
  have hp : F.ker.index ≠ 0 := index_ne_zero_of_finite
  have ht := index_eq_one.mp (show F.ker.index = 1 by omega)
  have hg : g ∈ D := (mem_fixingSubgroup_iff G).mpr (by simp [hx,hy])
  have hh := MonoidHom.mem_ker.mp (show (⟨g,hg⟩ : D) ∈ F.ker by rw [ht];trivial)
  exact sub_eq_zero.mp (congrArg Multiplicative.toAdd hh)

end HerzogSchonheim
