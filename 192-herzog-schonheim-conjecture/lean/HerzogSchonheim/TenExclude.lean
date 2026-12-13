module

public import HerzogSchonheim.TenCosets
public import HerzogSchonheim.InnerResidual

/-! # Elimination of degree ten in the innermost residual -/

public section
namespace HerzogSchonheim.Exponents
open Subgroup MulAction Equiv
open scoped Classical
universe u v
variable {G : Type u} [Group G] [Finite G] {J H : Subgroup G} {p n : ℕ}

theorem MaxRated.no_ten [J.Normal] (h : Pad G n p) (hh : MaxRated.{u,v} n p J H)
    (hG : ∀ U : Subgroup H, U ≠ ⊤ → 8 ≤ U.index)
    (A : Subgroup H) (hs : Smooth235 A.normalCore.index) (ha : A.index = 10) : False := by
  let X := H ⧸ A
  let := Fintype.ofFinite X
  let := Classical.typeDecidableEq X
  have hc : Nat.card X = 10 := ha
  have hn : A ≠ ⊤ := by intro h;rw [h,index_top] at ha;omega
  have hpr : IsPreprimitive H X := primitive_of_min (by decide : Nat.Prime 7)
    (fun V h => (by decide : 7 ≤ 8).trans (hG V h)) hn (by omega)
  let f := toPermHom H X
  let e : MulActionHom (⇑f.rangeRestrict) X X := ⟨id,fun _ _ => rfl⟩
  have hpr' : IsPreprimitive f.range X := IsPreprimitive.of_surjective (f := e) Function.surjective_id
  have he : A.normalCore.index = Nat.card f.range := by rw [normalCore_eq_ker,index_ker]
  let π := f.rangeRestrict
  have hsur : Function.Surjective π := f.rangeRestrict_surjective
  have hm (V : Subgroup f.range) (hv : V ≠ ⊤) : 8 ≤ V.index := by
    have hi : (V.comap π).index = V.index := index_comap_of_surjective V hsur
    rw [← hi]
    exact hG _ (fun ht => hv (index_eq_one.mp (hi.symm.trans (index_eq_one.mpr ht))))
  rw [he] at hs
  have : IsSimpleGroup f.range := primitive_simple hs (.inl hc) hm
  have ht := ten_small hc hs hm
  have hq : ¬p ∣ Nat.card f.range := fun hd => by have := hs p h.prime hd;have := h.large;omega
  have hd : 360 ∣ n := (by decide : 360 ∣ 5040).trans h.full
  have hb : UnitBound.{u,v} (psi n) f.range :=
    simple360_psi ht (ten_clean hc hs hm (.inl ht)) h.pos hd ((by decide : 70 ∣ 5040).trans h.full)
  obtain ⟨z,hz⟩ := exists_ne (1 : f.range)
  obtain ⟨x,rfl⟩ := hsur z
  exact hz (hh.trivial h hq (by rw [ht];exact hd) hb π x)

end HerzogSchonheim.Exponents

