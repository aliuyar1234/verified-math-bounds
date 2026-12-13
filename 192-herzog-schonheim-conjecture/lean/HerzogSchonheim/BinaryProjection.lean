module

public import HerzogSchonheim.BinarySection
public import HerzogSchonheim.EightSeventy

/-! # Eliminating the binary seven-point quotients and controlling eight points -/

public section
namespace HerzogSchonheim.Exponents
open Subgroup MulAction Equiv
open scoped Classical
universe u v
variable {G : Type u} [Group G] [Finite G] {K J : Subgroup G} {p n : ℕ}

theorem binary_order (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    {A : Subgroup G} (ha : A.index = 7) (h5 : ¬5 ∣ A.normalCore.index) :
    A.normalCore.index ∣ 168 := by
  let X := G ⧸ A
  let := Fintype.ofFinite X
  let := Classical.typeDecidableEq X
  have hc : Nat.card X = 7 := ha
  have hn : A ≠ ⊤ := by intro h;rw [h,index_top] at ha;omega
  have hpr : IsPreprimitive G X := primitive_of_min (by decide : Nat.Prime 7) hG hn (by omega)
  let f := toPermHom G X
  let e : MulActionHom (⇑f.rangeRestrict) X X := ⟨id,fun _ _ => rfl⟩
  have hpr' : IsPreprimitive f.range X := IsPreprimitive.of_surjective (f := e) Function.surjective_id
  have he : A.normalCore.index = Nat.card f.range := by rw [normalCore_eq_ker,index_ker]
  let π := f.rangeRestrict
  have hsur : Function.Surjective π := f.rangeRestrict_surjective
  have hi (V : Subgroup f.range) : (V.comap π).index = V.index := index_comap_of_surjective V hsur
  rw [he] at h5 ⊢
  refine seven_image_card f.range hc h5 ?_
  intro V hv
  rw [← hi]
  apply hG
  intro ht
  exact hv (index_eq_one.mp ((hi V).symm.trans (index_eq_one.mpr ht)))

theorem MaxPsi.no_binary (h : Pad G n p) (hk : MaxBoth.{u,v} n p K) (hj : MaxPsi.{u,v} n p K J)
    {A : Subgroup J} (ha : A.index = 7) : 5 ∣ A.normalCore.index := by
  by_contra h5
  have hd := binary_order (h.minima hk hj).2 ha h5
  let := Fintype.ofFinite (J ⧸ A.normalCore)
  have ht : UnitBound.{u,v} (psi n) (J ⧸ A.normalCore) :=
    dvd168_psi hd h.pos ((by decide : 168 ∣ 5040).trans h.full) ((by decide : 70 ∣ 5040).trans h.full)
  have hp : ¬p ∣ A.normalCore.index := by
    intro he
    have := h.prime.dvd_factorial.mp (he.trans A.index_normalCore_dvd_factorial_index)
    have := h.large
    omega
  have hh : A.normalCore = ⊤ := by
    refine top_unique fun x _ => (QuotientGroup.eq_one_iff _).mp ?_
    exact hj.trivial h hp (hd.trans ((by decide : 168 ∣ 5040).trans h.full)) ht
      (QuotientGroup.mk' A.normalCore) x
  have he := top_unique (hh.ge.trans A.normalCore_le)
  rw [he,index_top] at ha
  contradiction

theorem affine_bound (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    {A : Subgroup G} (ha : A.index = 8) (hf : HasSevenFactor A)
    (hn : 0 < n) (hu : 5040 ∣ n) (hd : Nat.card G ∣ n) [Fintype (G ⧸ A.normalCore)] :
    UnitBound.{u,v} (psi n) (G ⧸ A.normalCore) := by
  have hm := hf.no_five hG ha
  obtain ⟨U,hU,h7,h5⟩ := hf
  have he := normal_le_normalCore.mpr hU
  let R := U.normalCore.map (QuotientGroup.mk' A.normalCore)
  have hr : R.index = U.normalCore.index :=
    Nat.card_congr (QuotientGroup.quotientQuotientEquivQuotient A.normalCore U.normalCore he).toEquiv
  have hs : Nat.card R * U.normalCore.index = A.normalCore.index := hr ▸ R.card_mul_index
  have hb : 7 ∣ U.normalCore.index := h7 ▸ index_dvd_of_le U.normalCore_le
  have hc : Nat.card R ∣ 2^7*3^2 := by
    have ho := A.index_normalCore_dvd_factorial_index
    rw [ha] at ho
    have hh := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hm).symm.dvd_of_dvd_mul_left
      (show A.normalCore.index ∣ 5*(7*(2^7*3^2)) from ho)
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7)
      ((Nat.mul_dvd_mul hb (dvd_refl (Nat.card R))).trans
        ((dvd_of_eq ((mul_comm _ _).trans hs)).trans hh))
  have := solvable_two_three hc
  let := Fintype.ofFinite R
  let := Fintype.ofFinite ((G ⧸ A.normalCore) ⧸ R)
  have h70 := (by decide : 70 ∣ 5040).trans hu
  have hps : Scheme (psi n) (Nat.card (G ⧸ A.normalCore)) :=
    (psi_scheme hn h70).1.of_dvd (A.normalCore.index_dvd_card.trans hd)
  intro I
  exact UnitBound.extend hps (solvable_comparison (hps.of_dvd R.card_subgroup_dvd_card))
    (dvd168_psi ((dvd_of_eq hr).trans (binary_order hG h7 h5)) hn
      ((by decide : 168 ∣ 5040).trans hu) h70)

theorem MaxPsi.affine (h : Pad G n p) (hk : MaxBoth.{u,v} n p K) (hj : MaxPsi.{u,v} n p K J)
    {A : Subgroup K} (ha : A.index = 8) (hf : HasSevenFactor A) :
    J.subgroupOf K ≤ A.normalCore := by
  let := Fintype.ofFinite (K ⧸ A.normalCore)
  have hd := A.normalCore.index_dvd_card.trans (K.card_subgroup_dvd_card.trans h.hd)
  have hp : ¬p ∣ A.normalCore.index := by
    intro he
    have hh := h.prime.dvd_factorial.mp (he.trans A.index_normalCore_dvd_factorial_index)
    have := h.large
    have : p ≠ 8 := fun e => (by decide : ¬Nat.Prime 8) (e ▸ h.prime)
    omega
  have hb : UnitBound.{u,v} (psi n) (K ⧸ A.normalCore) :=
    affine_bound (h.minima hk hj).1 ha hf h.pos h.full (K.card_subgroup_dvd_card.trans h.hd)
  let f := (QuotientGroup.mk' A.normalCore).comp (Subgroup.inclusion hj.1)
  intro x hx
  exact (QuotientGroup.eq_one_iff _).mp (hj.trivial h hp hd hb f ⟨x.val,hx⟩)

end HerzogSchonheim.Exponents

