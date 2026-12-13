module

public import HerzogSchonheim.TenSylow

/-! # The coset action of a cyclic group of order eight -/

public section
namespace HerzogSchonheim.Exponents
open MulAction Subgroup Equiv Perm Finset
open scoped Classical Pointwise
variable {X : Type*} [Fintype X] [DecidableEq X] {M : Subgroup (Perm X)} [IsPreprimitive M X]

theorem ten_cosets (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) (hm : Nat.card M = 720)
    {a : M} (ho : orderOf a = 8) :
    (fixedBy (M ⧸ zpowers a) a).ncard = 2 ∧
    fixedBy (M ⧸ zpowers a) (a^4) ⊆ fixedBy (M ⧸ zpowers a) a := by
  let L := zpowers a
  let Y := M ⧸ L
  let y : Y := QuotientGroup.mk (1:M)
  let t := a^4
  let F := fixedBy X t
  let K := stabilizer M F
  have ht : orderOf t = 2 := by unfold t;rw [orderOf_pow' _ (by decide),ho];decide
  have hf : F.ncard = 2 := ten_fix_two hc hs hG t ht
  have ha : a ∈ K := (fixedBy_mem_fixedBy_of_commute ((Commute.refl a).pow_left 4))
  have hl : L ≤ K := zpowers_le.mpr ha
  have hk : Nat.card K = 16 := by
    have hh := K.index_mul_card
    have hi : K.index = 45 := by
      rw [show K = _ from rfl,index_of_set (by rw [hf];exact ten_two hc hs hG),hf,hc]
      decide
    rw [hi,hm] at hh
    omega
  have hy : stabilizer M y = L := stabilizer_quotient _
  have hor : (orbit K y).ncard = 2 := by
    have hh := L.relIndex_mul_card K
    rw [inf_of_le_left hl,show Nat.card L = 8 by unfold L;rw [Nat.card_zpowers,ho],hk] at hh
    rw [← index_stabilizer,← stabilizer_subgroupOf,hy]
    change L.relIndex K = 2
    omega
  have h1 : a • y = y := mem_stabilizer_iff.mp (by rw [hy];exact mem_zpowers _)
  have he : orbit K y ⊆ fixedBy Y a := by
    intro z hz
    by_cases h : y = z
    · subst z;exact h1
    have he : ({y,z} : Set Y) = orbit K y :=
      Set.eq_of_subset_of_ncard_le (Set.pair_subset (mem_orbit_self _) hz)
        (by rw [Set.ncard_pair h,hor])
    have hm : a • z ∈ orbit K y := mem_orbit_trans (show a • z ∈ orbit K z from ⟨⟨a,ha⟩,rfl⟩) hz
    rw [← he] at hm
    exact Or.resolve_left hm (fun h' => h (MulAction.injective a (h1.trans h'.symm)))
  have hs' : fixedBy Y t ⊆ orbit K y := by
    intro z hz
    obtain ⟨g,rfl⟩ := exists_smul_eq M y z
    have hu : MulAut.conj g⁻¹ t ∈ L := by
      rw [← hy,mem_stabilizer_iff,MulAut.conj_apply,inv_inv,mul_smul,mul_smul]
      rw [show t • g • y = g • y from hz,inv_smul_smul]
    have ht' : orderOf (MulAut.conj g⁻¹ t) = 2 := (MulEquiv.orderOf_eq _ _).trans ht
    obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hu)
    rw [← hi',orderOf_pow,ho] at ht'
    rw [ho] at hi
    have hi4 : i = 4 := (by decide : ∀ i ∈ range 8, 8 / Nat.gcd 8 i = 2 → i = 4) i hi ht'
    rw [hi4,MulAut.conj_apply,inv_inv] at hi'
    have hK : g⁻¹ ∈ K := by
      apply mem_stabilizer_iff.mpr
      unfold F
      rw [smul_fixedBy,inv_inv,← hi']
    exact ⟨⟨g,K.inv_mem_iff.mp hK⟩,rfl⟩
  have he' : fixedBy Y a = orbit K y := Set.Subset.antisymm
    (fun z hz => hs' (by simpa [t] using mem_fixedBy_zpow hz (4:ℤ))) he
  exact ⟨(congrArg Set.ncard he').trans hor,hs'.trans he⟩

theorem ten_small (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) : Nat.card M = 360 := by
  rcases ten_limits hc hs hG with h|h|h
  · exact h
  swap
  · exact (ten_no_large hc hs hG h).elim
  obtain ⟨a,ha⟩ := ten_order_eight hc hs hG h
  obtain ⟨hf,hu⟩ := ten_cosets hc hs hG h ha
  let Y := M ⧸ zpowers a
  let := Fintype.ofFinite Y
  let := Classical.typeDecidableEq Y
  let f := toPermHom M Y
  have hy : Nat.card Y = 90 := by
    have hh := (zpowers a).index_mul_card
    rw [Nat.card_zpowers,ha,h] at hh
    change (zpowers a).index = 90
    omega
  have h8 : (f a)^8 = 1 := by rw [← map_pow,← ha,pow_orderOf_eq_one,map_one]
  have hs : (f a).support ⊆ ((f a)^4).support := by
    intro y hy
    rw [← map_pow,mem_support]
    exact fun e => mem_support.mp hy (hu e)
  have he : (f a).support.card = 88 := by
    have hh : fixedBy Y a = (↑(f a).support : Set Y)ᶜ := by
      ext x
      change f a x = x ↔ _
      simp [mem_support]
    change (fixedBy Y a).ncard = 2 at hf
    rw [hh,Set.ncard_compl,Set.ncard_coe_finset,hy] at hf
    omega
  have hh := uniform_sign (f a) (.inr rfl) h8 hs
  rw [even_image (fun V h => (by decide : 7 ≤ 8).trans (hG V h)) f,he] at hh
  contradiction

end HerzogSchonheim.Exponents

