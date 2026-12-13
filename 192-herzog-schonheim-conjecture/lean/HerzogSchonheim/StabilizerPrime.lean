module

public import HerzogSchonheim.InnerActive

/-! # A prime in a point stabilizer propagates to all its nontrivial suborbits -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [MulAction G X] {p : ℕ}

private def generators (G : Type*) [Group G] [MulAction G X] (p : ℕ) (x : X) : Set G :=
  {u | u • x = x ∧ orderOf u = p}

omit [Finite G] in
private theorem conjugated (g : G) (x : X) :
    MulAut.conj g '' generators G p x = generators G p (g • x) := by
  ext u
  obtain ⟨v,rfl⟩ := (MulAut.conj g).surjective u
  have he : MulAut.conj g v ∈ MulAut.conj g '' generators G p x ↔ v ∈ generators G p x :=
    ⟨fun ⟨u,hu,hu'⟩ => (MulAut.conj g).injective hu' ▸ hu, fun hv => ⟨v,hv,rfl⟩⟩
  rw [he]
  change v • x = x ∧ orderOf v = p ↔ (g*v*g⁻¹) • (g • x) = g • x ∧ orderOf (g*v*g⁻¹) = p
  rw [mul_smul,inv_smul_smul,mul_smul,(MulAction.injective g).eq_iff,show orderOf (g*v*g⁻¹) = orderOf v from (MulAut.conj g).orderOf_eq v]

theorem stabilizer_prime [IsPreprimitive G X] [Nontrivial X] [FaithfulSMul G X]
    (hp : p.Prime) {x y : X} (hxy : x ≠ y) (ha : p ∣ Nat.card (stabilizer G x)) :
    p ∣ (stabilizer (stabilizer G x) y).normalCore.index := by
  let : Fact p.Prime := ⟨hp⟩
  let A := stabilizer G x
  let S := generators G p x
  let L := (stabilizer A y).normalCore
  by_contra hn
  have hs : S ⊆ generators G p y := by
    rintro u ⟨hx,hu⟩
    let a : A := ⟨u,mem_stabilizer_iff.mpr hx⟩
    have hc : Nat.card (zpowers a) = p := by rw [Nat.card_zpowers,← orderOf_coe a];exact hu
    have hco : Nat.Coprime (Nat.card (zpowers a)) L.index := by
      rw [hc]
      exact hp.coprime_iff_not_dvd.mpr hn
    have hle : zpowers a ≤ L := relIndex_eq_one.mp
      (Nat.eq_one_of_dvd_coprimes hco (relIndex_dvd_card _ _) (relIndex_dvd_index_of_normal _ _))
    exact ⟨mem_stabilizer_iff.mp ((stabilizer A y).normalCore_le (hle (mem_zpowers a))),hu⟩
  obtain ⟨g,rfl⟩ := exists_smul_eq G x y
  rw [← conjugated] at hs
  let W := (stabilizer (MulAut G) S).comap (MulAut.conj : G →* MulAut G)
  have hg : g ∈ W := mem_stabilizer_iff.mpr (Set.eq_of_subset_of_ncard_le hs
    (Set.ncard_image_le (s := S) (f := MulAut.conj g))).symm
  have hl : A ≤ W := by
    intro a ha'
    apply mem_stabilizer_iff.mpr
    exact (conjugated (p := p) a x).trans (by rw [mem_stabilizer_iff.mp ha'])
  have ht := (IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G x).2 W
    (lt_of_le_not_ge hl (fun h => hxy (mem_stabilizer_iff.mp (h hg)).symm))
  obtain ⟨a,ho⟩ := exists_prime_orderOf_dvd_card' p ha
  have hm : a.val ∈ S := ⟨mem_stabilizer_iff.mp a.property,(orderOf_coe a).trans ho⟩
  have he : a.val = 1 := by
    apply eq_of_smul_eq_smul (α := X)
    intro z
    obtain ⟨t,rfl⟩ := exists_smul_eq G x z
    have hw : generators G p (t • x) = S := (conjugated t x).symm.trans
      (mem_stabilizer_iff.mp (show t ∈ W by rw [ht];trivial))
    rw [one_smul]
    exact (show a.val ∈ generators G p (t • x) by rw [hw];exact hm).1
  exact hp.ne_one (ho.symm.trans ((orderOf_coe a).symm.trans (he ▸ orderOf_one)))

end HerzogSchonheim

