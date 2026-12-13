module

public import HerzogSchonheim.TenOrders
import all HerzogSchonheim.RankThree

/-! # A subdegree equal to a prime uses its whole power in the point stabilizer -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] {p : ℕ}

omit [Finite G] in
private theorem fix_prime_neighbors (hp : p.Prime) {A : Subgroup G} {y : X}
    (h : (orbit A y).ncard = p) {u : G} (hu : u ∈ A) (hy : u • y = y)
    (ho : orderOf u = p) {z : X} (hz : z ∈ orbit A y) : u • z = z := by
  let P := zpowers u
  have hh : IsPGroup p P := IsPGroup.of_card (n := 1) (by rw [show P = _ from rfl,
    Nat.card_zpowers,ho,pow_one])
  by_contra hn
  have hm := moving_large hp hh (x := z) (fun hf => hn (hf (⟨u,mem_zpowers _⟩ : P)))
  have ht : P ≤ A := zpowers_le.mpr hu
  have he : orbit P z = orbit A y := by
    refine Set.eq_of_subset_of_ncard_le ?_ (h.le.trans hm)
    rintro _ ⟨g,rfl⟩
    exact mem_orbit_trans (show g • z ∈ orbit A z from ⟨⟨_,ht g.property⟩,rfl⟩) hz
  have hv : y ∈ orbit P z := he.symm ▸ mem_orbit_self _
  obtain ⟨g,hg⟩ := mem_orbit_symm.mp hv
  have hle : P ≤ stabilizer G y := zpowers_le.mpr (mem_stabilizer_iff.mpr hy)
  have he' : z = y := hg.symm.trans (mem_stabilizer_iff.mp (hle g.property))
  exact hn (he'.symm ▸ hy)

theorem prime_edge [IsPreprimitive G X] [Nontrivial X] [FaithfulSMul G X]
    (hp : p.Prime) {x y : X} (_hxy : x ≠ y) (h : (orbit (stabilizer G x) y).ncard = p) :
    ¬p*p ∣ Nat.card (stabilizer G x) := by
  let : Fact p.Prime := ⟨hp⟩
  let A := stabilizer G x
  let B := stabilizer G y
  let T (a b : X) := {u : G | u • a = a ∧ u • b = b ∧ orderOf u = p}
  let W := (stabilizer (MulAut G) (T x y)).comap (MulAut.conj : G →* MulAut G)
  have aux (a b : X) (hab : (orbit (stabilizer G a) b).ncard = p) (g : G) (hg : g • a = a)
      (u : G) (hu : u ∈ T a b) : MulAut.conj g u ∈ T a b := by
    have hg' : g⁻¹ ∈ stabilizer G a := (stabilizer G a).inv_mem (mem_stabilizer_iff.mpr hg)
    have hm := fix_prime_neighbors hp hab (mem_stabilizer_iff.mpr hu.1) hu.2.1 hu.2.2
      (show g⁻¹ • b ∈ orbit (stabilizer G a) b from ⟨⟨_,hg'⟩,rfl⟩)
    exact ⟨by change (g*u*g⁻¹) • a = a;rw [mul_smul,mem_stabilizer_iff.mp hg',mul_smul,hu.1,hg],
      by change (g*u*g⁻¹) • b = b;rw [mul_smul,mul_smul,hm,smul_inv_smul],
      ((MulAut.conj g).orderOf_eq u).trans hu.2.2⟩
  have hs (g : G) (hg : g ∈ A ∨ g ∈ B) : g ∈ W := by
    apply mem_stabilizer_iff.mpr
    change MulAut.conj g '' T x y = T x y
    refine Set.eq_of_subset_of_ncard_le ?_
      (Set.ncard_image_of_injective _ (MulAut.conj g).injective).ge
    rintro _ ⟨u,hu,rfl⟩
    rcases hg with hg|hg
    · exact aux x y h _ (mem_stabilizer_iff.mp hg) _ hu
    have ht := aux y x ((paired _ _).trans h) _ (mem_stabilizer_iff.mp hg) u
      ⟨hu.2.1,hu.1,hu.2.2⟩
    exact ⟨ht.2.1,ht.1,ht.2.2⟩
  have ht : W = ⊤ := by
    apply (IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G x).2 W
    refine lt_of_le_not_ge (fun g hg => hs g (.inl hg)) ?_
    intro hl
    have hi : B.relIndex A = 1 := relIndex_eq_one.mpr (show A ≤ B from by
      have hh : B ≤ A := fun g hg => hl (hs g (.inr hg))
      exact (eq_of_le_of_card_ge hh (by
        have h1 := A.index_mul_card
        have h2 := B.index_mul_card
        have he : A.index = B.index := (index_stabilizer_of_transitive G x).trans
          (index_stabilizer_of_transitive G y).symm
        rw [he] at h1
        exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero index_ne_zero_of_finite)
          (h1.trans h2.symm)).le)).ge)
    rw [show B = stabilizer G y from rfl,relIndex,stabilizer_subgroupOf,index_stabilizer,h] at hi
    exact hp.ne_one hi
  intro hd
  have hi : B.relIndex A = p := by
    rw [show B = stabilizer G y from rfl,relIndex,stabilizer_subgroupOf,index_stabilizer];exact h
  have he := B.relIndex_mul_card A
  rw [hi] at he
  have hd' : p ∣ Nat.card (B ⊓ A : Subgroup G) :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp (by rwa [he])
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' p hd'
  have hm : u.val ∈ T x y := ⟨mem_stabilizer_iff.mp u.property.2,mem_stabilizer_iff.mp u.property.1,
    (orderOf_coe u).trans hu⟩
  have h1 : u.val = 1 := by
    apply eq_of_smul_eq_smul (α := X)
    intro z
    obtain ⟨g,rfl⟩ := exists_smul_eq G x z
    have hh : MulAut.conj g '' T x y = T x y := mem_stabilizer_iff.mp (show g ∈ W by rw [ht];trivial)
    obtain ⟨v,hv,hv'⟩ := hh.ge hm
    rw [← hv',MulAut.conj_apply,mul_smul,inv_smul_smul,mul_smul,hv.1,one_smul]
  exact hp.ne_one (hu.symm.trans ((orderOf_coe u).symm.trans (h1 ▸ orderOf_one)))

end HerzogSchonheim

