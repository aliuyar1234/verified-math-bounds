module

public import HerzogSchonheim.Cube
public import Mathlib.GroupTheory.GroupAction.Blocks

/-! # A seven-point action from a group of affine transformations -/

public section
namespace HerzogSchonheim.Cube
open MulAction Subgroup Equiv
open scoped Classical
variable {G : Type*} [Group G]

theorem small_orbit {X : Type*} [Finite X] [MulAction G X] [Nonempty X]
    (hc : Nat.card X = 15) (hn : ∀ x : X, orbit G x ≠ Set.univ) :
    ∃ x : X, (stabilizer G x).index ≤ 7 := by
  by_contra! h
  let x : X := Classical.arbitrary _
  obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr (hn x)
  have he : orbit G x ≠ orbit G y := by
    intro he
    exact hy (show y ∈ orbit G x by rw [he];exact mem_orbit_self _)
  have hd := (orbit.eq_or_disjoint (G := G) x y).resolve_left he
  have hh := Set.ncard_le_card (orbit G x ∪ orbit G y)
  rw [Set.ncard_union_eq hd,← index_stabilizer,← index_stabilizer,hc] at hh
  have := h x
  have := h y
  omega

private theorem from_linear (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (F : G →* A) (h7 : 7 ∣ F.ker.index) : ∃ U : Subgroup G, F.ker ≤ U ∧ U.index = 7 := by
  let f : G →* L := AffineEquiv.linearHom.comp F
  have he : ∃ g : G, ∃ x : V, f g x ≠ x := by
    by_contra! h
    let B : A →* L := AffineEquiv.linearHom
    have hc : Nat.card B.ker = 8 := by
      have hh := card_ker_mul_card_of_surjective (f := B) (by
        intro a
        exact ⟨AffineEquiv.ofLinearEquiv a (0 : V) 0,AffineEquiv.linear_ofLinearEquiv _ _ _⟩)
      rw [linear_size,affine_size] at hh
      omega
    have hl : F.range ≤ B.ker := by
      rintro _ ⟨g,rfl⟩
      apply MonoidHom.mem_ker.mpr
      exact LinearEquiv.ext (h g)
    rw [index_ker] at h7
    have hu := h7.trans (card_dvd_of_le hl)
    rw [hc] at hu
    contradiction
  obtain ⟨g,x,hx⟩ := he
  let := MulAction.compHom V f
  let U := stabilizer G x
  have hn : U ≠ ⊤ := fun e => hx (mem_stabilizer_iff.mp (show g ∈ U by rw [e];trivial))
  have hs : orbit G x ≠ Set.univ := by
    intro ht
    obtain ⟨u,hu⟩ := (show (0:V) ∈ orbit G x by rw [ht];trivial)
    change f u x = 0 at hu
    have he := (f u).injective (hu.trans (map_zero _).symm)
    exact hx (by rw [he,map_zero])
  have ht := Set.ncard_lt_card hs
  rw [← index_stabilizer,points] at ht
  have hu := hG U hn
  refine ⟨U,?_,le_antisymm (Nat.le_of_lt_succ ht) hu⟩
  intro k hk
  apply mem_stabilizer_iff.mpr
  change f k x = x
  rw [show f k = 1 from (show AffineEquiv.linearHom (F k) = (1:L) by rw [MonoidHom.mem_ker.mp hk,map_one])]
  rfl

theorem affine_factor (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (f : G →* alternatingGroup V) (h5 : ¬5 ∣ f.ker.index) (h7 : 7 ∣ f.ker.index) :
    ∃ U : Subgroup G, f.ker ≤ U ∧ U.index = 7 := by
  let X := alternatingGroup V ⧸ rotations.range
  let := MulAction.compHom X f
  have hc : Nat.card X = 15 := index_fifteen
  have hl (x : X) : f.ker ≤ stabilizer G x := by
    intro k hk
    apply mem_stabilizer_iff.mpr
    change f k • x = x
    rw [MonoidHom.mem_ker.mp hk,one_smul]
  have hn (x : X) : orbit G x ≠ Set.univ := by
    intro he
    have hu := index_dvd_of_le (hl x)
    rw [index_stabilizer,he,Set.ncard_univ,hc] at hu
    exact h5 ((by decide : 5 ∣ 15).trans hu)
  obtain ⟨x,hx⟩ := small_orbit hc hn
  by_cases hu : stabilizer G x = ⊤
  swap
  · exact ⟨_,hl x,le_antisymm hx (hG _ hu)⟩
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  let g := (MulAut.conj a⁻¹).toMonoidHom.comp f
  have hg (k : G) : g k ∈ rotations.range := by
    have hh := mem_stabilizer_iff.mp
      (show k ∈ stabilizer G (QuotientGroup.mk a : X) by rw [hu];trivial)
    change (QuotientGroup.mk (f k * a) : X) = QuotientGroup.mk a at hh
    change a⁻¹*f k*(a⁻¹)⁻¹ ∈ rotations.range
    rw [inv_inv,mul_assoc]
    exact QuotientGroup.eq.mp hh.symm
  let e := MonoidHom.ofInjective rotations_inj
  let F : G →* A := e.symm.toMonoidHom.comp (g.codRestrict _ hg)
  have hf : F.ker = f.ker := by
    ext k
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    change e.symm (⟨g k,hg k⟩ : rotations.range) = 1 ↔ f k = 1
    rw [← map_one e.symm,e.symm.injective.eq_iff,Subtype.ext_iff]
    change MulAut.conj a⁻¹ (f k) = 1 ↔ _
    rw [← map_one (MulAut.conj a⁻¹),(MulAut.conj a⁻¹).injective.eq_iff,map_one]
  rw [← hf] at h7 ⊢
  exact from_linear hG F h7

end HerzogSchonheim.Cube

