module

public import HerzogSchonheim.InnerActive

/-! # Three disjoint cosets cannot have all three pairwise gcds equal to two -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {A B C : Subgroup G} {a b c : G}
    {r s t : ℕ}

theorem triple_two (hG : ∀ U : Subgroup G, U ≠ ⊤ → 8 ≤ U.index)
    (ha : A.index = 2*r) (hb : B.index = 2*s) (hc : C.index = 2*t)
    (hrs : r.Coprime s) (hrt : r.Coprime t) (hst : s.Coprime t)
    (hab : Disjoint (a • (A : Set G)) (b • (B : Set G)))
    (hac : Disjoint (a • (A : Set G)) (c • (C : Set G)))
    (hbc : Disjoint (b • (B : Set G)) (c • (C : Set G))) : False := by
  let X := G ⧸ A
  let x : X := QuotientGroup.mk (1:G)
  let y := (QuotientGroup.mk (1:G) : G ⧸ B)
  have he : (B ⊓ C).index = s * (2*t) := by
    have hu := (half_eq (show Nat.card (G ⧸ B) = 2*s from hb) hc y
      (intransitive_of_disjoint hbc y)).resolve_right (not_not.mpr hst)
    have hy : stabilizer G y = B := stabilizer_quotient _
    have hl : B.relIndex C = s := by rw [← hy,relIndex,stabilizer_subgroupOf,index_stabilizer,hu]
    rw [index_inf,hl,hc]
  let S := orbit (B ⊓ C : Subgroup G) x
  have hh : r ≤ S.ncard := by
    have hu := orbit_multiple (B ⊓ C : Subgroup G) x
    rw [show Nat.card X = 2*r from ha,he,show (orbit (B ⊓ C : Subgroup G) x).ncard *
      (s*(2*t)) = 2 * (S.ncard*(s*t)) by unfold S;ac_rfl,Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hu
    exact Nat.le_of_dvd ((Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self _⟩)
      ((hrs.mul_right hrt).dvd_of_dvd_mul_right hu)
  have hf {D : Subgroup G} (hl : B ⊓ C ≤ D) {d : G} {k : ℕ} (hD : D.index = 2*k)
      (hk : r.Coprime k) (hd : Disjoint (a • (A : Set G)) (d • (D : Set G))) :
      D ≤ stabilizer G S := by
    have heq : S = orbit D x := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_
      · rintro _ ⟨g,rfl⟩
        exact ⟨⟨_,hl g.property⟩,rfl⟩
      exact ((half_eq (show Nat.card X = 2*r from ha) hD x (intransitive_of_disjoint hd x)).resolve_right
        (not_not.mpr hk)).le.trans hh
    rw [heq]
    exact fun g h => mem_stabilizer_iff.mpr (smul_orbit (⟨g,h⟩ : D) _)
  have hB := index_dvd_of_le (hf inf_le_left hb hrs hab)
  have hC := index_dvd_of_le (hf inf_le_right hc hrt hac)
  rw [hb] at hB
  rw [hc] at hC
  have h2 := Nat.dvd_gcd hB hC
  rw [Nat.gcd_mul_left,hst.gcd_eq_one,mul_one] at h2
  have ht : stabilizer G S = ⊤ := by
    by_contra hn
    have := hG _ hn
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  apply intransitive_of_disjoint hab x
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨g,rfl⟩ := exists_smul_eq G x z
  have hg : g • S = S := mem_stabilizer_iff.mp (show g ∈ stabilizer G S by rw [ht];trivial)
  obtain ⟨k,hk⟩ := show g • x ∈ S from hg ▸ Set.smul_mem_smul_set (a := g) (show x ∈ S from mem_orbit_self _)
  exact ⟨⟨_,k.property.1⟩,hk⟩

end HerzogSchonheim

