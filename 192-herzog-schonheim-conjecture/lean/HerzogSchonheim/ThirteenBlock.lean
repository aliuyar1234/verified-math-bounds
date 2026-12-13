module

public import HerzogSchonheim.ShortHalves
import all HerzogSchonheim.RankThree

/-! # The incompatible partners at degrees twenty-eight and thirty -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Finset
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {A B : Subgroup G} {a b : G}

set_option maxHeartbeats 1800000 in
theorem thirteen_pair (hG : ∀ U : Subgroup G, U ≠ ⊤ → 8 ≤ U.index)
    (ha : A.index = 28 ∨ A.index = 30) (hb : B.index = 30 ∨ B.index = 32 ∨ B.index = 40)
    (hne : A.index ≠ B.index) (hp : 13 ∣ A.normalCore.index)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) : False := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let X := G ⧸ A
  have hc : Nat.card X = A.index := rfl
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hn : ¬IsCoatom A := by
    intro h
    apply short_primitive ha hb hne hp _ hd
    rwa [← isCoatom_stabilizer_iff_preprimitive G (QuotientGroup.mk (1:G) : G ⧸ A),
      stabilizer_quotient]
  unfold IsCoatom at hn
  push Not at hn
  obtain ⟨C,hC,hne'⟩ := hn (by intro h;rw [h,index_top] at ha;omega)
  have hl := hG C hne'
  have hu := index_strictAnti hC
  have hdiv := index_dvd_of_le hC.le
  have h13 : 13 ∣ C.normalCore.index := by
    by_contra ht
    have := Exponents.action_lower (by decide : Nat.Prime 13) hC.le hp ht
    omega
  have hk := (by decide : Nat.Prime 13).dvd_factorial.mp (h13.trans C.index_normalCore_dvd_factorial_index)
  have he : 2*C.index = A.index := (by decide : ∀ k ∈ Ico 13 30, ∀ m ∈ [28,30],
    k < m → k ∣ m → 2*k = m) _ (mem_Ico.mpr (by omega)) _ (by simpa using ha) hu hdiv
  have ht : orbit B (QuotientGroup.mk (1:G) : G ⧸ C) = Set.univ := by
    rcases disjoint_or_full C B with ⟨g,hg⟩|h
    · obtain ⟨j,hj,hjd⟩ := active_partner (by decide : Nat.Prime 13) h13 (by omega)
        (by omega) hg.symm (by omega)
      exact False.elim ((by decide : ∀ k ∈ [14,15], ∀ j ∈ Icc 1 (k-13),
        ∀ m ∈ [30,32,40], 2*k ≠ m → ¬k.choose j ∣ m) _ (by simp;omega)
          _ hj _ (by simpa using hb) (by omega) hjd)
    exact h
  have large (z : X) : C.index ≤ (orbit B z).ncard := by
    obtain ⟨g,rfl⟩ := exists_smul_eq G (QuotientGroup.mk (1:G) : G ⧸ A) z
    let y : G ⧸ C := QuotientGroup.mk (1:G)
    have hl : stabilizer G (g • (QuotientGroup.mk (1:G) : G ⧸ A)) ≤ stabilizer G (g • y) := by
      rw [stabilizer_smul_eq_stabilizer_map_conj,stabilizer_smul_eq_stabilizer_map_conj]
      apply map_mono
      rw [stabilizer_quotient,show y = _ from rfl,stabilizer_quotient]
      exact hC.le
    have hh := Subgroup.relIndex_dvd_of_le_left B hl
    have hfull : orbit B (g • y) = Set.univ := (orbit_eq_iff.mpr (show g • y ∈ orbit B y by
      rw [show orbit B y = _ from ht];trivial)).trans ht
    rw [relIndex,relIndex,stabilizer_subgroupOf,stabilizer_subgroupOf,index_stabilizer,
      index_stabilizer,hfull,Set.ncard_univ] at hh
    exact Nat.le_of_dvd ((Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩) hh
  have hm (z : X) : ∃ a : B, a • z ≠ z := by
    by_contra! h
    have he : orbit B z = {z} := by
      ext w
      exact ⟨fun ⟨a,ha⟩ => ha ▸ h a,fun he => (show w = z from he).symm ▸ mem_orbit_self _⟩
    have := large z
    rw [he,Set.ncard_singleton] at this
    omega
  let Q : Sylow 13 B := Classical.arbitrary _
  obtain ⟨x,hx⟩ : ∃ x : X, x ∉ fixedPoints Q X := by
    by_contra! h
    have hQ : (Q : Subgroup B).map B.subtype ≤ A.normalCore := by
      rw [normalCore_eq_ker]
      rintro _ ⟨q,hq,rfl⟩
      apply MonoidHom.mem_ker.mpr
      ext z
      exact h z (⟨q,hq⟩ : Q)
    have hh := hp.trans (index_dvd_of_le hQ)
    rw [index_map_subtype] at hh
    exact (by decide : Nat.Prime 13).not_dvd_mul Q.not_dvd_index (by omega) hh
  apply short_halves hG hb (by omega) _ hm Q hx
  obtain ⟨y,hy⟩ : ∃ y : X, y ∉ orbit B x := by
    by_contra! h
    exact intransitive_of_disjoint hd x (Set.eq_univ_of_forall h)
  have hh := Set.ncard_le_card (orbit B y ∪ orbit B x)
  rw [Set.ncard_union_eq (sep hy)] at hh
  have := large x
  have := large y
  omega

end HerzogSchonheim
