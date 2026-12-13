module

public import HerzogSchonheim.MarkProjection
import all HerzogSchonheim.Subdegree
import all HerzogSchonheim.RankThree

/-! # Propagation of a prime to suborbits and a test for a unique small suborbit -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] {p : ℕ}

omit [Finite X] in
theorem subdegree_prime [IsPreprimitive G X] [Nontrivial X] (hp : p.Prime)
    {x y : X} (hxy : x ≠ y) (hx : ¬p ∣ (stabilizer G x).index)
    (ha : p ∣ (stabilizer G x).normalCore.index) :
    p ∣ (stabilizer (stabilizer G x) y).normalCore.index := by
  have : Fact p.Prime := ⟨hp⟩
  let A := stabilizer G x
  let S := atPoint G p x
  by_contra hn
  have hs : S ⊆ atPoint G p y := by
    intro P hP
    let Q := P.subtype (show (P : Subgroup G) ≤ A from hP)
    let L := (stabilizer A y).normalCore
    obtain ⟨a,he⟩ := Q.isPGroup'.exists_card_eq
    have hc : Nat.Coprime (Nat.card Q) L.index := by
      rw [he]
      exact (hp.coprime_iff_not_dvd.mpr hn).pow_left a
    have hu : (Q : Subgroup A) ≤ L := relIndex_eq_one.mp
      (Nat.eq_one_of_dvd_coprimes hc (relIndex_dvd_card _ _) (relIndex_dvd_index_of_normal _ _))
    exact fun g hg => mem_stabilizer_iff.mpr (mem_stabilizer_iff.mp
      ((stabilizer A y).normalCore_le (hu (show (⟨g,hP hg⟩ : A) ∈ (Q : Subgroup A) from hg))))
  obtain ⟨g,rfl⟩ := exists_smul_eq G x y
  rw [← at_translate] at hs
  have hg : g ∈ stabilizer G S := mem_stabilizer_iff.mpr
    (Set.eq_of_subset_of_ncard_le hs (Set.ncard_smul_set g S).le).symm
  have hl : A ≤ stabilizer G S := by
    intro a ha
    apply mem_stabilizer_iff.mpr
    rw [show S = _ from rfl,at_translate,mem_stabilizer_iff.mp ha]
  have hlt : A < stabilizer G S := lt_of_le_not_ge hl (fun h => hxy (mem_stabilizer_iff.mp (h hg)).symm)
  have ht := (IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G x).2 _ hlt
  obtain ⟨P,hP⟩ := sylow_of_index hx
  have hu : (P : Subgroup G) ≤ A.normalCore := by
    intro a ha b
    have hb : b • S = S := mem_stabilizer_iff.mp (show b ∈ stabilizer G S by rw [ht];trivial)
    have hmem : b • P ∈ S := hb ▸ Set.smul_mem_smul_set (show P ∈ S from hP)
    exact (show (↑(b • P) : Subgroup G) ≤ A from hmem) ⟨a,ha,rfl⟩
  exact P.not_dvd_index (ha.trans (index_dvd_of_le hu))

omit [Finite G] in
theorem no_short_suborbit [IsPreprimitive G X] [Nontrivial X] {x y : X}
    (hy : x ≠ y) (hgt : 1 < (orbit (stabilizer G x) y).ncard)
    (hsmall : (orbit (stabilizer G x) y).ncard + 1 < Nat.card X)
    (hrest : ∀ z, x ≠ z → z ∉ orbit (stabilizer G x) y →
      (orbit (stabilizer G x) y).ncard < (orbit (stabilizer G x) z).ncard ∧
      (orbit (stabilizer G x) y).ncard.Coprime (orbit (stabilizer G x) z).ncard) : False := by
  let A := stabilizer G x
  let B := stabilizer G y
  let V := insert x (orbit A y)
  have he : V.ncard = (orbit A y).ncard + 1 := Set.ncard_insert_of_notMem (outside hy)
  have hval : (orbit B x).ncard = (orbit A y).ncard := paired _ _
  have hsub : insert y (orbit B x) ⊆ V := by
    intro z hz
    by_contra hn
    have hz' : z ∈ orbit B x := Or.resolve_left hz
      (fun h => hn (.inr (h.symm ▸ (mem_orbit_self y : y ∈ orbit A y))))
    obtain ⟨hl,hc⟩ := hrest z (fun h => hn (.inl h.symm)) (fun h => hn (.inr h))
    have hh := cross_orbit A y z hc
    rw [orbit_eq_iff.mpr hz'] at hh
    exact hl.not_ge ((Set.ncard_le_ncard hh).trans_eq hval)
  have heq : insert y (orbit B x) = V := Set.eq_of_subset_of_ncard_le hsub (by
    rw [he,Set.ncard_insert_of_notMem (outside hy.symm),hval])
  let W := stabilizer G V
  have hs (a b : X) : stabilizer G a ≤ stabilizer G (insert a (orbit (stabilizer G a) b)) := by
    intro g hg
    apply mem_stabilizer_iff.mpr
    rw [Set.smul_set_insert,mem_stabilizer_iff.mp hg]
    exact congrArg (insert a) (smul_orbit (⟨g,hg⟩ : stabilizer G a) b)
  have hA : A ≤ W := hs x y
  have hB : B ≤ W := by unfold W;rw [← heq];exact hs y x
  have hlt : A < W := by
    refine lt_of_le_not_ge hA fun hw => ?_
    have he : A.relIndex B = 1 := relIndex_eq_one.mpr (hB.trans hw)
    change (stabilizer G x).relIndex B = 1 at he
    rw [relIndex,stabilizer_subgroupOf,index_stabilizer,hval] at he
    exact hgt.ne he.symm
  have ht := (IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G x).2 _ hlt
  have huniv : V = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨g,rfl⟩ := exists_smul_eq G x z
    have hf : g • V = V := mem_stabilizer_iff.mp (show g ∈ W by rw [ht];trivial)
    exact hf ▸ Set.smul_mem_smul_set (a := g) (show x ∈ V from Set.mem_insert _ _)
  rw [huniv,Set.ncard_univ] at he
  exact hsmall.ne he.symm

end HerzogSchonheim
