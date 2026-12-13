module

public import HerzogSchonheim.Subdegree

/-! # Two unequal coprime subdegrees cannot exhaust the remaining points -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]

omit [Finite G] in
private theorem paired [IsPretransitive G X] (x y : X) :
    (orbit (stabilizer G x) y).ncard = (orbit (stabilizer G y) x).ncard := by
  have hn : 0 < Nat.card X := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,Set.mem_univ _⟩
    |>.trans_eq (Set.ncard_univ X)
  apply Nat.eq_of_mul_eq_mul_right hn
  rw [← index_stabilizer,← index_stabilizer,← stabilizer_subgroupOf,← stabilizer_subgroupOf]
  have he (a b : X) : ((stabilizer G b).subgroupOf (stabilizer G a)).index * Nat.card X =
      (stabilizer G b ⊓ stabilizer G a).index := by
    conv_lhs => rhs;rw [← index_stabilizer_of_transitive G a]
    exact Subgroup.index_inf.symm
  rw [he,he,inf_comm]

omit [Finite G] in
private theorem cross_orbit (A : Subgroup G) (y z : X)
    (hc : Nat.Coprime (orbit A y).ncard (orbit A z).ncard) :
    orbit A z ⊆ orbit (stabilizer G y) z := by
  let L := stabilizer A y
  have he := index_dvd_of_le (inf_le_left : stabilizer A z ⊓ L ≤ stabilizer A z)
  rw [index_inf,relIndex,stabilizer_subgroupOf,index_stabilizer,index_stabilizer] at he
  have hdiv : (orbit A z).ncard ∣ (orbit L z).ncard :=
    hc.symm.dvd_of_dvd_mul_right (by rw [← index_stabilizer A y];exact he)
  have hl := Nat.le_of_dvd ((Set.ncard_pos (Set.toFinite _)).mpr (show (orbit L z).Nonempty from ⟨z,mem_orbit_self _⟩)) hdiv
  have hh : orbit L z = orbit A z := Set.eq_of_subset_of_ncard_le (orbit_subgroup_subset L _) hl
  rw [← hh]
  rintro _ ⟨g,rfl⟩
  exact ⟨⟨g.val.val,mem_stabilizer_iff.mpr (mem_stabilizer_iff.mp g.property)⟩,rfl⟩

omit [Finite G] [Finite X] in
private theorem outside {x y : X} (h : x ≠ y) : x ∉ orbit (stabilizer G x) y := by
  rintro ⟨g,hg⟩
  have he : g.val • x = x := mem_stabilizer_iff.mp g.property
  exact h ((MulAction.injective g.val) (he.trans hg.symm))

omit [Finite G] [Finite X] in
private theorem sep {A : Subgroup G} {y z : X} (h : y ∉ orbit A z) :
    Disjoint (orbit A y) (orbit A z) :=
  Set.disjoint_left.mpr fun _ hy hz => h (mem_orbit_trans (mem_orbit_symm.mp hy) hz)

omit [Finite G] in
private theorem no_two [IsPreprimitive G X] [Nontrivial X] {x y z : X}
    (hy : x ≠ y) (hz : x ≠ z) (_hne : y ∉ orbit (stabilizer G x) z)
    (hgt : 1 < (orbit (stabilizer G x) y).ncard)
    (hlt : (orbit (stabilizer G x) y).ncard < (orbit (stabilizer G x) z).ncard)
    (hc : Nat.Coprime (orbit (stabilizer G x) y).ncard (orbit (stabilizer G x) z).ncard)
    (he : (orbit (stabilizer G x) y).ncard + (orbit (stabilizer G x) z).ncard + 1 = Nat.card X) :
    False := by
  let A := stabilizer G x
  let B := stabilizer G y
  let V := orbit A z
  have hsub : V ⊆ orbit B z := cross_orbit A y z hc
  have hval : (orbit B x).ncard = (orbit A y).ncard := paired _ _
  have hxz : x ∉ orbit B z := by
    intro ht
    have hh := orbit_eq_iff.mpr ht
    rw [hh] at hval
    exact hlt.not_ge ((Set.ncard_le_ncard hsub).trans_eq hval)
  have hb : y ∉ orbit B z := by
    intro ht
    obtain ⟨g,hg⟩ := ht
    have hu : g.val • y = y := mem_stabilizer_iff.mp g.property
    have hyz : y = z := (MulAction.injective g.val) (hu.trans hg.symm)
    exact _hne (by rw [hyz];exact mem_orbit_self _)
  have hh := Set.ncard_le_card (insert y (orbit B x ∪ orbit B z))
  rw [Set.ncard_insert_of_notMem (by
    simp only [Set.mem_union];exact not_or.mpr ⟨outside hy.symm,hb⟩),Set.ncard_union_eq (sep hxz),hval] at hh
  have heq : orbit B z = V := (Set.eq_of_subset_of_ncard_le hsub (by
    change (orbit B z).ncard ≤ (orbit A z).ncard
    change (orbit A y).ncard + (orbit A z).ncard + 1 = _ at he
    omega)).symm
  let W := stabilizer G V
  have hA : A ≤ W := fun g hg => mem_stabilizer_iff.mpr (smul_orbit (⟨g,hg⟩ : A) _)
  have hB : B ≤ W := by
    unfold W
    rw [← heq]
    exact fun g hg => mem_stabilizer_iff.mpr (smul_orbit (⟨g,hg⟩ : B) _)
  have hlt : A < W := by
    refine lt_of_le_not_ge hA fun hw => ?_
    have he : A.relIndex B = 1 := relIndex_eq_one.mpr (hB.trans hw)
    change (stabilizer G x).relIndex B = 1 at he
    rw [relIndex,stabilizer_subgroupOf,index_stabilizer,hval] at he
    exact hgt.ne he.symm
  have ht := (IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G x).2 _ hlt
  obtain ⟨g,hg⟩ := exists_smul_eq G z x
  have hf : g • V = V := mem_stabilizer_iff.mp (show g ∈ W by rw [ht];trivial)
  have hv : g • z ∈ V := hf ▸ Set.smul_mem_smul_set (show z ∈ V from mem_orbit_self _)
  rw [hg] at hv
  exact outside hz hv

end HerzogSchonheim
