module

public import HerzogSchonheim.PairPartners

/-! # A fourteen-point image with two factors of seven must have eleven -/

public section
namespace HerzogSchonheim
open MulAction SubMulAction Subgroup
open scoped Classical
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] {A : Subgroup G}

omit [Finite G] in
private theorem isolated_seven (hc : Nat.card X = 14) (hG : IsPreprimitive G X)
    (P : Subgroup G) (hg : IsPGroup 7 P) (x : X) (hx : x ∉ fixedPoints P X)
    (y : X) (hy : y ∈ fixedPoints P X) : IsMultiplyPretransitive G X 8 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let t := orbit P x
  have hn : y ∉ t := by
    rintro ⟨u,hu⟩
    exact hx ((MulAction.injective u (hu.trans (hy u).symm)) ▸ hy)
  have he : t.ncard = 7 := by
    obtain ⟨k,hk⟩ := hg.card_orbit x
    rw [Nat.card_coe_set_eq] at hk
    have hl : 7 ≤ t.ncard := moving_large (by decide) hg hx
    have hu := Set.ncard_le_card t
    change t.ncard = _ at hk
    rcases k with _ | _ | k
    · simp [hk] at hl
    · simpa using hk
    have := Nat.pow_le_pow_right (by decide : 0 < 7) (by omega : 2 ≤ k+1+1)
    omega
  have hi : P ≤ fixingSubgroup G tᶜ := by
    intro g h
    apply (mem_fixingSubgroup_iff G).mpr
    intro z hz
    have hz' : z ∈ fixedPoints P X := by
      by_contra hb
      have hd : Disjoint t (orbit P z) := Set.disjoint_left.mpr
        fun _ h h' => hz (mem_orbit_trans (mem_orbit_symm.mp h') h)
      have hy' : y ∉ orbit P z := by
        rintro ⟨u,hu⟩
        exact hb ((MulAction.injective u (hu.trans (hy u).symm)) ▸ hy)
      have hu := Set.ncard_le_card (insert y (t ∪ orbit P z))
      rw [Set.ncard_insert_of_notMem (show y ∉ t ∪ orbit P z from fun h => Or.elim h hn hy'),Set.ncard_union_eq hd,he] at hu
      have hh := moving_large (by decide : Nat.Prime 7) hg hb
      omega
    exact hz' (⟨g,h⟩ : P)
  let s := tᶜ
  have hs : s.ncard = 7 := by rw [show s = _ from rfl,Set.ncard_compl,he,hc]
  have ht : IsPretransitive (fixingSubgroup G s) (ofFixingSubgroup G s) := by
    constructor
    intro a b
    have ha : a.val ∈ orbit P x := not_not.mp a.property
    have hb : b.val ∈ orbit P x := not_not.mp b.property
    obtain ⟨g,hg⟩ := mem_orbit_trans hb (mem_orbit_symm.mp ha)
    exact ⟨⟨g.val,hi g.property⟩,Subtype.ext hg⟩
  have hh : Nat.card (ofFixingSubgroup G s) = 7 := by
    rw [show Nat.card (ofFixingSubgroup G s) = sᶜ.ncard from Nat.card_coe_set_eq _,
      Set.ncard_compl,hs,hc]
  have ht' : IsPreprimitive (fixingSubgroup G s) (ofFixingSubgroup G s) :=
    IsPreprimitive.of_prime_card (by rw [hh];decide)
  have := hG.isMultiplyPreprimitive (show s.ncard = 6+1 from hs) (by omega) ht'
  exact IsMultiplyPreprimitive.isMultiplyPretransitive G X 8

theorem fourteen_image (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 14) (h49 : 49 ∣ A.normalCore.index) : 11 ∣ A.normalCore.index := by
  let X := G ⧸ A
  let y : X := QuotientGroup.mk (1:G)
  have hc : Nat.card X = 14 := ha
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hpr : IsPreprimitive G X := by
    rw [← isCoatom_stabilizer_iff_preprimitive G y,show stabilizer G y = A from stabilizer_quotient _]
    refine ⟨by intro h;rw [h,index_top] at ha;omega,fun C h => by_contradiction fun hu => ?_⟩
    have hh := index_strictAnti h
    have hd := index_dvd_of_le h.le
    rw [ha] at hd
    have he : C.index = 7 := (by decide : ∀ k ∈ Finset.Ico 7 14, k ∣ 14 → k = 7) _
      (Finset.mem_Ico.mpr ⟨hG _ hu,by omega⟩) hd
    have hj := C.index_normalCore_dvd_factorial_index
    rw [he] at hj
    have hu' := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr
      (two_block_odd (by decide) (by decide) h.le (by omega))).pow_left 2
    rw [← relIndex_mul_index (normalCore_mono h.le)] at h49
    exact (by decide : ¬7^2 ∣ Nat.factorial 7) ((hu'.dvd_of_dvd_mul_left h49).trans hj)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let Q : Sylow 7 A := Classical.arbitrary _
  let P := (Q : Subgroup A).map A.subtype
  have hp : IsPGroup 7 P := Q.isPGroup'.map _
  have hn : ¬P ≤ A.normalCore := by
    intro h
    have hd := h49.trans (index_dvd_of_le h)
    rw [show P = _ from rfl,index_map_subtype,ha] at hd
    exact Q.not_dvd_index (by omega)
  obtain ⟨x,hx⟩ : ∃ x : X, x ∉ fixedPoints P X := by
    by_contra! h
    apply hn
    rw [A.normalCore_eq_ker]
    intro g hg
    apply MonoidHom.mem_ker.mpr
    ext x
    exact h x ⟨g,hg⟩
  have hy : y ∈ fixedPoints P X := fun k => mem_stabilizer_iff.mp
    (by rw [show stabilizer G y = A from stabilizer_quotient _];exact map_subtype_le _ k.property :
      k.val ∈ stabilizer G y)
  have ht := isolated_seven hc hpr P hp x hx y hy
  obtain ⟨s,_,hs⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set X))
    (show 8 ≤ (Set.univ : Set X).ncard by rw [Set.ncard_univ,hc];decide)
  have hh := ht.index_of_fixingSubgroup_mul hs
  rw [hc] at hh
  have hl : A.normalCore ≤ fixingSubgroup G s := by
    rw [A.normalCore_eq_ker]
    intro g hg
    exact (mem_fixingSubgroup_iff G).mpr fun z _ => Equiv.congr_fun (MonoidHom.mem_ker.mp hg) z
  refine dvd_trans ?_ (index_dvd_of_le hl)
  norm_num [Nat.factorial] at hh
  omega

end HerzogSchonheim
