module

public import HerzogSchonheim.EighteenActive
import all HerzogSchonheim.RankThree

/-! # The obstruction from a largest suborbit on twenty-four points -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Finset
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]

omit [Finite G] in
theorem largest_partner [IsPreprimitive G X] [Nontrivial X] {x y z : X}
    (_hy : x ≠ y) (hz : x ≠ z) (hgt : 1 < (orbit (stabilizer G x) y).ncard)
    (hu : (orbit (stabilizer G y) z).ncard ≤ (orbit (stabilizer G x) z).ncard) :
    ¬(orbit (stabilizer G x) y).ncard.Coprime (orbit (stabilizer G x) z).ncard := by
  intro hc
  let A := stabilizer G x
  let B := stabilizer G y
  let V := orbit A z
  have heq : orbit B z = V := (Set.eq_of_subset_of_ncard_le (cross_orbit A y z hc) hu).symm
  have hval : (orbit B x).ncard = (orbit A y).ncard := paired _ _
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

omit [Finite G] in
private theorem twenty_four_test [IsPreprimitive G X] [Nontrivial X]
    (hc : Nat.card X = 24)
    (hdeg : ∀ x y : X, x ≠ y → 7 ≤ (orbit (stabilizer G x) y).ncard ∧
      (orbit (stabilizer G x) y).ncard ≠ 23) : False := by
  let := Fintype.ofFinite X
  obtain ⟨u,v,huv⟩ : ∃ u v : X, u ≠ v := exists_pair_ne _
  let D := (univ : Finset (X × X)).filter fun e => e.1 ≠ e.2
  obtain ⟨⟨x,z⟩,hm,hmax⟩ := exists_max_image D
    (fun e => (orbit (stabilizer G e.1) e.2).ncard)
    ⟨(u,v),mem_filter.mpr ⟨mem_univ _,huv⟩⟩
  have hz : x ≠ z := (mem_filter.mp hm).2
  let A := stabilizer G x
  let V := orbit A z
  have h1 : 7 ≤ V.ncard ∧ V.ncard ≠ 23 := hdeg _ _ hz
  have partner (y : X) (hy : x ≠ y) (hyz : y ∉ V) :
      7 ≤ (orbit A y).ncard ∧ (orbit A y).ncard ≤ V.ncard ∧
      ¬(orbit A y).ncard.Coprime V.ncard := by
    have hh := (hdeg _ _ hy).1
    have hne : y ≠ z := fun e => hyz (e.symm ▸ (mem_orbit_self z : z ∈ V))
    exact ⟨hh,hmax (x,y) (mem_filter.mpr ⟨mem_univ _,hy⟩),
      largest_partner hy hz ((by decide : 1 < 7).trans_le hh)
        (hmax (y,z) (mem_filter.mpr ⟨mem_univ _,hne⟩))⟩
  obtain ⟨y,hy⟩ : ∃ y, y ∉ insert x V := by
    by_contra! h
    have he := congrArg Set.ncard (Set.eq_univ_of_forall h)
    rw [Set.ncard_univ,Set.ncard_insert_of_notMem (outside hz)] at he
    change V.ncard + 1 = Nat.card X at he
    omega
  have hyx : x ≠ y := fun e => hy (.inl e.symm)
  have hyz : y ∉ V := fun h => hy (.inr h)
  let U := orbit A y
  have h2 := partner y hyx hyz
  have huv : Disjoint U V := sep hyz
  have hx : x ∉ U ∪ V := fun h => Or.elim h (outside hyx) (outside hz)
  by_cases he : insert x (U ∪ V) = Set.univ
  · have hh := congrArg Set.ncard he
    rw [Set.ncard_univ,Set.ncard_insert_of_notMem hx,Set.ncard_union_eq huv] at hh
    change 7 ≤ U.ncard ∧ U.ncard ≤ V.ncard ∧ ¬U.ncard.Coprime V.ncard at h2
    exact h2.2.2 ((by decide +kernel : ∀ a ∈ Icc 7 16, ∀ b ∈ Icc 7 16,
      a+b = 23 → Nat.Coprime a b) _ (mem_Icc.mpr (by omega)) _ (mem_Icc.mpr (by omega)) (by omega))
  obtain ⟨w,hw⟩ : ∃ w, w ∉ insert x (U ∪ V) := by
    by_contra! h
    exact he (Set.eq_univ_of_forall h)
  let T := orbit A w
  have hwx : x ≠ w := fun e => hw (.inl e.symm)
  have hwz : w ∉ V := fun h => hw (.inr (.inr h))
  have h3 := partner w hwx hwz
  have htu : Disjoint T (U ∪ V) := Disjoint.union_right (sep (fun h => hw (.inr (.inl h)))) (sep hwz)
  change 7 ≤ U.ncard ∧ U.ncard ≤ V.ncard ∧ ¬U.ncard.Coprime V.ncard at h2
  change 7 ≤ T.ncard ∧ T.ncard ≤ V.ncard ∧ ¬T.ncard.Coprime V.ncard at h3
  have ht : insert x (T ∪ (U ∪ V)) = Set.univ := by
    refine Set.eq_univ_of_forall fun r => by_contradiction fun hr => ?_
    have hrx : x ≠ r := fun e => hr (.inl e.symm)
    have hd : Disjoint (orbit A r) (T ∪ (U ∪ V)) := Disjoint.union_right
      (sep (fun h => hr (.inr (.inl h)))) (Disjoint.union_right
        (sep (fun h => hr (.inr (.inr (.inl h))))) (sep (fun h => hr (.inr (.inr (.inr h))))))
    have hh := Set.ncard_le_card (orbit A r ∪ (T ∪ (U ∪ V)))
    rw [Set.ncard_union_eq hd,Set.ncard_union_eq htu,Set.ncard_union_eq huv] at hh
    have : 7 ≤ (orbit A r).ncard := (hdeg _ _ hrx).1
    omega
  have hh := congrArg Set.ncard ht
  rw [Set.ncard_univ,Set.ncard_insert_of_notMem (show x ∉ T ∪ (U ∪ V) from
    fun h => Or.elim h (outside hwx) hx),Set.ncard_union_eq htu,Set.ncard_union_eq huv] at hh
  exact (by decide +kernel : ∀ a ∈ Icc 7 9, ∀ b ∈ Icc 7 9, ∀ c ∈ Icc 7 9,
    a+(b+c) = 23 → a ≤ c → b ≤ c → ¬Nat.Coprime a c → ¬Nat.Coprime b c → False) _
    (mem_Icc.mpr (by omega)) _ (mem_Icc.mpr (by omega)) _ (mem_Icc.mpr (by omega)) (by omega)
    h3.2.1 h2.2.1 h3.2.2 h2.2.2


variable {A B : Subgroup G} {a b : G}

theorem twenty_four_blocks (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (h11 : ¬11 ∣ Nat.card G) (h23 : ¬23 ∣ Nat.card G)
    (ha : A.index = 24) (h7 : 7 ∣ A.normalCore.index) :
    ∃ C : Subgroup G, A ≤ C ∧ C.index = 8 := by
  let X := G ⧸ A
  have hc : Nat.card X = 24 := ha
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hn : ¬IsCoatom A := by
    intro h
    have : IsPreprimitive G X := by
      rwa [← isCoatom_stabilizer_iff_preprimitive G (QuotientGroup.mk (1:G) : G ⧸ A),
        stabilizer_quotient]
    refine twenty_four_test (G := G) hc ?_
    intro x y he
    refine ⟨subdegree_min (by decide : Nat.Prime 7) he (by
      rw [index_stabilizer_of_transitive,hc];decide) (h7.trans (index_dvd_of_le (core_at_point x))),?_⟩
    rw [← index_stabilizer]
    intro h
    exact h23 (h ▸ (stabilizer (stabilizer G x) y).index_dvd_card.trans
      (stabilizer G x).card_subgroup_dvd_card)
  unfold IsCoatom at hn
  push Not at hn
  obtain ⟨C,hC,hne⟩ := hn (by intro h;rw [h,index_top] at ha;omega)
  have hl := hG _ hne
  have hu := index_strictAnti hC
  have hd := index_dvd_of_le hC.le
  rw [ha] at hd
  have hh : C.index ≠ 12 := fun h => h11 ((twelve_eleven hG h).trans C.normalCore.index_dvd_card)
  exact ⟨C,hC.le,(by decide : ∀ i ∈ Ico 7 24, i ∣ 24 → i ≠ 12 → i = 8) _
    (mem_Ico.mpr (by omega)) hd hh⟩

theorem twenty_four_partner (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (h11 : ¬11 ∣ Nat.card G) (h23 : ¬23 ∣ Nat.card G)
    (ha : A.index = 24) (h7 : 7 ∣ A.normalCore.index)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    8 ∣ B.index ∨ 14 ∣ B.index ∨ 3 ∣ B.index := by
  obtain ⟨C,hC,h8⟩ := twenty_four_blocks hG h11 h23 ha h7
  rcases disjoint_or_full B C with ⟨g,hg⟩ | ht
  · exact (eight_partner h8 (eight_active hG h8) hg).imp_right Or.inl
  let x := (QuotientGroup.mk (1:G) : G ⧸ B)
  have he (V : Subgroup G) : B.relIndex V = (orbit V x).ncard := by
    rw [← index_stabilizer,← stabilizer_subgroupOf,show stabilizer G x = B from stabilizer_quotient B]
    rfl
  have hh : B.relIndex C = B.index := by rw [he,show orbit C x = _ from ht,Set.ncard_univ];rfl
  have h3 := relIndex_mul_index hC
  rw [h8,ha] at h3
  have hu := relIndex_dvd_of_le_left C (inf_le_right : A ⊓ B ≤ B)
  rw [hh,inf_comm,← relIndex_inf_mul_relIndex,inf_of_le_left hC,
    show A.relIndex C = 3 by omega] at hu
  right
  right
  by_contra hn
  have heq := (Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_right hu
  rw [he] at heq
  exact (Set.ncard_lt_card (intransitive_of_disjoint hd.symm x)).not_ge
    (Nat.le_of_dvd ((Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self _⟩) heq)

end HerzogSchonheim

