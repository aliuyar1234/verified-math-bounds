module

public import HerzogSchonheim.TwelveFive
public import HerzogSchonheim.InnerTwentyFour

/-! # The obstruction to an odd partner of a twelve-point action -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Equiv Perm
open scoped Classical Pointwise
variable {X : Type*} [Fintype X] [DecidableEq X] {M : Subgroup (Perm X)} [IsPretransitive M X]

theorem four_set_five (hc : Nat.card X = 12) (h11 : 11 ∣ Nat.card M)
    (hm : ∀ t : M, sign t.val = 1) (s : Set X) (hs : s.ncard = 4) :
    5 ∣ (stabilizer M s).index := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨t,ht,hu⟩ := twelve_five hc h11 hm
  let T := zpowers t
  have hp : IsPGroup 5 T := IsPGroup.of_card (n := 1) (by rw [show T = _ from rfl,
    Nat.card_zpowers,ht,pow_one])
  by_contra hn
  obtain ⟨u,hu'⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card (orbit M s)
    (by rwa [Nat.card_coe_set_eq,← index_stabilizer])
  have he : u.val.ncard = 4 := by
    obtain ⟨g,hg⟩ := u.property
    rw [← hg,Set.ncard_smul_set,hs]
  have hsub : u.val ⊆ Function.fixedPoints t.val := by
    intro x hx
    have hh : orbit T x ⊆ u.val := by
      rintro _ ⟨g,rfl⟩
      have ha : g.val • u.val = u.val := congrArg Subtype.val (hu' g)
      exact ha ▸ Set.smul_mem_smul_set (a := g.val) hx
    have h := Set.ncard_le_ncard hh
    obtain ⟨k,hk⟩ := hp.card_orbit x
    rw [Nat.card_coe_set_eq] at hk
    have hv : x ∈ fixedPoints T X := by
      apply mem_fixedPoints_iff_card_orbit_eq_one.mpr
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hk]
      rcases k with _ | k
      · rfl
      have := Nat.pow_le_pow_right (by decide : 0 < 5) (show 1 ≤ k+1 by omega)
      norm_num at this
      omega
    exact hv (⟨t,mem_zpowers _⟩ : T)
  have := Set.ncard_le_ncard hsub
  rw [he,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_fixedPoints,
    ← Nat.card_eq_fintype_card,hc,sum_cycleType] at this
  omega

variable {G : Type*} [Group G] [Finite G] {A B : Subgroup G} {a b : G}

theorem twelve_partner (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 12) (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    12 ∣ B.index ∨ 22 ∣ B.index ∨ 165 ∣ B.index := by
  have h11 := twelve_eleven hG ha
  by_cases hb : 11 ∣ B.index
  swap
  · obtain ⟨k,hk,hkd⟩ := active_partner (by decide : Nat.Prime 11) h11 (by omega)
      (by omega) hd hb
    rw [ha] at hk hkd
    simp at hk
    rw [show k = 1 by omega,Nat.choose_one_right] at hkd
    exact .inl hkd
  by_cases h2 : 2 ∣ B.index
  · omega
  have h3 := not_coprime_of_disjoint hd
  rw [ha] at h3
  have h3' : 3 ∣ B.index := by
    by_contra he
    exact h3 (((Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left 2).mul_left
      (Nat.prime_three.coprime_iff_not_dvd.mpr he))
  let X := G ⧸ A
  let := Fintype.ofFinite X
  let := Classical.typeDecidableEq X
  let x : X := QuotientGroup.mk (1:G)
  have hc : Nat.card X = 12 := ha
  let f := toPermHom G X
  let e : MulActionHom (⇑f.rangeRestrict) X X := ⟨id,fun _ _ => rfl⟩
  have hpr : IsPreprimitive G X := primitive_of_min (by decide : Nat.Prime 7) hG
    (by intro h;rw [h,index_top] at ha;omega) (by omega)
  have hpr' : IsPreprimitive f.range X := IsPreprimitive.of_surjective (f := e) Function.surjective_id
  have he : A.normalCore.index = Nat.card f.range := by rw [normalCore_eq_ker,index_ker]
  have hm (t : f.range) : sign t.val = 1 := by
    obtain ⟨g,hg⟩ := f.rangeRestrict_surjective t
    rw [← hg]
    exact even_image hG f g
  let s := orbit B x
  have hs : B ≤ (stabilizer f.range s).comap f.rangeRestrict := by
    intro b hb'
    change f.rangeRestrict b ∈ stabilizer f.range s
    exact mem_stabilizer_iff.mpr (smul_orbit (⟨b,hb'⟩ : B) _)
  have hl : 0 < s.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self _⟩
  have hu : s.ncard < 12 := (Set.ncard_lt_card (intransitive_of_disjoint hd x)).trans_eq hc
  have h4 : 4 ∣ s.ncard := (Nat.prime_two.coprime_iff_not_dvd.mpr h2 |>.pow_left 2).dvd_of_dvd_mul_right
    (dvd_trans (by rw [hc];decide : 4 ∣ Nat.card X) (orbit_multiple B x))
  have hi := index_dvd_of_le hs
  rw [index_comap_of_surjective _ f.rangeRestrict_surjective] at hi
  have h5 : 5 ∣ B.index := by
    rcases (by omega : s.ncard = 4 ∨ s.ncard = 8) with h|h
    · exact (four_set_five hc (he ▸ h11) hm s h).trans hi
    have hu := four_set_five hc (he ▸ h11) hm sᶜ (by rw [Set.ncard_compl,hc,h])
    apply hu.trans
    refine dvd_trans (index_dvd_of_le ?_) hi
    intro g hg
    apply mem_stabilizer_iff.mpr
    rw [Set.smul_set_compl,mem_stabilizer_iff.mp hg]
  omega

end HerzogSchonheim

