module

public import HerzogSchonheim.SectionTwo
public import HerzogSchonheim.SectionFixed

/-! # A transitive family of short sections has too many translates -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] [IsPretransitive G X]
    {B : Subgroup G} {x : X}

theorem short_halves (hG : ∀ U : Subgroup G, U ≠ ⊤ → 8 ≤ U.index)
    (hb : B.index = 30 ∨ B.index = 32 ∨ B.index = 40)
    (hc : Nat.card X = 28 ∨ Nat.card X = 30)
    (hs : Nat.card X = 2*(orbit B x).ncard)
    (hm : ∀ z : X, ∃ a : B, a • z ≠ z)
    (Q : Sylow 13 B) (hx : x ∉ fixedPoints Q X) : False := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let s := orbit B x
  let z : orbit B x := ⟨x,mem_orbit_self _⟩
  have he : (orbit B x).ncard = 14 ∨ (orbit B x).ncard = 15 := by omega
  have he' : Nat.card (orbit B x) = 14 ∨ Nat.card (orbit B x) = 15 := by
    rwa [Nat.card_coe_set_eq]
  have hz : z ∉ fixedPoints Q (orbit B x) := fun h => hx (fun q => congrArg Subtype.val (h q))
  have ht := near_two he' Q hz
  obtain ⟨y,hy⟩ := Q.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card (orbit B x) (by omega)
  obtain ⟨g,hg,hgy,hgt⟩ := second_through hG hb hs Q hy
  have hB : B ≤ stabilizer G s := fun b h => mem_stabilizer_iff.mpr (smul_orbit (⟨b,h⟩ : B) _)
  have hbound (a : G) : (stabilizer G (a • s)).index ≤ 40 := by
    rw [index_stabilizer,orbit_smul,← index_stabilizer]
    exact (Nat.le_of_dvd (show 0 < B.index by omega) (index_dvd_of_le hB)).trans (by omega)
  have hn (a : G) : (s \ a • s).ncard ≠ 2 := by
    rw [Set.sdiff_eq]
    apply no_pair_slice ht he
    have hl : stabilizer G (a • s) ≤ stabilizer G (a • s)ᶜ := by
      intro b h
      apply mem_stabilizer_iff.mpr
      rw [Set.smul_set_compl,mem_stabilizer_iff.mp h]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) (index_dvd_of_le hl)).trans
      (hbound a)
  obtain ⟨hn1,hn2⟩ := gap_two hB hs hm hn g
  have hi := no_pair_slice ht he _ (hbound g)
  have hl : 0 < (s ∩ g • s).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨y.val,y.property,hgy⟩
  have hd : 0 < (s \ g • s).ncard := by
    by_contra! h
    have hu : s ⊆ g • s := Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp (by omega))
    exact hg (Set.eq_of_subset_of_ncard_le hu (Set.ncard_smul_set _ _).le).symm
  have hu : 13 ≤ (s ∩ g • s).ncard ∨ 13 ≤ (s \ g • s).ncard := by
    have hh := moving_large (by decide : Nat.Prime 13) Q.isPGroup' hx
    by_cases h : x ∈ g • s
    · left
      apply hh.trans
      refine Set.ncard_le_ncard ?_
      rintro _ ⟨q,rfl⟩
      exact ⟨⟨q.val,rfl⟩,(hgt q) ▸ Set.smul_mem_smul_set (a := q.val.val) h⟩
    right
    apply hh.trans
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨q,rfl⟩
    exact ⟨⟨q.val,rfl⟩,fun h' => h ((Set.smul_mem_smul_set_iff (a := q.val.val)).mp
      ((hgt q).symm ▸ (show q.val.val • x ∈ g • s from h')))⟩
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard s (g • s)
  have := hn g
  change (s ∩ g • s).ncard ≠ 2 at hi
  change s.ncard = 14 ∨ s.ncard = 15 at he
  omega

end HerzogSchonheim
