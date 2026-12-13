module

public import HerzogSchonheim.TenTriple

/-! # Exchanges among the four fixed letters -/

public section
namespace HerzogSchonheim.Exponents
open MulAction Subgroup Equiv Perm Finset
open scoped Classical Pointwise
variable {X : Type*} [Fintype X] [DecidableEq X] {M : Subgroup (Perm X)} [IsPreprimitive M X]

theorem ten_swap (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) (hm : Nat.card M = 2160)
    {t : M} (ho : orderOf t = 3) {s : Set X} (hh : s.ncard = 2)
    (hi : s ⊆ fixedBy X t) {x y : X} (hx : x ∈ fixedBy X t) (hy : y ∈ fixedBy X t)
    (hx' : x ∉ s) (hy' : y ∉ s) :
    ∃ g : M, g ∈ stabilizer M (fixedBy X t) ∧ g ∈ fixingSubgroup M s ∧ g • x = y := by
  obtain ⟨g,hg⟩ : y ∈ orbit (fixingSubgroup M s) x := by
    rw [(ten_large_orbit hc hs hG hm hh hx').1]
    exact hy'
  refine ⟨g.val,mem_stabilizer_iff.mpr ?_,g.property,hg⟩
  let D := fixingSubgroup M (insert y s)
  have he : zpowers t = D := by
    refine eq_of_le_of_card_ge (zpowers_le.mpr ((mem_fixingSubgroup_iff M).mpr ?_)) ?_
    · exact fun z hz => (Set.insert_subset hy hi) hz
    rw [Nat.card_zpowers,ho,show Nat.card D = 3 from (ten_large_orbit hc hs hG hm hh hy').2]
  have hu : g.val*t*g.val⁻¹ ∈ D := by
    apply (mem_fixingSubgroup_iff M).mpr
    intro z hz
    have hz' : z ∈ g.val • fixedBy X t := by
      rcases hz with rfl|hz
      · exact ⟨x,hx,hg⟩
      exact ⟨z,hi hz,(mem_fixingSubgroup_iff M).mp g.property _ hz⟩
    rwa [smul_fixedBy] at hz'
  rw [← he] at hu
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hu
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ (Set.ncard_smul_set _ _).le
  rw [smul_fixedBy,← hk]
  exact fixedBy_subset_fixedBy_zpow X t k

theorem ten_eight (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) (hm : Nat.card M = 2160)
    {t : M} (ho : orderOf t = 3) (hf : (fixedBy X t).ncard = 4) :
    8 ∣ Nat.card (stabilizer M (fixedBy X t)) := by
  let F := fixedBy X t
  let S := stabilizer M F
  have he (x : X) (hx : x ∈ F) : orbit S x = F := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact (mem_stabilizer_iff.mp g.property) ▸ Set.smul_mem_smul_set (a := g.val) hx
    intro hy
    by_cases h : x = y
    · subst y;exact mem_orbit_self _
    obtain ⟨s,hs',hh⟩ := Set.exists_subset_card_eq (show 2 ≤ (F \ {x,y}).ncard by
      have := Set.ncard_le_ncard_sdiff_add_ncard F {x,y}
      rw [Set.ncard_pair h,show F.ncard = 4 from hf] at this
      omega)
    obtain ⟨g,hg,_,hg'⟩ := ten_swap hc hs hG hm ho hh (fun _ hz => (hs' hz).1) hx hy
      (fun z => (hs' z).2 (by simp)) (fun z => (hs' z).2 (by simp))
    exact ⟨⟨g,hg⟩,hg'⟩
  obtain ⟨s,hi,hh⟩ := Set.exists_subset_card_eq (show 2 ≤ F.ncard by rw [show F.ncard = 4 from hf];decide)
  have hl := Set.ncard_sdiff_add_ncard_of_subset hi
  rw [hh,show F.ncard = 4 from hf] at hl
  obtain ⟨x,y,hxy,hp⟩ := Set.ncard_eq_two.mp (show (F \ s).ncard = 2 by omega)
  have hx : x ∈ F \ s := by rw [hp];simp
  have hy : y ∈ F \ s := by rw [hp];simp
  let B := fixingSubgroup S s
  have ho' : orbit B x = F \ s := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g,rfl⟩
      refine ⟨(he x hx.1).le ⟨g.val,rfl⟩,fun h => hx.2 ?_⟩
      have he' : g.val • x = x := MulAction.injective g.val ((mem_fixingSubgroup_iff S).mp g.property _ h)
      exact he' ▸ (show g.val • x ∈ s from h)
    rw [hp]
    obtain ⟨g,hg,hg',hg''⟩ := ten_swap hc hs hG hm ho hh hi hx.1 hy.1 hx.2 hy.2
    exact Set.pair_subset (mem_orbit_self _) ⟨⟨⟨g,hg⟩,(mem_fixingSubgroup_iff S).mpr
      (fun z hz => (mem_fixingSubgroup_iff M).mp hg' z hz)⟩,hg''⟩
  have h2 := (stabilizer B x).index_dvd_card
  rw [index_stabilizer,ho',hp,Set.ncard_pair hxy] at h2
  obtain ⟨z,hz⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < s.ncard by omega)
  have hle : B ≤ stabilizer S z := fun _ h => mem_stabilizer_iff.mpr ((mem_fixingSubgroup_iff S).mp h _ hz)
  change 8 ∣ Nat.card S
  rw [← (stabilizer S z).index_mul_card,index_stabilizer,he _ (hi hz),show F.ncard = 4 from hf]
  exact Nat.mul_dvd_mul_left 4 (h2.trans (card_dvd_of_le hle))

end HerzogSchonheim.Exponents

