module

public import HerzogSchonheim.NinePartner
import all HerzogSchonheim.RankThree

/-! # A Sylow argument in degree fifteen without a tournament calculation -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Finset
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] {A B : Subgroup G}

theorem primitive_fifteen (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 15) : IsPreprimitive G (G ⧸ A) := by
  have : Nontrivial (G ⧸ A) := Finite.one_lt_card_iff_nontrivial.mp
    (show 1 < A.index by omega)
  rw [← isCoatom_stabilizer_iff_preprimitive G (QuotientGroup.mk (1:G) : G ⧸ A),
    stabilizer_quotient]
  refine ⟨by intro h;rw [h,index_top] at ha;omega,fun U h => by_contradiction fun hu => ?_⟩
  have hl := hG U hu
  have hh := index_strictAnti h
  have hd := index_dvd_of_le h.le
  rw [ha] at hd
  exact (by decide : ∀ k ∈ Ico 7 15, ¬k ∣ 15) _ (mem_Ico.mpr ⟨hl,by omega⟩) hd

omit [Finite G] in
theorem core_at_point (x : G ⧸ A) : (stabilizer G x).normalCore ≤ A.normalCore := by
  rw [A.normalCore_eq_ker]
  intro k hk
  apply MonoidHom.mem_ker.mpr
  ext z
  obtain ⟨g,rfl⟩ := exists_smul_eq G x z
  have hh : (g⁻¹*k*g) • x = x := mem_stabilizer_iff.mp
    (show g⁻¹*k*g ∈ stabilizer G x by simpa using hk g⁻¹)
  change k • g • x = g • x
  rw [mul_smul,mul_smul] at hh
  simpa using congrArg (g • ·) hh

private theorem suborbit_fifteen [IsPreprimitive G X] (hc : Nat.card X = 15)
    {x : X} (ha : 7 ∣ (stabilizer G x).normalCore.index) {y : X} (hy : x ≠ y) :
    7 ∣ (orbit (stabilizer G x) y).ncard := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let A := stabilizer G x
  let s := orbit A y
  have hmin (z : X) (hz : x ≠ z) := subdegree_min (by decide : Nat.Prime 7) hz
    (by rw [index_stabilizer_of_transitive,hc];decide) ha
  have hl : 7 ≤ s.ncard := hmin y hy
  have hn : x ∉ s := outside hy
  have hu := Set.ncard_le_card (insert x s)
  rw [Set.ncard_insert_of_notMem hn] at hu
  change 7 ∣ s.ncard
  by_cases h : s.ncard = 14
  · omega
  obtain ⟨z,hz⟩ : ∃ z, z ∉ insert x s := by
    by_contra! hhu
    have he := Set.eq_univ_of_forall hhu
    have := congrArg Set.ncard he
    rw [Set.ncard_insert_of_notMem hn,Set.ncard_univ] at this
    omega
  have he : x ≠ z := fun e => hz (by rw [e];simp)
  have hd : Disjoint (orbit A z) s := sep (fun h => hz (.inr h))
  have hs := Set.ncard_le_card (insert x (orbit A z ∪ s))
  rw [Set.ncard_insert_of_notMem (show x ∉ orbit A z ∪ s from
    fun h => Or.elim h (outside he) hn),Set.ncard_union_eq hd] at hs
  have hh : 7 ≤ (orbit A z).ncard := hmin _ he
  omega

theorem fifteen_partner (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 15) (h7 : 7 ∣ A.normalCore.index)
    {a b : G} (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    15 ∣ B.index ∨ 21 ∣ B.index ∨ 35 ∣ B.index := by
  by_cases hb : 7 ∣ B.index
  · obtain ⟨q,hq,hqa,hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp (not_coprime_of_disjoint hd)
    rw [ha] at hqa
    have ht : ∀ i ∈ range 16, Nat.Prime i → i ∣ 15 → i = 3 ∨ i = 5 := by decide
    rcases ht _ (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hqa))) hq hqa with
      rfl | rfl <;> omega
  left
  let X := G ⧸ A
  have hc : Nat.card X = 15 := ha
  have hpr : IsPreprimitive G X := primitive_fifteen hG ha
  have hp : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨hp⟩
  let P : Sylow 7 B := Classical.arbitrary _
  let Q := (P : Subgroup B).map B.subtype
  have hn : ¬7 ∣ Q.index := by
    rw [show Q = _ from rfl,index_map_subtype]
    exact hp.not_dvd_mul P.not_dvd_index hb
  obtain ⟨x,hx⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card X (by rw [hc];decide)
  have hf (y : X) (hy : y ∈ fixedPoints P X) : Q ≤ stabilizer G y := by
    rintro _ ⟨k,hk,rfl⟩
    exact mem_stabilizer_iff.mpr (hy ⟨k,hk⟩)
  have hu (y : X) (hy : y ∈ fixedPoints P X) : x = y := by
    by_contra he
    have hh := suborbit_fifteen hc (h7.trans (index_dvd_of_le (core_at_point x))) he
    have heq : 7 ∣ (stabilizer G y ⊓ stabilizer G x).index := by
      rw [index_inf,relIndex,stabilizer_subgroupOf,index_stabilizer]
      exact dvd_mul_of_dvd_left hh _
    exact hn (heq.trans (index_dvd_of_le (le_inf (hf _ hy) (hf _ hx))))
  let o : orbit B x := ⟨x,mem_orbit_self _⟩
  have hfix : fixedPoints P (orbit B x) = {o} := by
    ext z
    constructor
    · intro hz
      exact Set.mem_singleton_iff.mpr (Subtype.ext (hu z.val
        (fun g => congrArg Subtype.val (hz g))).symm)
    rintro (rfl : z = o)
    exact fun g => Subtype.ext (hx g)
  have hm := P.isPGroup'.card_modEq_card_fixedPoints (orbit B x)
  rw [hfix,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_singleton] at hm
  have hl := (Set.ncard_lt_card (intransitive_of_disjoint hd x)).trans_eq hc
  have hco : Nat.Coprime 15 (orbit B x).ncard := by
    unfold Nat.ModEq at hm
    have he : (orbit B x).ncard = 1 ∨ (orbit B x).ncard = 8 := by omega
    rcases he with he | he <;> rw [he] <;> decide
  exact hco.dvd_of_dvd_mul_left (hc ▸ orbit_multiple B x)

end HerzogSchonheim
