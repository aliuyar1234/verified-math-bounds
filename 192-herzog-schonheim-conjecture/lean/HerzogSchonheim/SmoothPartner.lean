module

public import HerzogSchonheim.PureSixteen
import all HerzogSchonheim.RankThree

/-! # The inner partner test at sixteen over the first three primes -/

public section
namespace HerzogSchonheim
open Exponents MulAction Subgroup Finset
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] {A B : Subgroup G}

theorem sixteen_smooth_partner (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 16) (hs : Smooth235 A.normalCore.index)
    {a b : G} (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) (hb : ¬5 ∣ B.index) :
    8 ∣ B.index := by
  let X := G ⧸ A
  have hc : Nat.card X = 16 := ha
  have hp : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp⟩
  let P : Sylow 5 B := Classical.arbitrary _
  let Q := (P : Subgroup B).map B.subtype
  have hn : ¬5 ∣ Q.index := by
    rw [show Q = _ from rfl,index_map_subtype]
    exact hp.not_dvd_mul P.not_dvd_index hb
  obtain ⟨x,hx⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card X (by rw [hc];decide)
  have hf (y : X) (hy : y ∈ fixedPoints P X) : Q ≤ stabilizer G y := by
    rintro _ ⟨k,hk,rfl⟩
    exact mem_stabilizer_iff.mpr (hy ⟨k,hk⟩)
  have hu (y : X) (hy : y ∈ fixedPoints P X) : x = y := by
    by_contra he
    have hh := sixteen_suborbit hG ha hs he
    have heq : 5 ∣ (stabilizer G y ⊓ stabilizer G x).index := by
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
  have hu := orbit_multiple B x
  rw [hc] at hu
  unfold Nat.ModEq at hm
  have hh : (orbit B x).ncard = 1 ∨ (orbit B x).ncard = 6 ∨ (orbit B x).ncard = 11 := by omega
  rcases hh with hh | hh | hh <;> rw [hh] at hu <;> omega

end HerzogSchonheim
