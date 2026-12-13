module

public import HerzogSchonheim.RankThree
import all HerzogSchonheim.RankThree

/-! # Double transitivity for the primitive images of degrees twelve, sixteen, eighteen and twenty -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] {p : ℕ}

private theorem suborbit_pair [IsPreprimitive G X] [Nontrivial X] {x : X} (hp : p.Prime)
    (hx : ¬p ∣ (stabilizer G x).index) (ha : p ∣ (stabilizer G x).normalCore.index)
    (hc : Nat.card X = 12 ∧ p = 5 ∨ (Nat.card X = 16 ∨ Nat.card X = 18 ∨ Nat.card X = 20) ∧ p = 7)
    {y z : X} (hy : x ≠ y) (hz : x ≠ z) : y ∈ orbit (stabilizer G x) z := by
  by_contra hn
  let A := stabilizer G x
  let U := orbit A y
  let V := orbit A z
  have hd : Disjoint U V := sep hn
  have hxy : x ∉ U := outside hy
  have hxz : x ∉ V := outside hz
  have hne : x ∉ U ∪ V := fun h => (Set.mem_union _ _ _ |>.mp h).elim hxy hxz
  have hmin (w : X) (hw : x ≠ w) := subdegree_min hp hw hx ha
  have h1 : p ≤ U.ncard := hmin y hy
  have h2 : p ≤ V.ncard := hmin z hz
  have eq : insert x (U ∪ V) = Set.univ := by
    refine Set.eq_univ_of_forall fun w => by_contradiction fun hw => ?_
    have h3 : p ≤ (orbit A w).ncard := hmin w (fun e => hw (by rw [← e];simp))
    have h4 : Disjoint (orbit A w) (U ∪ V) := by
      exact Disjoint.union_right (sep (fun h => hw (.inr (.inl h)))) (sep (fun h => hw (.inr (.inr h))))
    have hh := Set.ncard_le_card (orbit A w ∪ (U ∪ V))
    rw [Set.ncard_union_eq h4,Set.ncard_union_eq hd] at hh
    omega
  have he := congrArg Set.ncard eq
  rw [Set.ncard_univ,Set.ncard_insert_of_notMem hne,Set.ncard_union_eq hd] at he
  have hs : (U.ncard < V.ncard ∧ Nat.Coprime U.ncard V.ncard) ∨
      (V.ncard < U.ncard ∧ Nat.Coprime V.ncard U.ncard) := by
    have check : ∀ a ∈ Finset.Icc 5 12, ∀ b ∈ Finset.Icc 5 12,
        (a + b = 11 ∨ (7 ≤ a ∧ 7 ≤ b ∧ (a + b = 15 ∨ a + b = 17 ∨ a + b = 19))) →
        (a < b ∧ Nat.Coprime a b) ∨ (b < a ∧ Nat.Coprime b a) := by decide +kernel
    exact check _ (Finset.mem_Icc.mpr (by omega)) _ (Finset.mem_Icc.mpr (by omega)) (by omega)
  rcases hs with ⟨hlt,hco⟩ | ⟨hlt,hco⟩
  · exact no_two hy hz hn (hp.one_lt.trans_le h1) hlt hco he
  rw [add_comm U.ncard] at he
  exact no_two hz hy (fun h => hn (mem_orbit_symm.mp h)) (hp.one_lt.trans_le h2) hlt hco he

theorem two_of_subdegrees [IsPreprimitive G X] [Nontrivial X] {x : X} (hp : p.Prime)
    (hx : ¬p ∣ (stabilizer G x).index) (ha : p ∣ (stabilizer G x).normalCore.index)
    (hc : Nat.card X = 12 ∧ p = 5 ∨ (Nat.card X = 16 ∨ Nat.card X = 18 ∨ Nat.card X = 20) ∧ p = 7) :
    IsMultiplyPretransitive G X 2 := by
  apply is_two_pretransitive_iff.mpr
  intro a b c d hab hcd
  obtain ⟨g,hg⟩ := exists_smul_eq G a x
  obtain ⟨k,hk⟩ := exists_smul_eq G c x
  have hb : x ≠ g • b := fun he => hab (MulAction.injective g (hg.trans he))
  have hd : x ≠ k • d := fun he => hcd (MulAction.injective k (hk.trans he))
  obtain ⟨u,hu⟩ := suborbit_pair hp hx ha hc hd hb
  refine ⟨k⁻¹*u.val*g,?_,?_⟩
  · rw [mul_smul,mul_smul,hg,mem_stabilizer_iff.mp u.property,← hk,inv_smul_smul]
  rw [mul_smul,mul_smul,show u.val • (g • b) = k • d from hu,inv_smul_smul]

end HerzogSchonheim
