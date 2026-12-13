module

public import HerzogSchonheim.PrimeEdge
import all HerzogSchonheim.RankThree

/-! # Double transitivity of a ten-point image without seven -/

public section
namespace HerzogSchonheim.Exponents
open MulAction Subgroup Equiv Perm Finset
open scoped Classical Pointwise
variable {X : Type*} [Fintype X] [DecidableEq X] {M : Subgroup (Perm X)} [IsPreprimitive M X]

theorem ten_odd (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) (x : X) :
    ∃ y, x ≠ y ∧ ((orbit (stabilizer M x) y).ncard = 3 ∨
      (orbit (stabilizer M x) y).ncard = 9) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let A := stabilizer M x
  have he : A.index = 10 := (index_stabilizer_of_transitive M x).trans hc
  have hh := A.index_mul_card
  rw [he] at hh
  have h5 : ¬5 ∣ Nat.card A := fun h =>
    single_five (G := M) hs (.inl hc) (by omega)
  have hn : Nat.card A ≠ 1 := by
    intro h
    let P : Sylow 5 M := Classical.arbitrary _
    have hP : Nat.card P = 5 := by rw [P.card_eq_multiplicity,show Nat.card M = 10 by omega];decide +kernel
    have hu := (P : Subgroup M).index_mul_card
    rw [hP] at hu
    have := hG (P : Subgroup M) (by intro ht;rw [ht,index_top] at hu;omega)
    omega
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hn
  by_contra! h
  have ht : 2 ∣ ({x}ᶜ : Set X).ncard := by
    apply orbit_closed (G := A) (S := fun t => 2 ∣ t) (dvd_zero _) (fun _ _ => dvd_add)
    · intro y hy z hz
      show z ≠ x
      intro he'
      exact outside (Ne.symm (show y ≠ x from hy)) (he' ▸ hz)
    intro y hy
    have hxy : x ≠ y := Ne.symm hy
    let B := stabilizer A y
    have hl := hq.dvd_factorial.mp ((stabilizer_prime (G := M) hq hxy hqd).trans
      B.index_normalCore_dvd_factorial_index)
    have h2 := hq.two_le
    have h7 : ¬7 ∣ B.index := fun hd => by
      have := hs 7 (by decide) (hd.trans (B.index_dvd_card.trans A.card_subgroup_dvd_card));omega
    have h5' : ¬5 ∣ B.index := fun hd => h5 (hd.trans B.index_dvd_card)
    have hlt : B.index < 10 := by
      rw [show B = stabilizer A y from rfl,index_stabilizer]
      exact (Set.ncard_lt_card (show orbit A y ≠ Set.univ from
        fun e => outside hxy (by rw [show orbit (stabilizer M x) y = _ from e];trivial))).trans_eq hc
    have h0 := h y hxy
    have ho : B.index = (orbit (stabilizer M x) y).ncard := index_stabilizer _ _
    have hh5 : B.index ≠ 5 := fun h => h5' (by rw [h])
    have hh7 : B.index ≠ 7 := fun h => h7 (by rw [h])
    change 2 ∣ (orbit (stabilizer M x) y).ncard
    omega
  rw [Set.ncard_compl,Set.ncard_singleton,hc] at ht
  contradiction

theorem ten_three_bound (hc : Nat.card X = 10) (hm : ∀ t : M, sign t.val = 1)
    {x y : X} (hy : x ≠ y) (hd : (orbit (stabilizer M x) y).ncard = 3) :
    Nat.card M ∣ 10 * 15120 ∧ ¬9 ∣ Nat.card M := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let A := stabilizer M x
  let s := orbit A y
  have he : A.index = 10 := (index_stabilizer_of_transitive M x).trans hc
  have hf : Nat.card M = 10 * Nat.card A := by rw [← A.index_mul_card,he]
  have h9 := prime_edge (G := M) (by decide : Nat.Prime 3) hy hd
  rw [hf]
  refine ⟨mul_dvd_mul_left _ ?_,by change ¬9 ∣ Nat.card A at h9;omega⟩
  let K := alternatingGroup X
  let f := (M.subtype.comp A.subtype).codRestrict K
    (fun g => mem_alternatingGroup.mpr (hm g.val))
  have hi : Function.Injective f := fun u v h => Subtype.ext (Subtype.ext (congrArg (fun z : K => z.val) h))
  have hl : f.range ≤ stabilizer K s := by
    rintro _ ⟨g,rfl⟩
    exact mem_stabilizer_iff.mpr (smul_orbit g y)
  have ht := alternatingGroup.isMultiplyPretransitive X
  have hu : IsMultiplyPretransitive K X s.ncard :=
    isMultiplyPretransitive_of_le (n := Nat.card X-2) (by rw [show s.ncard = 3 from hd];omega)
      (by omega)
  have hcard := (stabilizer K s).index_mul_card
  rw [index_of_set hu,show s.ncard = 3 from hd,show Nat.card K = 1814400 by
    rw [show K = alternatingGroup X from rfl,nat_card_alternatingGroup,hc];decide,hc] at hcard
  rw [show (10:ℕ).choose 3 = 120 by decide] at hcard
  have h1 := card_dvd_of_le hl
  rw [Nat.card_congr (MonoidHom.ofInjective hi).toEquiv.symm,
    show Nat.card (stabilizer K s) = 15120 by omega] at h1
  exact h1

end HerzogSchonheim.Exponents

