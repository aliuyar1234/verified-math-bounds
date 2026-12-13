module

public import HerzogSchonheim.TenTwo
import all HerzogSchonheim.RankThree

/-! # The ten-point action is doubly transitive -/

public section
namespace HerzogSchonheim.Exponents
open MulAction Subgroup Equiv Perm Finset
open scoped Classical Pointwise
variable {X : Type*} [Fintype X] [DecidableEq X] {M : Subgroup (Perm X)} [IsPreprimitive M X]

theorem ten_five_count (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) :
    ∃ k, 8 ≤ k ∧ k ≡ 1 [MOD 5] ∧ (Nat.card M = 10*k ∨ Nat.card M = 20*k) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : IsSimpleGroup M := primitive_simple (X := X) hs (.inl hc) hG
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let P : Sylow 5 M := Classical.arbitrary _
  let N := normalizer (P : Set M)
  have he : 5 ∣ Nat.card M := by
    let x := Classical.arbitrary X
    have hu := (stabilizer M x).index_dvd_card
    rw [index_stabilizer_of_transitive,hc] at hu
    exact dvd_trans (by decide : 5 ∣ 10) hu
  have hp : Nat.card P = 5 := by
    obtain ⟨k,hk⟩ := P.isPGroup'.exists_card_eq
    have h5 := ((by decide : Nat.Prime 5).dvd_mul.mp
      (show 5 ∣ (P : Subgroup M).index * Nat.card P by rwa [index_mul_card])).resolve_left P.not_dvd_index
    rcases k with _|_|k
    · rw [hk,pow_zero] at h5;contradiction
    · exact hk
    exact False.elim (single_five (G := M) hs (.inl hc)
      ((dvd_trans (by rw [hk];exact pow_dvd_pow 5 (show 2 ≤ k+2 by omega) : 25 ∣ Nat.card P)
        (P : Subgroup M).card_subgroup_dvd_card)))
  have ht : N ≠ ⊤ := by
    intro ht
    have : (P : Subgroup M).Normal := normalizer_eq_top_iff.mp ht
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup M) with h|h
    · change Nat.card (P : Subgroup M) = 5 at hp
      rw [h,card_bot] at hp
      contradiction
    have hh := (stabilizer M (Classical.arbitrary X)).index_dvd_card
    rw [index_stabilizer_of_transitive,hc] at hh
    change Nat.card (P : Subgroup M) = 5 at hp
    rw [h,card_top] at hp
    omega
  refine ⟨N.index,hG N ht,over_normalizer P le_rfl,?_⟩
  have hd : Nat.card N ∣ 20 := ten_normalizer hc hs
    (fun t => even_image (fun V h => (by decide : 7 ≤ 8).trans (hG V h)) M.subtype t) _ hp
  have hl : 5 ∣ Nat.card N := (dvd_of_eq hp.symm).trans (card_dvd_of_le le_normalizer)
  have hne : Nat.card N ≠ 5 := by
    intro h
    have he : (P : Subgroup M) = N := eq_of_le_of_card_ge le_normalizer (by rw [h,hp])
    have : IsCyclic P := isCyclic_of_prime_card (p := 5) hp
    have hh : N ≤ centralizer (P : Set M) := by
      rw [← he]
      intro x hx y hy
      let := IsCyclic.commGroup (α := P)
      exact congrArg Subtype.val (mul_comm (⟨y,hy⟩ : P) ⟨x,hx⟩)
    let L := (MonoidHom.transferSylow P hh).ker
    have hL : L.index = 5 := (MonoidHom.ker_transferSylow_isComplement' P hh).symm.index_eq_card.trans hp
    have := hG L (by intro e;rw [e,index_top] at hL;omega)
    omega
  have hh := (by decide : ∀ v ∈ Icc 1 20, v ∣ 20 → 5 ∣ v → v ≠ 5 → v = 10 ∨ v = 20)
    _ (mem_Icc.mpr ⟨Nat.card_pos,Nat.le_of_dvd (by decide) hd⟩) hd hl hne
  rw [← N.index_mul_card,mul_comm]
  exact hh.imp (fun e => by rw [e]) (fun e => by rw [e])

theorem ten_two (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) : IsMultiplyPretransitive M X 2 := by
  apply is_two_pretransitive_iff.mpr
  intro a b c d hab hcd
  obtain ⟨g,hg⟩ := exists_smul_eq M a c
  obtain ⟨y,hy,ht⟩ := ten_odd hc hs hG c
  have h9 : (orbit (stabilizer M c) y).ncard = 9 := by
    rcases ht with ht|ht
    swap
    · exact ht
    obtain ⟨hu,hn⟩ := ten_three_bound hc
      (fun t => even_image (fun V h => (by decide : 7 ≤ 8).trans (hG V h)) M.subtype t) hy ht
    have h7 : ¬7 ∣ Nat.card M := fun h => by have := hs 7 (by decide) h;omega
    have h5 := single_five (G := M) hs (.inl hc)
    have h3 : 3 ∣ Nat.card M := by
      have hh := (stabilizer (stabilizer M c) y).index_dvd_card.trans (stabilizer M c).card_subgroup_dvd_card
      rwa [index_stabilizer,ht] at hh
    obtain ⟨k,hk,hm,hk'⟩ := ten_five_count hc hs hG
    have hu' : Nat.card M ∣ 21600 :=
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm.dvd_of_dvd_mul_left hu
    obtain ⟨j,hj⟩ := (show 15 ∣ Nat.card M by omega)
    have h15 : j ∣ 1440 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 15)).mp (by rwa [← hj])
    have hco : Nat.Coprime j 45 :=
      (((Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ j)).pow_left 2).mul_left
        ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by omega : ¬5 ∣ j))).symm
    have hd : j ∣ 32 := hco.dvd_of_dvd_mul_left h15
    have hl := Nat.le_of_dvd (by decide : 0 < 32) hd
    exact False.elim ((by decide +kernel : ∀ i ∈ range 33, i ∣ 32 →
      ∀ t ∈ Icc 8 48, t ≡ 1 [MOD 5] → ¬(15*i = 10*t ∨ 15*i = 20*t))
      _ (mem_range.mpr (by omega)) hd _ (mem_Icc.mpr (by omega)) hm (by omega))
  have hall : orbit (stabilizer M c) y = ({c}ᶜ : Set X) := by
    refine Set.eq_of_subset_of_ncard_le (fun z hz e => outside hy ((show z = c from e) ▸ hz)) ?_
    rw [Set.ncard_compl,Set.ncard_singleton,hc,h9]
  have hb : g • b ∈ orbit (stabilizer M c) y := by
    rw [hall]
    exact fun h => hab (MulAction.injective g (hg.trans (show g • b = c from h).symm))
  have hd : d ∈ orbit (stabilizer M c) y := by rw [hall];exact Ne.symm hcd
  obtain ⟨u,hu⟩ := mem_orbit_trans hd (mem_orbit_symm.mp hb)
  exact ⟨u.val*g,by rw [mul_smul,hg,mem_stabilizer_iff.mp u.property],by rw [mul_smul];exact hu⟩

end HerzogSchonheim.Exponents

