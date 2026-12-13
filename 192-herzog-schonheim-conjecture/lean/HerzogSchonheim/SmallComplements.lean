module

public import HerzogSchonheim.PrimeSeven

/-! # Excluding the two possible small normal complements -/

public section
namespace HerzogSchonheim.Exponents.Alt7
open Subgroup MulAction Equiv.Perm Finset
open scoped Classical Pointwise
variable {M : Subgroup Alt7}

theorem prime_complement {p : ℕ} [Fact p.Prime] (P : Sylow p M) (hc : Nat.card P = p)
    (hn : Nat.card (normalizer (P : Set M)) = p) :
    ∃ B : Subgroup M, B.Normal ∧ B.index = p := by
  have he : (P : Subgroup M) = normalizer (P : Set M) :=
    eq_of_le_of_card_ge le_normalizer (by rw [hn,hc])
  have ht := isCyclic_of_prime_card (p := p) hc
  have hh : normalizer (P : Set M) ≤ centralizer (P : Set M) := by
    rw [← he]
    intro x hx y hy
    let := IsCyclic.commGroup (α := P)
    exact congrArg Subtype.val (mul_comm (⟨y,hy⟩ : P) ⟨x,hx⟩)
  let K := (MonoidHom.transferSylow P hh).ker
  exact ⟨K,inferInstance,(MonoidHom.ker_transferSylow_isComplement' P hh).symm.index_eq_card.trans hc⟩

theorem seven_complement (h7 : 7 ∣ Nat.card M) (B : Subgroup M) [B.Normal] (hi : B.index = 7) :
    Nat.card M = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h7' : ¬7 ∣ Nat.card B := by
    intro hd
    have hu := mul_dvd_mul_left 7 hd
    have hh := B.index_mul_card
    rw [hi] at hh
    rw [hh] at hu
    exact (by decide : ¬7*7 ∣ 2520) (hu.trans (M.card_subgroup_dvd_card.trans (dvd_of_eq seven_card)))
  have ht : B = ⊥ := by
    obtain ⟨x,hx⟩ := (show ∃ x : Fin 7, (orbit M x).ncard = 7 from by
      obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' 7 h7
      have hn : ∃ x : Fin 7, x ∉ fixedPoints (zpowers z) (Fin 7) := by
        by_contra! h
        have hu : z = 1 := by
          apply Subtype.ext
          apply Subtype.ext
          apply Equiv.ext
          intro x
          exact h x (⟨z,mem_zpowers z⟩ : zpowers z)
        rw [hu,orderOf_one] at hz
        contradiction
      obtain ⟨x,hx⟩ := hn
      have hp : IsPGroup 7 (zpowers z) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers,hz,pow_one])
      have he := moving_orbit (by decide : Nat.Prime 7) _ hp x hx (by simp)
      exact ⟨x,le_antisymm (by simpa using Set.ncard_le_card (orbit M x))
        (he.ge.trans (Set.ncard_le_ncard (orbit_subgroup_subset _ _)))⟩)
    have hA : (stabilizer M x).index = 7 := by rw [index_stabilizer,hx]
    have hle : B ≤ stabilizer M x := by
      have hh := normal_index_split (stabilizer M x) B
      rw [hA] at hh
      have h := (by decide : Nat.Prime 7).eq_one_or_self_of_dvd _
        (dvd_of_mul_right_eq _ hh)
      exact relIndex_eq_one.mp (h.resolve_right (fun h => h7' ((dvd_of_eq h.symm).trans (relIndex_dvd_card _ _))))
    have hf : x ∈ fixedPoints B (Fin 7) := fun b => mem_stabilizer_iff.mp (hle b.property)
    refine eq_bot_iff.mpr fun t ht => ?_
    change t = 1
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro y
    have hfull : orbit M x = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      (by rw [Set.ncard_univ,Nat.card_fin,hx])
    obtain ⟨g,rfl⟩ := (show y ∈ orbit M x by rw [hfull];trivial)
    exact smul_mem_fixedPoints_of_normal g hf (⟨t,ht⟩ : B)
  rwa [ht,index_bot] at hi

theorem five_complement (hm : Nat.card M = 30 ∨ Nat.card M = 180)
    (B : Subgroup M) [B.Normal] (hi : B.index = 5) : False := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have he := B.index_mul_card
  rw [hi] at he
  let P : Sylow 2 B := Classical.arbitrary _
  let T := (P : Subgroup B).map B.subtype
  have ht : Nat.card T = 2 ∨ Nat.card T = 4 := by
    rw [show T = _ from rfl,card_map_of_injective B.subtype_injective,P.card_eq_multiplicity]
    rcases (by omega : Nat.card B = 6 ∨ Nat.card B = 36) with h | h <;> rw [h] <;> decide +kernel
  let W := normalizer (T : Set M)
  have hw : W ⊔ B = ⊤ := P.normalizer_sup_eq_top
  have hd : 5 ∣ Nat.card W := by
    have hh := normal_index_split W B
    rw [hw,index_top,mul_one] at hh
    have hv := (relIndex_dvd_card W B)
    rw [hh] at hv
    have hl := W.index_mul_card
    exact ((by decide : Nat.Prime 5).dvd_mul.mp (show 5 ∣ W.index * Nat.card W by
      rw [hl,← he];exact dvd_mul_right _ _)).resolve_left (fun h => by have := h.trans hv;omega)
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' 5 hd
  let L := (zpowers z).map W.subtype
  have hL : Nat.card L = 5 := by rw [show L = _ from rfl,card_map_of_injective W.subtype_injective,
    Nat.card_zpowers,hz]
  have hu : T ≤ centralizer (L : Set M) := by
    let f := T.normalizerMonoidHom
    let : MulAction (zpowers z) T := MulAction.compHom T (f.comp (zpowers z).subtype)
    intro x hx
    apply mem_centralizer_iff.mpr
    rintro _ ⟨b,hb,rfl⟩
    let w : T := ⟨x,hx⟩
    have hh : stabilizer (zpowers z) w = ⊤ := by
      apply index_eq_one.mp
      have hf := (stabilizer (zpowers z) w).index_dvd_card
      rw [Nat.card_zpowers,hz] at hf
      have hl := Set.ncard_le_card (orbit (zpowers z) w)
      rw [← index_stabilizer] at hl
      exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ hf).resolve_right (by omega)
    have hv : f b w = w := mem_stabilizer_iff.mp
      (show (⟨b,hb⟩ : zpowers z) ∈ stabilizer (zpowers z) w by rw [hh];trivial)
    exact mul_inv_eq_iff_eq_mul.mp (show b.val*x*b.val⁻¹ = x from congrArg Subtype.val hv)
  exact no_pair (q := 2) (p := 5) (by decide) (fun g : M => by
    rw [← orderOf_coe g];exact (seven_orders _).1) L hL
    (dvd_trans (by omega : 2 ∣ Nat.card T) (card_dvd_of_le hu))

end HerzogSchonheim.Exponents.Alt7
