module

public import HerzogSchonheim.TenInvolutions


/-! # The orders of the two-point stabilizers -/

public section
namespace HerzogSchonheim.Exponents
open MulAction Subgroup Equiv Perm Finset
open scoped Classical Pointwise
variable {X : Type*} [Fintype X] [DecidableEq X] {M : Subgroup (Perm X)} [IsPreprimitive M X]

private theorem ten_triple_in (M : Subgroup (Perm X)) (hx : Nat.card X = 10)
    (h9 : 81 ∣ Nat.card M) : ∃ t ∈ M, IsThreeCycle t := by
  let e := (Finite.equivFinOfCardEq hx).symm
  let t : Perm X := swap (e 0) (e 1) * swap (e 0) (e 2)
  have ht : IsThreeCycle t := isThreeCycle_swap_mul_swap_same (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
  have hp : IsPGroup 3 (zpowers t) := IsPGroup.of_card
    (n := 1) (by rw [Nat.card_zpowers,ht.orderOf,pow_one])
  have hi : ¬3 ∣ M.index := by
    intro hd
    have hh := Nat.mul_dvd_mul hd h9
    rw [M.index_mul_card,Nat.card_perm,hx] at hh
    exact (by decide : ¬3*81 ∣ Nat.factorial 10) hh
  obtain ⟨x,hx⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card (Perm X ⧸ M) hi
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  have he : (QuotientGroup.mk (t*g) : Perm X ⧸ M) = QuotientGroup.mk g :=
    hx (⟨t,mem_zpowers t⟩ : zpowers t)
  refine ⟨g⁻¹*t*g,?_,?_⟩
  · rw [mul_assoc]
    exact QuotientGroup.eq.mp he.symm
  rw [IsThreeCycle,show g⁻¹*t*g = g⁻¹*t*(g⁻¹)⁻¹ by rw [inv_inv],cycleType_conj]
  exact ht


theorem ten_fix_two (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) (t : M) (ho : orderOf t = 2) :
    (fixedBy X t).ncard = 2 := by
  have he : fixedBy X t = (↑t.val.support : Set X)ᶜ := by
    ext x
    change t.val x = x ↔ _
    simp [mem_support]
  rw [he,Set.ncard_compl,Set.ncard_coe_finset,hc,ten_involution hc hs hG t ho]

theorem ten_pair (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) {s : Set X} (h : s.ncard = 2) :
    90 * Nat.card (fixingSubgroup M s) = Nat.card M := by
  have hh := (ten_two hc hs hG).index_of_fixingSubgroup_mul h
  rw [hc] at hh
  norm_num [Nat.factorial] at hh
  rw [← (fixingSubgroup M s).index_mul_card,show (fixingSubgroup M s).index = 90 by omega]

theorem ten_orbit (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) {s : Set X} (h : s.ncard = 2)
    {x : X} (hx : x ∉ s) :
    (orbit (fixingSubgroup M s) x).ncard ≤ 8 ∧
    ¬2 ∣ Nat.card (stabilizer (fixingSubgroup M s) x) := by
  constructor
  · have hh : orbit (fixingSubgroup M s) x ⊆ sᶜ := by
      rintro _ ⟨g,rfl⟩ he
      have hh : g.val • x = x := MulAction.injective g.val ((mem_fixingSubgroup_iff M).mp g.property _ he)
      exact hx (hh ▸ (show g.val • x ∈ s from he))
    exact (Set.ncard_le_ncard hh).trans (by rw [Set.ncard_compl,hc,h])
  intro hd
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' 2 hd
  have he := ten_fix_two hc hs hG u.val.val (by rw [orderOf_coe,orderOf_coe,hu])
  have hi : insert x s ⊆ fixedBy X u.val.val := by
    rintro y (rfl|hy)
    · exact mem_stabilizer_iff.mp u.property
    exact (mem_fixingSubgroup_iff M).mp u.val.property _ hy
  have := Set.ncard_le_ncard hi
  rw [Set.ncard_insert_of_notMem hx,h,he] at this
  omega

theorem ten_limits (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) :
    Nat.card M = 360 ∨ Nat.card M = 720 ∨ Nat.card M = 2160 := by
  let e := (Finite.equivFinOfCardEq hc).symm
  let s : Set X := {e 0,e 1}
  have hh : s.ncard = 2 := Set.ncard_pair (e.injective.ne (by decide))
  let B := fixingSubgroup M s
  have hb : 90 * Nat.card B = Nat.card M := ten_pair hc hs hG hh
  have h16 : ¬16 ∣ Nat.card B := by
    obtain ⟨hl,hu⟩ := ten_orbit hc hs hG hh (x := e 2) (by simp [s])
    rw [← index_stabilizer] at hl
    have hh := (stabilizer B (e 2)).index_mul_card
    intro hd
    have hco : Nat.Coprime 16 (Nat.card (stabilizer B (e 2))) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hu).pow_left 4
    have hi := hco.dvd_of_dvd_mul_right (hh.symm ▸ hd : 16 ∣
      (stabilizer B (e 2)).index * Nat.card (stabilizer B (e 2)))
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) hi
    change (stabilizer B (e 2)).index ≤ 8 at hl
    omega
  have h9 : ¬9 ∣ Nat.card B := by
    intro h
    obtain ⟨t,ht,ht'⟩ := ten_triple_in M hc (by omega)
    exact ten_not_three hc hs ⟨t,ht⟩ ht'
  have h5 : ¬5 ∣ Nat.card B := by have := single_five (G := M) hs (.inl hc);omega
  have hu := smooth_solvable Nat.card_pos (d := Nat.card B)
    (fun q hq h => hs q hq (h.trans B.card_subgroup_dvd_card)) h5
  have h2' : (Nat.card B).factorization 2 ≤ 3 := by
    by_contra! h
    exact h16 ((pow_dvd_pow _ (show 4 ≤ (Nat.card B).factorization 2 from h)).trans
      (Nat.ordProj_dvd _ _))
  have h3' : (Nat.card B).factorization 3 ≤ 1 := by
    by_contra! h
    exact h9 ((pow_dvd_pow _ (show 2 ≤ (Nat.card B).factorization 3 from h)).trans
      (Nat.ordProj_dvd _ _))
  have hd : Nat.card B ∣ 24 := hu.trans (Nat.mul_dvd_mul (pow_dvd_pow _ h2') (pow_dvd_pow _ h3'))
  have := Nat.le_of_dvd (by decide : 0 < 24) hd
  obtain ⟨k,hk,hk5,he⟩ := ten_five_count hc hs hG
  change k % 5 = 1 % 5 at hk5
  have hh := (by decide : ∀ b ∈ Icc 1 24, b ∣ 24 →
    b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 6 ∨ b = 8 ∨ b = 12 ∨ b = 24)
    _ (mem_Icc.mpr ⟨Nat.card_pos,this⟩) hd
  omega

end HerzogSchonheim.Exponents
