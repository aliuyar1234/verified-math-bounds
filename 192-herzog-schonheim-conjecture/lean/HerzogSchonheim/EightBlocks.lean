module

public import HerzogSchonheim.Sixteen
import all HerzogSchonheim.ThreeCycle

/-! # Eight blocks without five, using only the two forbidden factors nine and eleven -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Equiv Perm
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {A B C : Subgroup G}

theorem block_power (h : A ≤ C) (hi : 2*C.index = A.index) :
    ∃ k : ℕ, A.normalCore.relIndex C.normalCore = 2^k := by
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd index_ne_zero_of_finite ?_⟩
  intro q hq hd
  have := hq.two_le
  by_contra hn
  exact two_block_odd hq (by omega) h hi hd

theorem eight_no_nine (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 8) (h5 : ¬5 ∣ A.normalCore.index) : ¬9 ∣ A.normalCore.index := by
  let X := G ⧸ A
  let := Fintype.ofFinite X
  let := Classical.typeDecidableEq X
  have hc : Nat.card X = 8 := ha
  have hn : A ≠ ⊤ := by intro h;rw [h,index_top] at ha;omega
  have hpr : IsPreprimitive G X := primitive_of_min (by decide : Nat.Prime 7) hG hn (by omega)
  let f := toPermHom G X
  let e : MulActionHom (⇑f.rangeRestrict) X X := ⟨id,fun _ _ => rfl⟩
  have hpr' : IsPreprimitive f.range X := IsPreprimitive.of_surjective (f := e) Function.surjective_id
  have he : A.normalCore.index = Nat.card f.range := by rw [normalCore_eq_ker,index_ker]
  intro hd
  rw [he] at hd
  obtain ⟨t,ht,ht'⟩ := triple_in f.range hc hd
  have hs := alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hpr' ht' ht
  apply h5
  rw [he]
  refine dvd_trans ?_ (card_dvd_of_le hs)
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rw [nat_card_alternatingGroup,hc]
  decide

private theorem restrict_even {d k m : ℕ} (hm : m ∣ Nat.factorial 8) (h5 : ¬5 ∣ m) (h9 : ¬9 ∣ m)
    (hd : d ∣ 2^k*m) (hl : 7 ≤ d) (he : 2 ∣ d) (hn : d ≠ 12) : 8 ∣ d ∨ 14 ∣ d := by
  by_cases h8 : 8 ∣ d
  · exact .inl h8
  by_cases h7 : 7 ∣ d
  · omega
  have hc : Nat.Coprime m 5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).symm
  have hh : m ∣ 2^7 * 9 * 7 := hc.dvd_of_dvd_mul_left hm
  have hd' := hd.trans (Nat.mul_dvd_mul_left _ hh)
  rw [← mul_assoc,← mul_assoc,← pow_add] at hd'
  have hu := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm.dvd_of_dvd_mul_right hd'
  obtain ⟨l,r,hl',hr,e⟩ := Nat.dvd_mul.mp hu
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hl'
  have hi : i < 3 := by
    by_contra! h
    exact h8 ((pow_dvd_pow 2 h).trans (dvd_of_mul_right_eq _ e))
  have hr9 : r ≠ 9 := by
    rintro rfl
    have hu := (dvd_of_mul_left_eq _ e).trans hd
    exact h9 (((by decide : Nat.Coprime 9 2).pow_right k).dvd_of_dvd_mul_left hu)
  have hr' : r = 1 ∨ r = 3 := (by decide : ∀ r ∈ Finset.range 10, r ∣ 9 → r ≠ 9 → r = 1 ∨ r = 3)
    _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hr))) hr hr9
  have hi' : 2^i ≤ 4 := Nat.pow_le_pow_right (by decide) (by omega : i ≤ 2)
  rcases hr' with rfl | rfl <;> omega

theorem eight_small_blocks (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 16) (h : A ≤ C) (hc : C.index = 8) (h5 : ¬5 ∣ C.normalCore.index)
    {a b : G} (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    8 ∣ B.index ∨ 14 ∣ B.index := by
  let D := B ⊔ A.normalCore
  have he := not_coprime_of_disjoint (project_disjoint hd)
  rw [ha] at he
  have he' : 2 ∣ D.index := by
    by_contra hn
    exact he ((Nat.prime_two.coprime_iff_not_dvd.mpr hn).pow_left 4)
  have hl := hG D (fun ht => by rw [ht,index_top] at he';omega)
  obtain ⟨k,hk⟩ := block_power h (by omega)
  have hs : A.normalCore.index = 2^k*C.normalCore.index := by
    rw [← hk,relIndex_mul_index (normalCore_mono h)]
  have hm := C.index_normalCore_dvd_factorial_index
  rw [hc] at hm
  have hn : D.index ≠ 12 := by
    intro ht
    have hh := (twelve_eleven hG ht).trans (index_dvd_of_le (normal_le_normalCore.mpr
      (show A.normalCore ≤ D from le_sup_right)))
    rw [hs] at hh
    exact (by decide : ¬11 ∣ Nat.factorial 8)
      ((((by decide : Nat.Coprime 11 2).pow_right k).dvd_of_dvd_mul_left hh).trans hm)
  have hu := restrict_even hm h5 (eight_no_nine hG hc h5)
    (show D.index ∣ 2^k*C.normalCore.index by rw [← hs];exact index_dvd_of_le le_sup_right)
    hl he' hn
  have hb : D.index ∣ B.index := index_dvd_of_le le_sup_left
  exact hu.imp (dvd_trans · hb) (dvd_trans · hb)

end HerzogSchonheim
