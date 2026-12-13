module

public import HerzogSchonheim.StabilizerPrime
import all HerzogSchonheim.RankThree
import all HerzogSchonheim.SolvableLift

/-! # The small primitive image is simple and its order contains five just once -/

public section
namespace HerzogSchonheim.Exponents
open MulAction Subgroup
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]

theorem single_five [IsPreprimitive G X] [FaithfulSMul G X]
    (hs : Smooth235 (Nat.card G)) (hx : Nat.card X = 10 ∨ Nat.card X = 15) :
    ¬25 ∣ Nat.card G := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let x : X := Classical.arbitrary _
  let A := stabilizer G x
  have he : A.index = Nat.card X := index_stabilizer_of_transitive G x
  intro h25
  have h5 : 5 ∣ Nat.card A := by
    rw [← A.index_mul_card,he] at h25
    rcases hx with hx|hx <;> rw [hx] at h25 <;> omega
  let F (d : ℕ) := d = 0 ∨ d = 5 ∨ d = 6 ∨ 10 ≤ d ∧ d ≤ 12 ∨ 15 ≤ d
  have hh : F (Nat.card X - 1) := by
    rw [← Set.ncard_singleton x,← Set.ncard_compl]
    apply orbit_closed (G := A) (S := F) (by left;rfl) (by unfold F;intros;omega)
    · intro y hy z hz
      show z ≠ x
      rintro rfl
      exact outside (Ne.symm (show y ≠ x from hy)) hz
    intro y hy
    let B := stabilizer A y
    have hu : 5 ∣ B.normalCore.index :=
      stabilizer_prime (by decide : Nat.Prime 5) (Ne.symm (show y ≠ x from hy)) h5
    have hd := B.normalCore.index_dvd_card.trans A.card_subgroup_dvd_card
    have hi := (index_dvd_of_le B.normalCore_le).trans hd
    have hl := (by decide : Nat.Prime 5).dvd_factorial.mp (hu.trans B.index_normalCore_dvd_factorial_index)
    have h7 : ¬7 ∣ Nat.card G := fun h => by have := hs 7 (by decide) h;omega
    have h13 : ¬13 ∣ B.index := fun h => by have := hs 13 (by decide) (h.trans hi);omega
    have h79 : B.index < 7 ∨ 10 ≤ B.index := by
      by_contra! h
      exact h7 ((active_image_interval (by decide : Nat.Prime 5) hu (by omega) (by omega)
        (by decide : 5 ≤ 7) (by omega)).trans hd)
    have h7' : ¬7 ∣ B.index := fun h => h7 (h.trans hi)
    rw [← index_stabilizer]
    change F B.index
    unfold F
    omega
  unfold F at hh
  omega

theorem smooth_solvable {d : ℕ} (hd : 0 < d) (hs : Smooth235 d) (h5 : ¬5 ∣ d) :
    d ∣ 2^d.factorization 2 * 3^d.factorization 3 := by
  have hh : d.primeFactors ⊆ {2,3} := by
    intro q hq
    have h := Nat.dvd_of_mem_primeFactors hq
    have hu := hs q (Nat.prime_of_mem_primeFactors hq) h
    simp
    have : q ≠ 5 := fun e => h5 (e ▸ h)
    tauto
  have ht := Nat.prod_primeFactors_pow_factorization hd.ne'
  have hu := Finset.prod_dvd_prod_of_subset _ _ (fun q => q^d.factorization q) hh
  rw [← ht,Finset.prod_insert (by decide : 2 ∉ ({3} : Finset ℕ)),Finset.prod_singleton] at hu
  exact hu

theorem primitive_simple [IsPreprimitive G X] [FaithfulSMul G X]
    (hs : Smooth235 (Nat.card G)) (hx : Nat.card X = 10 ∨ Nat.card X = 15)
    (hG : ∀ U : Subgroup G, U ≠ ⊤ → 8 ≤ U.index) : IsSimpleGroup G := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let x : X := Classical.arbitrary _
  have : Nontrivial G := by
    obtain ⟨y,hy⟩ := exists_ne x
    obtain ⟨g,hg⟩ := exists_smul_eq G x y
    exact ⟨g,1,fun e => hy (by rw [← hg,e,one_smul])⟩
  constructor
  intro N hN
  by_cases hn : N = ⊥
  · exact .inl hn
  right
  by_contra ht
  have hu : IsPretransitive N X := by
    apply IsQuasiPreprimitive.isPretransitive_of_normal
    intro h
    apply hn
    refine eq_bot_iff.mpr fun g hg => ?_
    change g = 1
    apply eq_of_smul_eq_smul (α := X)
    intro z
    rw [one_smul]
    exact (show z ∈ fixedPoints N X by rw [h];trivial) (⟨g,hg⟩ : N)
  have hd : 5 ∣ Nat.card N := by
    have hh := (stabilizer N x).index_dvd_card
    rw [index_stabilizer_of_transitive] at hh
    exact dvd_trans (by omega : 5 ∣ Nat.card X) hh
  have h5 : ¬5 ∣ N.index := fun h => single_five hs hx
    (by rw [← N.index_mul_card];exact Nat.mul_dvd_mul h hd)
  have he := smooth_solvable (Nat.pos_of_ne_zero index_ne_zero_of_finite)
    (d := N.index) (fun q hq h => hs q hq (h.trans N.index_dvd_card)) h5
  have : Group.IsSolvable (G ⧸ N) := solvable_two_three he
  let f := QuotientGroup.mk' N
  have hk : f.ker = N := QuotientGroup.ker_mk' _
  obtain ⟨B,_,hp,_⟩ := solvable_step f (by rwa [hk])
  have hl := hG B (fun e => hp.ne_one (e ▸ index_top))
  have := hs _ hp B.index_dvd_card
  omega

end HerzogSchonheim.Exponents
