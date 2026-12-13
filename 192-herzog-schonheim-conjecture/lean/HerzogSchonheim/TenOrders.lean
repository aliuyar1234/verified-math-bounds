module

public import HerzogSchonheim.PureFive
import all HerzogSchonheim.Clean

/-! # The Sylow five normalizer in a primitive ten-point group -/

public section
namespace HerzogSchonheim.Exponents
open MulAction Subgroup Equiv Perm
open scoped Classical
variable {X : Type*} [Fintype X] [DecidableEq X] {M : Subgroup (Perm X)} [IsPreprimitive M X]

theorem ten_orders (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hm : ∀ t : M, sign t.val = 1) (t : M) : orderOf t ≠ 10 ∧ orderOf t ≠ 15 := by
  suffices hh : orderOf t = 10 ∨ orderOf t = 15 → False from
    ⟨fun h => hh (.inl h),fun h => hh (.inr h)⟩
  intro ho
  have hn := single_five (G := M) hs (.inl hc)
  let f := t.val
  have hf : orderOf f = 10 ∨ orderOf f = 15 := by rwa [show f = _ from rfl,orderOf_coe]
  obtain ⟨x,hx⟩ : ∃ x : X, (f^5) x ≠ x := by
    by_contra! h
    have he : f^5 = 1 := Equiv.ext h
    have := Nat.le_of_dvd (by decide : 0 < 5) (orderOf_dvd_of_pow_eq_one he)
    omega
  let k := orderOf (cycleOf f x)
  have he : (f^k) x = x := by
    rw [← cycleOf_pow_apply_self,show k = _ from rfl,pow_orderOf_eq_one];rfl
  have hk : 5 ∣ k := by
    have htk : t^k ∈ stabilizer M x := mem_stabilizer_iff.mpr he
    let u : stabilizer M x := ⟨_,htk⟩
    have hv : t^(k*Nat.card (stabilizer M x)) = 1 := by
      rw [pow_mul]
      exact congrArg Subtype.val (show u^Nat.card (stabilizer M x) = 1 from pow_card_eq_one')
    have hd := dvd_trans (show 5 ∣ orderOf t by omega) (orderOf_dvd_of_pow_eq_one hv)
    refine ((by decide : Nat.Prime 5).dvd_mul.mp hd).resolve_right (fun h => hn ?_)
    rw [← (stabilizer M x).index_mul_card,index_stabilizer_of_transitive,hc]
    omega
  have hd : k ∣ orderOf f := orderOf_cycleOf_dvd_orderOf f x
  have hn5 : k ≠ 5 := by intro h;rw [h] at he;contradiction
  have hx' : f x ≠ x := by
    intro h
    have h1 : k = 1 := by unfold k;rw [(cycleOf_eq_one_iff _).mpr h,orderOf_one]
    omega
  have hcy := isCycle_cycleOf f hx'
  have hu := (cycleOf f x).support.card_le_univ
  rw [← hcy.orderOf,← Nat.card_eq_fintype_card,hc] at hu
  change k ≤ 10 at hu
  have hk' : k = 10 := by
    have hp : 0 < k := orderOf_pos _
    omega
  have heq : cycleOf f x = f := by
    have hall : (cycleOf f x).support = Finset.univ := Finset.eq_univ_of_card _
      (by rw [← hcy.orderOf,← Nat.card_eq_fintype_card,hc];exact hk')
    ext y
    have hmem : y ∈ (cycleOf f x).support := by rw [hall];simp
    rw [cycleOf_apply]
    split
    · rfl
    next h =>
      have := mem_support.mp hmem
      rw [cycleOf_apply,ite_eq_right h] at this
      contradiction
  have hs' : sign (cycleOf f x) = 1 := by rw [heq];exact hm t
  rw [sign_of_cycleType,hcy.cycleType,Multiset.sum_singleton,Multiset.card_singleton,
    ← hcy.orderOf,show orderOf (cycleOf f x) = 10 from hk'] at hs'
  contradiction

theorem ten_normalizer (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hm : ∀ t : M, sign t.val = 1) (P : Subgroup M) (hP : Nat.card P = 5) :
    Nat.card (normalizer (P : Set M)) ∣ 20 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let C := centralizer (P : Set M)
  have h2 := Alt7.no_pair (q := 2) (p := 5) (by decide)
    (fun g => (ten_orders hc hs hm g).1) P hP
  have h3 := Alt7.no_pair (q := 3) (p := 5) (by decide)
    (fun g => (ten_orders hc hs hm g).2) P hP
  have h5 : Nat.card C = 5 := by
    have hpc : P ≤ C := by
      have : IsCyclic P := isCyclic_of_prime_card (p := 5) hP
      let := IsCyclic.commGroup (α := P)
      intro a ha b hb
      exact congrArg Subtype.val (mul_comm (⟨b,hb⟩ : P) ⟨a,ha⟩)
    obtain ⟨k,hk⟩ := (dvd_of_eq hP.symm).trans (card_dvd_of_le hpc)
    by_contra he
    obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have hqC := hqk.trans (dvd_of_mul_left_eq _ hk.symm)
    have ht := C.card_subgroup_dvd_card
    rcases hs q hq (hqC.trans ht) with rfl|rfl|rfl
    · exact h2 hqC
    · exact h3 hqC
    exact single_five (G := M) hs (.inl hc) (dvd_trans (by rw [hk];exact mul_dvd_mul_left 5 hqk) ht)
  have hh := central_bound P hP
  rw [inf_of_le_left (centralizer_le_normalizer _),show Nat.card (centralizer (P : Set M)) = 5 from h5] at hh
  exact hh

end HerzogSchonheim.Exponents

